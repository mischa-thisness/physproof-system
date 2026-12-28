import PhysProofSoC.Core64Mem

/-!
# PhysProofSoC.Core64Walk — address translation of the ISA model, one level at a time

`PhysProofISA.Stage3Isa.translateStage3` has the three levels of an Sv39 walk written out. The processor repeats the same two
cycles for each level. Here the walk of the model is written as a recursion over the levels (`walkFrom`), and `translate_eq`
proves that it is the same function.
-/

namespace PhysProofSoC.Core64

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

/-- Index into the page table of level `l`. -/
def vpnOf (va : BitVec 64) : Nat → BitVec 9
  | 0 => va.extractLsb' 12 9
  | 1 => va.extractLsb' 21 9
  | _ => va.extractLsb' 30 9

/-- The physical address that an entry of level `l` gives to `va`: from level 1 on the page is larger than 4 KB. -/
def leafAddr (pte va : BitVec 64) : Nat → BitVec 56
  | 0 => pte.extractLsb' 28 26 ++ pte.extractLsb' 19 9 ++ pte.extractLsb' 10 9 ++ va.extractLsb' 0 12
  | 1 => pte.extractLsb' 28 26 ++ pte.extractLsb' 19 9 ++ va.extractLsb' 12 9 ++ va.extractLsb' 0 12
  | _ => pte.extractLsb' 28 26 ++ va.extractLsb' 21 9 ++ va.extractLsb' 12 9 ++ va.extractLsb' 0 12

/-- The physical page number of a large page has zeros where the address goes on. -/
def leafFits (pte : BitVec 64) : Nat → Bool
  | 0 => true
  | 1 => pte.extractLsb' 10 9 == 0#9
  | _ => pte.extractLsb' 10 9 == 0#9 && pte.extractLsb' 19 9 == 0#9

/-- The entry `pte` of level `l` ends the walk in a page fault. -/
def entryFault (st : Stage3State) (acc : MemAccess) (l : Nat) (pte : BitVec 64) : Bool :=
  !pteValid pte || pteReserved pte ||
    if pteIsLeaf pte then !leafFits pte l || !pteAllowsHw st.privMode st.mstatus pte acc else l == 0

/-- The walk may read the entry at `a`. -/
def entryReadable (st : Stage3State) (a : BitVec 64) : Bool := pmpAllow8Range st PRIV_S a 8 PMP_R && inDramRange a 8

/-- One level of the walk. `next` goes on with the page table of the next level. -/
def walkLevel (st : Stage3State) (va : BitVec 64) (acc : MemAccess) (l : Nat) (table : BitVec 44)
    (next : BitVec 44 → TransResult) : TransResult :=
  if !entryReadable st (pteAddr table (vpnOf va l)) then .accessFault else
  if entryFault st acc l (readU64 st.mem (pteAddr table (vpnOf va l))) then .pageFault else
  if pteIsLeaf (readU64 st.mem (pteAddr table (vpnOf va l))) then
    .ok ((leafAddr (readU64 st.mem (pteAddr table (vpnOf va l))) va l).zeroExtend 64)
  else next (ptePpn (readU64 st.mem (pteAddr table (vpnOf va l))))

/-- The walk from the page table of level `l` on, whose physical page number is `table`. -/
def walkFrom (st : Stage3State) (va : BitVec 64) (acc : MemAccess) : Nat → BitVec 44 → TransResult
  | 0,     table => walkLevel st va acc 0 table fun _ => .pageFault
  | l + 1, table => walkLevel st va acc (l + 1) table (walkFrom st va acc l)

/-- Addresses are physical addresses in this mode. -/
def isDirect (st : Stage3State) : Bool := st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE

/-- The physical address of the first byte of an access at `va`, before its check by PMP. -/
def place (st : Stage3State) (va : BitVec 64) (acc : MemAccess) : TransResult :=
  if isDirect st then .ok va else if !isCanonicalSv39 va then .pageFault else walkFrom st va acc 2 (satpPpn st.satp)

/-! ### Physical addresses -/

theorem mask_bit (n : Nat) {i : Nat} (hi : i < 64) : (BitVec.ofNat 64 (2 ^ n - 1)).getLsbD i = decide (i < n) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]

/-- Address bits from `n` on come from the page number, the others from the address. -/
theorem merge_bit (ppn : BitVec 44) (va : BitVec 64) (n : Nat) {i : Nat} (hi : i < 64) :
    (((ppn.zeroExtend 64 <<< 12) &&& ~~~BitVec.ofNat 64 (2 ^ n - 1)) ||| (va &&& BitVec.ofNat 64 (2 ^ n - 1))).getLsbD i =
      if i < n then va.getLsbD i else (decide (12 ≤ i) && ppn.getLsbD (i - 12)) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bit n hi, hi, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
  by_cases h : i < n
  · simp [h]
  · by_cases h2 : i < 12
    · simp [h, h2, Nat.not_le_of_lt h2]
    · have : i - 12 < 64 := by omega
      simp [h, h2, this, Nat.le_of_not_lt h2]

theorem leafAddr_eq (pte va : BitVec 64) :
    ((ptePpn pte).zeroExtend 64 <<< 12 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64) = (leafAddr pte va 0).zeroExtend 64 ∧
    ((ptePpn pte).zeroExtend 64 <<< 12 &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64) = (leafAddr pte va 1).zeroExtend 64 ∧
    ((ptePpn pte).zeroExtend 64 <<< 12 &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64) =
      (leafAddr pte va 2).zeroExtend 64 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    first
      | rw [show 0xFFF#64 = BitVec.ofNat 64 (2 ^ 12 - 1) from rfl, merge_bit _ _ 12 hi]
      | rw [show 0x1FFFFF#64 = BitVec.ofNat 64 (2 ^ 21 - 1) from rfl, merge_bit _ _ 21 hi]
      | rw [show 0x3FFFFFFF#64 = BitVec.ofNat 64 (2 ^ 30 - 1) from rfl, merge_bit _ _ 30 hi]
    simp only [leafAddr, ptePpn, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h1 : i < 12
    · simp [h1, show i < 21 by omega, show i < 30 by omega]
    · have h1' : 12 ≤ i := by omega
      by_cases h2 : i < 21
      · have e : 12 + (i - 12) = i := by omega
        simp [h1, h1', h2, show i < 30 by omega, show i - 12 < 9 by omega, show i - 12 < 44 by omega, e]
      · by_cases h3 : i < 30
        · have e : 21 + (i - 12 - 9) = i := by omega
          have e' : 19 + (i - 12 - 9) = 10 + (i - 12) := by omega
          simp [h1, h1', h2, h3, show ¬ i - 12 < 9 by omega, show i - 12 - 9 < 9 by omega, show i - 12 < 44 by omega, e, e']
        · have e : 28 + (i - 12 - 9 - 9) = 10 + (i - 12) := by omega
          by_cases h4 : i < 56
          · simp [h1, h1', h2, h3, show ¬ i - 12 < 9 by omega, show ¬ i - 12 - 9 < 9 by omega, show i - 12 < 44 by omega,
              show i - 12 - 9 - 9 < 26 by omega, e]
          · simp [h1, h2, h3, show ¬ i - 12 < 9 by omega, show ¬ i - 12 - 9 < 9 by omega, show ¬ i - 12 < 44 by omega,
              show ¬ i - 12 - 9 - 9 < 26 by omega]

theorem low_parts (x : BitVec 64) : ((ptePpn x).extractLsb' 0 9 == 0#9) = (x.extractLsb' 10 9 == 0#9) ∧
    ((ptePpn x).extractLsb' 0 18 == 0#18) = (x.extractLsb' 10 9 == 0#9 && x.extractLsb' 19 9 == 0#9) := by
  constructor
  · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
    simp only [ptePpn, toNat_part, BitVec.toNat_ofNat]; omega
  · rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj,
      ← BitVec.toNat_inj]
    simp only [ptePpn, toNat_part, BitVec.toNat_ofNat]; omega

/-! ### The same function -/

/-- `sv39WalkStage3` (instantiating the single shared `sv39WalkCore`) matches `place` whenever
    `satp.MODE` is `Bare` or `Sv39`. -/
theorem walk_eq {st : Stage3State} (hm : satpMode st.satp = SATP_MODE_BARE ∨ satpMode st.satp = SATP_MODE_SV39)
    (va : BitVec 64) (acc : MemAccess) :
    (if isDirect st then TransResult.ok va
     else match sv39WalkStage3 st va acc with
          | .ok _ pa _ => .ok pa
          | .pageFault => .pageFault
          | .accessFault => .accessFault) = place st va acc := by
  unfold sv39WalkStage3 sv39WalkCore place
  cases hd : isDirect st
  · have hs : satpMode st.satp = SATP_MODE_SV39 := hm.resolve_left fun h => by
      rw [isDirect, h, beq_self_eq_true, Bool.or_true] at hd; cases hd
    have hs' : (satpMode st.satp != SATP_MODE_SV39) = false := by rw [hs]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hs']
    cases isCanonicalSv39 va
    · rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [walkFrom, walkLevel, entryFault, entryReadable, leafFits, vpnOf, pteAddr, leafPaOfLevel, bne,
      (low_parts _).1, (low_parts _).2, (leafAddr_eq _ _).1, (leafAddr_eq _ _).2.1, (leafAddr_eq _ _).2.2]
    generalize (pmpAllow8Range st PRIV_S (_ + (va.extractLsb' 30 9).zeroExtend 64 <<< 3) 8 PMP_R && _) = r2
    generalize readU64 st.mem (_ + (va.extractLsb' 30 9).zeroExtend 64 <<< 3) = p2
    generalize (pmpAllow8Range st PRIV_S (_ + (va.extractLsb' 21 9).zeroExtend 64 <<< 3) 8 PMP_R && _) = r1
    generalize readU64 st.mem (_ + (va.extractLsb' 21 9).zeroExtend 64 <<< 3) = p1
    generalize (pmpAllow8Range st PRIV_S (_ + (va.extractLsb' 12 9).zeroExtend 64 <<< 3) 8 PMP_R && _) = r0
    generalize readU64 st.mem (_ + (va.extractLsb' 12 9).zeroExtend 64 <<< 3) = p0
    cases r2 <;> try rfl
    cases pteValid p2 <;> try rfl
    cases pteReserved p2 <;> try rfl
    cases pteIsLeaf p2
    case true =>
      cases p2.extractLsb' 10 9 == 0#9 <;> cases p2.extractLsb' 19 9 == 0#9 <;>
        cases pteAllowsHw st.privMode st.mstatus p2 acc <;> rfl
    cases r1 <;> try rfl
    cases pteValid p1 <;> try rfl
    cases pteReserved p1 <;> try rfl
    cases pteIsLeaf p1
    case true =>
      cases p1.extractLsb' 10 9 == 0#9 <;> cases pteAllowsHw st.privMode st.mstatus p1 acc <;> rfl
    cases r0 <;> try rfl
    cases pteValid p0 <;> try rfl
    cases pteReserved p0 <;> try rfl
    cases pteIsLeaf p0 <;> try rfl
    cases pteAllowsHw st.privMode st.mstatus p0 acc <;> rfl
  · simp only [↓reduceIte]

/-- The last checks of the model, for the address `pa` that the walk found. -/
theorem translate_eq {st : Stage3State} (hm : satpMode st.satp = SATP_MODE_BARE ∨ satpMode st.satp = SATP_MODE_SV39)
    (va : BitVec 64) (n : Nat) (acc : MemAccess) : translateStage3 st va n acc =
      match place st va acc with
      | .ok pa =>
        if crossesPageSv39 st va n then (if pmpAllow8 st st.privMode pa (accessToPmpMask acc) then .misaligned else .accessFault)
        else if pmpAllow8Range st st.privMode pa n (accessToPmpMask acc) then .ok pa else .accessFault
      | .pageFault => .pageFault
      | .accessFault => .accessFault
      | .misaligned => .misaligned := by
  rw [← walk_eq hm]
  unfold translateStage3 isDirect pmpGate
  cases (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases sv39WalkStage3 st va acc <;> rfl
  · simp only [↓reduceIte]

end PhysProofSoC.Core64
