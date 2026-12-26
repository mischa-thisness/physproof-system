import PhysProofSoC.Core64
import PhysProofISA.ExecView

/-!
# PhysProofSoC.Core64Mem — byte banks and the memory of the ISA model

The processor `Core64` keeps its memory in eight byte-wide banks and the ISA model has a function from addresses to
bytes. `ramByte` reads the banks as such a function. This file proves that the eight bank rows of an access hold the
bytes `a, a + 1, …, a + 7`, for every alignment, and that a store changes the bytes that the model changes.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

/-- The byte at address `a`. Only the lowest 16 bits count. -/
def ramByte (s : State R M) (a : BitVec 64) : BitVec 8 :=
  s.mem (.bank (a.extractLsb' 0 3).toFin) (a.extractLsb' 3 13)

/-- The row that bank `i` reads or writes in an access at `a`. -/
abbrev rowOf (a : BitVec 64) (i : Fin 8) : BitVec 13 :=
  (a.extractLsb' 0 16 + BitVec.ofNat 16 (7 - i.val)).extractLsb' 3 13

theorem toNat_part {w : Nat} (x : BitVec w) (lo n : Nat) : (x.extractLsb' lo n).toNat = x.toNat / 2 ^ lo % 2 ^ n := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- Bank `a mod 8 + k` holds the byte at `a + k`. -/
theorem ramByte_add (s : State R M) (a : BitVec 64) (k : Fin 8) :
    ramByte s (a + BitVec.ofNat 64 k.val) =
      s.mem (.bank ((a.extractLsb' 0 3).toFin + k)) (rowOf a ((a.extractLsb' 0 3).toFin + k)) := by
  have hk := k.isLt
  have hi : ((a + BitVec.ofNat 64 k.val).extractLsb' 0 3).toFin = (a.extractLsb' 0 3).toFin + k := by
    apply Fin.ext
    simp only [BitVec.val_toFin, Fin.val_add, toNat_part, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hr : (a + BitVec.ofNat 64 k.val).extractLsb' 3 13 = rowOf a ((a.extractLsb' 0 3).toFin + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.val_toFin, Fin.val_add, toNat_part, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [ramByte, hi, hr]

theorem inDram_iff (a : BitVec 64) : inDram a = true ↔ 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80010000 := by
  have h1 : (DRAM_BASE + DRAM_SIZE).toNat = 0x80010000 := by decide
  simp only [inDram, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, h1]
  exact Iff.rfl

theorem inDram_part (a : BitVec 64) : inDram a = (a.extractLsb' 16 48 == 0x8000#48) := by
  rw [Bool.eq_iff_iff, inDram_iff, beq_iff_eq, ← BitVec.toNat_inj, toNat_part, BitVec.toNat_ofNat]
  have := a.isLt
  omega

/-- If the first and the last byte of a short access are in the memory, all are. -/
theorem inDram_between {a : BitVec 64} {n k : Nat} (hn : n < 8) (hk : k ≤ n) (h0 : inDram a = true)
    (h1 : inDram (a + BitVec.ofNat 64 n) = true) : inDram (a + BitVec.ofNat 64 k) = true := by
  rw [inDram_iff] at *
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

theorem inDramRange_eq {a : BitVec 64} {n : Nat} (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    inDramRange a (n + 1) = (inDram a && inDram (a + BitVec.ofNat 64 n)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  constructor
  · rcases hn with rfl | rfl | rfl | rfl <;> simp only [inDramRange, Bool.and_eq_true]
    · intro h; exact ⟨h, by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h⟩
    · exact id
    · exact fun h => ⟨h.1.1.1, h.2⟩
    · exact fun h => ⟨h.1.1.1.1.1.1.1, h.2⟩
  · rintro ⟨h0, h1⟩
    rcases hn with rfl | rfl | rfl | rfl <;> simp only [inDramRange, Bool.and_eq_true]
    · exact h0
    · exact ⟨h0, h1⟩
    · exact ⟨⟨⟨h0, inDram_between (by decide) (k := 1) (by decide) h0 h1⟩,
        inDram_between (by decide) (k := 2) (by decide) h0 h1⟩, h1⟩
    · exact ⟨⟨⟨⟨⟨⟨⟨h0, inDram_between (by decide) (k := 1) (by decide) h0 h1⟩,
        inDram_between (by decide) (k := 2) (by decide) h0 h1⟩,
        inDram_between (by decide) (k := 3) (by decide) h0 h1⟩,
        inDram_between (by decide) (k := 4) (by decide) h0 h1⟩,
        inDram_between (by decide) (k := 5) (by decide) h0 h1⟩,
        inDram_between (by decide) (k := 6) (by decide) h0 h1⟩, h1⟩

/-- Bank `x mod 8` is written, in the row of `x`, exactly if `x` is one of the bytes `a, …, a + n`. -/
theorem lane_iff {a x : BitVec 64} {n : BitVec 3} (h0 : inDram a = true)
    (h1 : inDram (a + n.zeroExtend 64) = true) (hx : inDram x = true) :
    (BitVec.ult n (x.extractLsb' 0 3 - a.extractLsb' 0 3) = false ∧
        x.extractLsb' 3 13 = rowOf a (x.extractLsb' 0 3).toFin) ↔ (x - a).toNat ≤ n.toNat := by
  rw [inDram_iff] at *
  have hn := n.isLt
  simp only [BitVec.ult, decide_eq_false_iff_not, ← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_add, toNat_part,
    BitVec.toNat_ofNat, BitVec.val_toFin, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at *
  omega

theorem lane_eq {a x : BitVec 64} : x.extractLsb' 0 3 - a.extractLsb' 0 3 = (x - a).extractLsb' 0 3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, toNat_part]
  omega

/-- Byte `k` of a doubleword. -/
abbrev byteOf (v : BitVec 64) (k : Nat) : BitVec 8 := v.extractLsb' (8 * k) 8

/-- The memory after bytes `0 … n` of `v` went to `a`, …, `a + n`. -/
def writeBytes (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (v : BitVec 64) (n : Nat) (x : BitVec 64) : BitVec 8 :=
  if (x - a).toNat ≤ n then byteOf v (x - a).toNat else mem x

theorem beq_add (x a k : BitVec 64) : (x == a + k) = (x - a == k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · rintro rfl; rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem byte_of_low (v : BitVec 64) {lo n : Nat} (h : lo + 8 ≤ n) :
    (v.extractLsb' 0 n).extractLsb' lo 8 = v.extractLsb' lo 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : lo + i < n := by omega
  simp only [BitVec.getLsbD_extractLsb', this, Nat.zero_add, decide_true, Bool.true_and]

/-- A chain of tests for `0`, …, `n` picks the byte with the number of the distance. -/
theorem chain_eq {mem : BitVec 64 → BitVec 8} {x a : BitVec 64} {v : BitVec 64} {n : Nat}
    {f : BitVec 64 → BitVec 8} (h : ∀ k, k ≤ n → f (BitVec.ofNat 64 k) = byteOf v k)
    (h' : ∀ d : BitVec 64, n < d.toNat → f d = mem x) : f (x - a) = writeBytes mem a v n x := by
  unfold writeBytes
  by_cases hd : (x - a).toNat ≤ n
  · rw [ite_eq_left hd, ← h _ hd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [ite_eq_right hd]; exact h' _ (Nat.lt_of_not_le hd)

theorem ne_of_far {d : BitVec 64} {n k : Nat} (hn : n < 8) (h : n < d.toNat) (hk : k ≤ n) :
    (d == BitVec.ofNat 64 k) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  rw [BitVec.toNat_ofNat] at h
  omega

theorem beq_self_sub (x a : BitVec 64) : (x == a) = (x - a == 0#64) := by
  have := beq_add x a 0#64
  rwa [BitVec.add_zero] at this

theorem writeByte_eq (mem : BitVec 64 → BitVec 8) (a v : BitVec 64) :
    writeByte mem a (v.extractLsb' 0 8) = writeBytes mem a v 0 := by
  funext x
  simp only [writeByte, beq_self_sub x a]
  refine chain_eq (n := 0) (f := fun d => if d == 0#64 then _ else mem x) ?_ ?_
  · intro k hk; obtain rfl : k = 0 := by omega
    rfl
  · intro d hd; simp only [ne_of_far (k := 0) (by decide) hd (by decide), Bool.false_eq_true, ↓reduceIte]

theorem writeU16_eq (mem : BitVec 64 → BitVec 8) (a v : BitVec 64) :
    writeU16 mem a (v.extractLsb' 0 16) = writeBytes mem a v 1 := by
  funext x
  simp only [writeU16, writeByte, beq_self_sub x a, beq_add]
  rw [byte_of_low v (by decide), byte_of_low v (by decide)]
  refine chain_eq (n := 1)
    (f := fun d => if d == 1#64 then _ else if d == 0#64 then _ else mem x) ?_ ?_
  · intro k hk
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro d hd
    simp only [ne_of_far (k := 0) (by decide) hd (by decide), ne_of_far (k := 1) (by decide) hd (by decide),
      Bool.false_eq_true, ↓reduceIte]

theorem writeU32_eq (mem : BitVec 64 → BitVec 8) (a v : BitVec 64) :
    writeU32 mem a (v.extractLsb' 0 32) = writeBytes mem a v 3 := by
  funext x
  simp only [writeU32, writeByte, beq_self_sub x a, beq_add]
  rw [byte_of_low v (by decide), byte_of_low v (by decide), byte_of_low v (by decide), byte_of_low v (by decide)]
  refine chain_eq (n := 3)
    (f := fun d => if d == 3#64 then _ else if d == 2#64 then _ else if d == 1#64 then _ else
      if d == 0#64 then _ else mem x) ?_ ?_
  · intro k hk
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  · intro d hd
    simp only [ne_of_far (k := 0) (by decide) hd (by decide), ne_of_far (k := 1) (by decide) hd (by decide),
      ne_of_far (k := 2) (by decide) hd (by decide), ne_of_far (k := 3) (by decide) hd (by decide),
      Bool.false_eq_true, ↓reduceIte]

theorem writeU64_eq (mem : BitVec 64 → BitVec 8) (a v : BitVec 64) : writeU64 mem a v = writeBytes mem a v 7 := by
  funext x
  simp only [writeU64, writeByte, beq_self_sub x a, beq_add]
  refine chain_eq (n := 7)
    (f := fun d => if d == 7#64 then _ else if d == 6#64 then _ else if d == 5#64 then _ else if d == 4#64 then _ else
      if d == 3#64 then _ else if d == 2#64 then _ else if d == 1#64 then _ else if d == 0#64 then _ else mem x) ?_ ?_
  · intro k hk
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
  · intro d hd
    simp only [ne_of_far (k := 0) (by decide) hd (by decide), ne_of_far (k := 1) (by decide) hd (by decide),
      ne_of_far (k := 2) (by decide) hd (by decide), ne_of_far (k := 3) (by decide) hd (by decide),
      ne_of_far (k := 4) (by decide) hd (by decide), ne_of_far (k := 5) (by decide) hd (by decide),
      ne_of_far (k := 6) (by decide) hd (by decide), ne_of_far (k := 7) (by decide) hd (by decide),
      Bool.false_eq_true, ↓reduceIte]

/-! ### The model in the configuration of this processor -/

/-- Addresses are physical addresses, for the program and for its data: address translation is off, or it does not
    apply, because the program and its data are in M-mode. This processor implements these modes. A program leaves them
    with a write to `satp` followed by `mret`, `sret` or a write to `mstatus`. -/
def Direct (st : Stage3State) : Prop :=
  satpMode st.satp = SATP_MODE_BARE ∨ effectivePriv st.privMode st.mstatus = PRIV_M

theorem Direct.priv {st : Stage3State} (h : Direct st) : satpMode st.satp = SATP_MODE_BARE ∨ st.privMode = PRIV_M := by
  refine h.imp id fun h => Classical.byContradiction fun hp => hp ?_
  rwa [effectivePriv_of_ne_m hp] at h

/-- Without translation only the PMP entries decide. -/
theorem translate_direct {st : Stage3State} (h : satpMode st.satp = SATP_MODE_BARE ∨ st.privMode = PRIV_M)
    (va : BitVec 64) (n : Nat) (acc : MemAccess) : translateStage3 st va n acc =
      if pmpAllow8Range st st.privMode va n (accessToPmpMask acc) then .ok va else .accessFault := by
  have h1 : (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = true := by
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]; exact h.symm
  have h2 : crossesPageSv39 st va n = false := by
    unfold crossesPageSv39
    rcases h with h | h
    · rw [h, show (SATP_MODE_BARE == SATP_MODE_SV39) = false from rfl, Bool.and_false, Bool.false_and]
    · rw [h, show (PRIV_M != PRIV_M) = false from rfl, Bool.false_and, Bool.false_and]
  unfold translateStage3
  change (match (if (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = true then TransResult.ok va else _) with
    | .ok pa => (if crossesPageSv39 st va n = true then _ else
        if pmpAllow8Range st st.privMode pa n (accessToPmpMask acc) = true then TransResult.ok pa else .accessFault)
    | .pageFault => .pageFault | .accessFault => .accessFault | .misaligned => .misaligned) = _
  rw [h1]
  change (if crossesPageSv39 st va n = true then _ else _) = _
  rw [h2]; rfl

theorem Direct.dataTranslate {st : Stage3State} (h : Direct st) (va : BitVec 64) (n : Nat) (acc : MemAccess) :
    translateStage3 st.dataView va n acc =
      if pmpAllow8Range st (effectivePriv st.privMode st.mstatus) va n (accessToPmpMask acc) then .ok va
      else .accessFault :=
  translate_direct (st := st.dataView) h va n acc

/-- `mtval` for data that PMP refuses. -/
theorem Direct.faultAddr {st : Stage3State} (h : Direct st) (va : BitVec 64) (n : Nat) (acc : MemAccess) :
    accessFaultAddr3 st.dataView va n acc =
      accessFaultAddr (pmpAllow8 st (effectivePriv st.privMode st.mstatus) · (accessToPmpMask acc)) va va n := by
  unfold accessFaultAddr3
  rw [h.dataTranslate]
  cases ha : va &&& BitVec.ofNat 64 (n - 1) == 0#64
  · cases h1 : pmpAllow8Range st (effectivePriv st.privMode st.mstatus) va 1 (accessToPmpMask acc)
    · exact (accessFaultAddr_first _ va va n h1).symm
    · rfl
  · exact (accessFaultAddr_aligned _ va va n (beq_iff_eq.mp ha)).symm

theorem Direct.bumpDataWalk {st : Stage3State} (h : Direct st) : bumpDataWalk st = st := by
  unfold PhysProofISA.Stage3Isa.bumpDataWalk
  rcases h with h | h
  · rw [h, show (SATP_MODE_BARE == SATP_MODE_SV39) = false from rfl, Bool.and_false]; rfl
  · rw [h]; rfl

theorem Direct.bumpWalk {st : Stage3State} (h : Direct st) : bumpWalk st = st := by
  unfold PhysProofISA.Stage3Isa.bumpWalk
  rcases h.priv with h | h
  · rw [h, show (SATP_MODE_BARE == SATP_MODE_SV39) = false from rfl, Bool.and_false]; rfl
  · rw [h]; rfl

/-! ### Control registers of the model -/

/-- The value that the register `c` of the processor has in the state `st` of the model. The model keeps the number of
    steps and, for each counter, the difference to it; the processor keeps the sums. -/
def csrOf (st : Stage3State) : Csr → BitVec 64
  | .mstatus => st.mstatus
  | .mtvec => st.mtvec
  | .mepc => st.mepc
  | .mcause => st.mcause
  | .mtval => st.mtval
  | .pmpcfg0 => st.pmpcfg0
  | .pmpaddr 0 => st.pmpaddr0
  | .pmpaddr 1 => st.pmpaddr1
  | .pmpaddr 2 => st.pmpaddr2
  | .pmpaddr 3 => st.pmpaddr3
  | .pmpaddr 4 => st.pmpaddr4
  | .pmpaddr 5 => st.pmpaddr5
  | .pmpaddr 6 => st.pmpaddr6
  | .pmpaddr 7 => st.pmpaddr7
  | .satp => st.satp
  | .mscratch => st.aux.mscratch
  | .menvcfg => st.aux.menvcfg
  | .senvcfg => st.aux.senvcfg
  | .stvec => st.aux.stvec
  | .sscratch => st.aux.sscratch
  | .sepc => st.aux.sepc
  | .scause => st.aux.scause
  | .stval => st.aux.stval
  | .cycle => BitVec.ofNat 64 st.mcycle + st.aux.cycleOff
  | .instret => BitVec.ofNat 64 st.mcycle + st.aux.instretOff

theorem csrOf_writeReg (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) : csrOf (writeReg3 st rd v) = csrOf st := by
  unfold writeReg3; split <;> rfl

theorem priv_writeReg (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    (writeReg3 st rd v).privMode = st.privMode := by
  unfold writeReg3; split <;> rfl

theorem halted_writeReg (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    (writeReg3 st rd v).halted = st.halted := by
  unfold writeReg3; split <;> rfl

end PhysProofSoC.Core64
