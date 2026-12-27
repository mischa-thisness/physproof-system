import PhysProofSoC.Core64Inside
import PhysProofISA.Stage3Clint

/-!
# PhysProofSoC.Core64ClintAccess — the cycle in which a load or store reaches the timer

`hit` is what the wire `dev` of `PhysProofSoC.Core64Clint` computes, in terms of `core` alone: the processor has a physical address
of the timer, PMP allows the access, and the width fits. `core` would raise an access fault in this cycle.

* `no_hit`: if the model finds no access to the timer (`clintAccess`), no cycle of the instruction is a `hit`.
* `reach`: if it finds one, `core` comes to this cycle with the address, the operands and the state of the model, and no
  cycle before it is a `hit`.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Clint (MSIP_ADDR MTIMECMP_ADDR MTIME_ADDR DataAccess dataAccessOf ClintReg Part clintAt clintAccess)
open PhysProofISA.Stage3Irq (fetchWord)

variable {s : State R M} {st : Stage3State}

/-! ### The cycle -/

/-- The access is aligned, has four or eight bytes, and lies in the doubleword at `a`. -/
def atDword (s : State R M) (a : BitVec 64) : BitVec 1 :=
  BitVec.ofBool ((val s .addr).extractLsb' 3 61 == a.extractLsb' 3 61) &&& (val s .aligned &&& (val s .size).extractLsb' 1 1)

/-- The access has four bytes and the address of `msip`. -/
def atWord (s : State R M) : BitVec 1 := BitVec.ofBool (val s .addr == MSIP_ADDR) &&& BitVec.ofBool (val s .size == 3#3)

/-- A load or store reaches a register of the timer in this cycle. -/
def hit (s : State R M) : BitVec 1 :=
  val s .inExec &&& (val s .isLoad ||| val s .isStore) &&&
    (val s .permitted &&& (atWord s ||| (atDword s MTIMECMP_ADDR ||| atDword s MTIME_ADDR)))

theorem hit_phase (h : s.reg .phase ≠ Phase.exec) : hit s = 0#1 := by
  have : val s .inExec = 0#1 := by
    rw [val_eq]; change BitVec.ofBool (s.reg .phase == Phase.exec) = _; rw [beq_eq_false_iff_ne.mpr h]; rfl
  unfold hit; rw [this, BitVec.zero_and, BitVec.zero_and]

theorem hit_kind (h1 : val s .isLoad = 0#1) (h2 : val s .isStore = 0#1) : hit s = 0#1 := by
  unfold hit; rw [h1, h2]; simp

theorem hit_refused (h : val s .permitted = 0#1) : hit s = 0#1 := by
  unfold hit; rw [h]; simp

theorem alignedWire_eq : val s .aligned = BitVec.ofBool ((val s .addr).extractLsb' 0 3 &&& val s .size == 0#3) := val_eq s _

theorem dword_part {a b : BitVec 64} : (a.extractLsb' 3 61 == b.extractLsb' 3 61) = decide (a.toNat / 8 = b.toNat / 8) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, toNat_part, toNat_part, decide_eq_true_eq]
  have := a.isLt; have := b.isLt; omega

theorem low3 (x : BitVec 64) : (x.extractLsb' 0 3).toNat = x.toNat % 8 := by rw [toNat_part]; omega

/-- The circuit finds the registers of the model. -/
theorem at_eq (hs : (val s .size).toNat = 0 ∨ (val s .size).toNat = 1 ∨ (val s .size).toNat = 3 ∨ (val s .size).toNat = 7) :
    atWord s ||| (atDword s MTIMECMP_ADDR ||| atDword s MTIME_ADDR) =
      BitVec.ofBool (clintAt (val s .addr) ((val s .size).toNat + 1)).isSome := by
  unfold atWord atDword
  rw [alignedWire_eq, dword_part, dword_part]
  have e := low3 (val s .addr)
  have hi (c : BitVec 64) : val s .addr = c ↔ (val s .addr).toNat = c.toNat := BitVec.toNat_inj.symm
  revert e hi hs
  generalize val s .addr = a
  generalize val s .size = z
  generalize a.extractLsb' 0 3 = l
  intro hs e hi
  have m3 : (l &&& 3#3 == 0#3) = decide (l.toNat % 4 = 0) := by clear e; revert l; decide
  have m7 : (l &&& 7#3 == 0#3) = decide (l.toNat = 0) := by clear e m3; revert l; decide
  have z4 : z = 0#3 ∨ z = 1#3 ∨ z = 3#3 ∨ z = 7#3 := by revert z; decide
  rcases z4 with rfl | rfl | rfl | rfl
  · simp [clintAt]
  · simp [clintAt]
  · rw [m3, e]
    simp only [clintAt, hi, show ((3#3).toNat + 1 = 8) = False by decide, show ((3#3).toNat + 1 = 4) = True by decide, ↓reduceIte,
      BitVec.ofBool_and_ofBool, BitVec.ofBool_or_ofBool, show (3#3).extractLsb' 1 1 = BitVec.ofBool true from rfl,
      show (3#3 == 3#3) = true from rfl]
    congr 1
    rw [show (a == MSIP_ADDR) = decide (a.toNat = MSIP_ADDR.toNat) by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, hi]]
    rw [show MSIP_ADDR.toNat = 0x02000000 from rfl, show MTIMECMP_ADDR.toNat = 0x02004000 from rfl, show MTIME_ADDR.toNat = 0x0200BFF8 from rfl,
      show (MTIMECMP_ADDR + 4#64).toNat = 0x02004004 from rfl, show (MTIME_ADDR + 4#64).toNat = 0x0200BFFC from rfl]
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    split
    · simp_all
    · simp only [Option.isSome_none, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · rw [m7, e]
    simp only [clintAt, hi, show ((7#3).toNat + 1 = 8) = True by decide, ↓reduceIte,
      BitVec.ofBool_and_ofBool, BitVec.ofBool_or_ofBool, show (7#3).extractLsb' 1 1 = BitVec.ofBool true from rfl,
      show (7#3 == 3#3) = false from rfl, Bool.and_false, Bool.false_or]
    congr 1
    rw [show MTIMECMP_ADDR.toNat = 0x02004000 from rfl, show MTIME_ADDR.toNat = 0x0200BFF8 from rfl]
    split
    · simp_all
    split
    · simp_all
    · simp only [Option.isSome_none, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega

/-- With the physical address in place, the cycle is a `hit` exactly if the model allows the access and finds a register. -/
theorem hit_placed {acc : MemAccess} {va pa : BitVec 64} (p : Placed s st acc va pa) {k : Kind} (f : Flags s k)
    (hk : IsAccess k acc) {n : Nat} (hn : (sizeOf (val s .f3)).toNat = n) :
    hit s = BitVec.ofBool (!dataCrosses st va (n + 1) && (dataOk st pa (n + 1) acc && (clintAt pa (n + 1)).isSome)) := by
  have hz := size_eq p.phase
  have ha := at_eq (s := s) (by rw [hz]; exact size_cases _)
  rw [p.addr, hz, hn] at ha
  have hf : val s .isLoad ||| val s .isStore = 1#1 := by
    rw [f.load, f.store]; rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  cases hc : dataCrosses st va (n + 1)
  · unfold hit
    rw [ha, hf, (phase_exec p.phase).2.1, (placed_checked p f hk hn hc).1, BitVec.ofBool_and_ofBool, Bool.not_false, Bool.true_and]
    exact (by decide : ∀ x : BitVec 1, 1#1 &&& 1#1 &&& x = x) _
  · refine hit_refused ?_
    rw [val_eq]; change _ &&& ~~~(val s .crosses ||| val s .needWalk) = _
    rw [(p.crosses hn).trans (by rw [hc]), p.need f hk]
    exact (by decide : ∀ x : BitVec 1, x &&& ~~~(BitVec.ofBool true ||| 0#1) = 0#1) _

/-! ### After the last cycle in the phase `exec` -/

theorem begins_one (h : s.reg .phase = Phase.fetch) (hq : s.reg .physical = 0#1) : val s .begins = 1#1 := by
  rw [begins_eq, (phase_fetch h).1, hq]; rfl

/-- A load or store that does not walk leaves the phase `exec`. -/
theorem access_leaves (h : s.reg .phase = Phase.exec) {k : Kind} (f : Flags s k) (hk : k = .load ∨ k = .store)
    (hx : val s .startWalk = 0#1) : (core.step s).reg .phase = Phase.fetch ∨ (core.step s).reg .phase = Phase.mem ∨
      (core.step s).reg .phase = Phase.trap := by
  rw [exec_phase h hx, f.wfi, start0 h f (by rcases hk with rfl | rfl <;> decide)]
  have hw : (if k = .wfi then 1#1 else 0#1) = 0#1 := by rcases hk with rfl | rfl <;> rfl
  rw [hw]
  generalize val s .trap = x; generalize val s .startLoad = y
  revert x y; decide

theorem late_fetch {p : BitVec 4} (h : s.reg .phase = p) (hp : p = Phase.mem ∨ p = Phase.trap) :
    (core.step s).reg .phase = Phase.fetch := by
  have h0 : val s .inFetch = 0#1 := by
    rw [val_eq]; simp only [wire, Expr.eval, Ref.val, h]; rcases hp with rfl | rfl <;> decide
  have h1 : val s .inExec = 0#1 := by
    rw [val_eq]; simp only [wire, Expr.eval, Ref.val, h]; rcases hp with rfl | rfl <;> decide
  have h2 : val s .late ||| val s .inTrap = 1#1 := by
    rw [late_eq, inTrap_eq, h, show val s .inMem = BitVec.ofBool (p == Phase.mem) by
      rw [val_eq]; simp only [wire, Expr.eval, Ref.val, h]]
    generalize val s .inMulDiv &&& _ = x
    rcases hp with rfl | rfl <;> revert x <;> decide
  rw [idle_phase h0 h1 (by rw [h]; rcases hp with rfl | rfl <;> decide), h2, h]
  rcases hp with rfl | rfl <;> rfl

/-- After this no cycle of the instruction is a `hit`. -/
theorem tail_quiet (h : s.reg .phase = Phase.exec) (h' : (core.step s).reg .phase = Phase.fetch ∨ (core.step s).reg .phase = Phase.mem ∨
      (core.step s).reg .phase = Phase.trap) {c : Nat} (hc : ∀ j, 0 < j → j < c → val (core.run j s) .begins = 0#1) (j : Nat) (h0 : 0 < j)
    (hj : j < c) : hit (core.run j s) = 0#1 := by
  have r1 : core.run 1 s = core.step s := rfl
  have r2 : core.run 2 s = core.step (core.step s) := rfl
  have late (h2 : (core.step (core.step s)).reg .phase = Phase.fetch) (h3 : (core.step s).reg .phase ≠ Phase.walk ∧ (core.step s).reg .phase ≠ Phase.entry)
      (h4 : (core.step s).reg .phase ≠ Phase.exec) : hit (core.run j s) = 0#1 := by
    by_cases j1 : j = 1
    · subst j1; exact hit_phase (by rw [r1]; exact h4)
    by_cases j2 : j = 2
    · subst j2; exact hit_phase (by rw [r2, h2]; decide)
    have := hc 2 (by decide) (by omega)
    rw [r2, begins_one h2 (phys_fetch h3.1 h3.2 h2)] at this
    cases this
  rcases h' with h1 | h1 | h1
  · by_cases j1 : j = 1
    · subst j1; exact hit_phase (by rw [r1, h1]; decide)
    have := hc 1 (by decide) (by omega)
    rw [r1, begins_one h1 (phys_fetch (by rw [h]; decide) (by rw [h]; decide) h1)] at this
    cases this
  · refine late ?_ (by rw [h1]; decide) (by rw [h1]; decide)
    exact late_fetch h1 (.inl rfl)
  · refine late ?_ (by rw [h1]; decide) (by rw [h1]; decide)
    exact late_fetch h1 (.inr rfl)

/-! ### The word of a load or store -/

/-- The word `w` is a load or store of the group `k` with the offset `imm`, for the circuit and for the model. -/
structure DataWord (w : BitVec 32) (k : Kind) (acc : MemAccess) (imm : BitVec 64) : Prop where
  kind  : IsAccess k acc
  flags : ∀ s : State R M, s.reg .ir = w → Flags s k
  off   : ∀ s : State R M, s.reg .ir = w → (if val s .isStore = 1#1 then val s .immSx else val s .immIx) = imm
  none  : ∀ st, dataAccessOf st (decodeStage3 w) = none →
    (sizeOf (w.extractLsb' 12 3)).toNat ≠ 3 ∧ (sizeOf (w.extractLsb' 12 3)).toNat ≠ 7
  some  : ∀ st a, dataAccessOf st (decodeStage3 w) = some a →
    a.acc = acc ∧ a.va = readReg3 st (w.extractLsb' 15 5) + imm ∧ a.width = (sizeOf (w.extractLsb' 12 3)).toNat + 1 ∧
    (acc = .read → a.rd = w.extractLsb' 7 5 ∧ a.signed = !(w.extractLsb' 12 3).getLsbD 2 ∨
      a.rd = w.extractLsb' 7 5 ∧ w.extractLsb' 12 3 = 3#3) ∧
    (acc = .write → a.val = readReg3 st (w.extractLsb' 20 5))

/-- Every word is a load or store, or neither for the circuit nor for the model. -/
theorem data_word (w : BitVec 32) : (∃ k acc imm, DataWord w k acc imm) ∨
    ((∀ s : State R M, s.reg .ir = w → val s .isLoad = 0#1 ∧ val s .isStore = 0#1) ∧
      ∀ st, dataAccessOf st (decodeStage3 w) = none) := by
  by_cases hl : w.extractLsb' 0 7 = 0b0000011#7
  · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hl (by decide)
    by_cases h7 : w.extractLsb' 12 3 = 7#3
    · refine .inr ⟨fun s hi => ?_, fun st => ?_⟩
      · have f : Flags s .illegal := by flags [hi, hl, h7, n1, n2, n3, n4, n5, n6]
        exact ⟨f.load, f.store⟩
      · unfold decodeStage3 decode
        simp only [hl, h7, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rfl
    refine .inl ⟨.load, .read, (w.extractLsb' 20 12).signExtend 64, .inl ⟨rfl, rfl⟩, fun s hi => ?_, fun s hi => ?_, fun st => ?_, fun st a => ?_⟩
    · rcases f3_cases (w.extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
      case inr.inr.inr.inr.inr.inr.inr => exact absurd h3 h7
      all_goals flags [hi, hl, h3, n1, n2, n3, n4, n5, n6]
    · have : val s .isStore = 0#1 := by
        rw [val_eq]; change BitVec.ofBool (val s .op == _) &&& _ = _
        rw [show val s .op = _ from op_val, hi, hl]; exact BitVec.zero_and
      rw [this, val_eq s .immIx]
      change (val s .immI).signExtend 64 = _
      rw [val_eq s .immI, ← hi]; rfl
    all_goals
      unfold decodeStage3 decode
      simp only [hl, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rcases f3_cases (w.extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
        simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, dataAccessOf] <;> first
        | exact absurd h3 h7
        | (intro h; cases h; done)
        | (intro _; decide)
        | (intro h; cases h; exact ⟨rfl, rfl, rfl, fun _ => .inl ⟨rfl, rfl⟩, nofun⟩)
        | (intro h; cases h; exact ⟨rfl, rfl, rfl, fun _ => .inr ⟨rfl, trivial⟩, nofun⟩)
  by_cases hs : w.extractLsb' 0 7 = 0b0100011#7
  · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hs (by decide)
    by_cases h7 : w.extractLsb' 12 3 = 0#3 ∨ w.extractLsb' 12 3 = 1#3 ∨ w.extractLsb' 12 3 = 2#3 ∨ w.extractLsb' 12 3 = 3#3
    case neg =>
      refine .inr ⟨fun s hi => ?_, fun st => ?_⟩
      · rcases f3_cases (w.extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> first
          | (refine absurd ?_ h7; simp [h3]; done)
          | (have f : Flags s .illegal := by flags [hi, hs, h3, n1, n2, n3, n4, n5, n6]
             exact ⟨f.load, f.store⟩)
      · unfold decodeStage3 decode
        simp only [hs, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rcases f3_cases (w.extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
          simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, dataAccessOf] <;> (refine absurd ?_ h7; simp [h3]; done)
    have F (s : State R M) (hi : s.reg .ir = w) : Flags s .store := by
      rcases h7 with h3 | h3 | h3 | h3 <;> flags [hi, hs, h3, n1, n2, n3, n4, n5, n6]
    refine .inl ⟨.store, .write, (w.extractLsb' 25 7 ++ w.extractLsb' 7 5 : BitVec 12).signExtend 64, .inr ⟨rfl, rfl⟩, F, fun s hi => ?_,
      fun st => ?_, fun st a => ?_⟩
    · rw [(F s hi).store, val_eq s .immSx]
      change (val s .immS).signExtend 64 = _
      rw [val_eq s .immS, ← hi]; rfl
    all_goals
      unfold decodeStage3 decode
      simp only [hs, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rcases h7 with h3 | h3 | h3 | h3 <;>
        simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, dataAccessOf] <;> first
        | (intro h; cases h; done)
        | (intro _; decide)
        | (intro h; cases h; exact ⟨rfl, rfl, rfl, nofun, fun _ => rfl⟩)
  refine .inr ⟨fun s hi => ⟨?_, ?_⟩, fun st => ?_⟩
  · rw [val_eq]; change BitVec.ofBool (val s .op == 0b0000011#7) &&& _ = _
    rw [show val s .op = _ from op_val, hi, beq_eq_false_iff_ne.mpr hl]; exact BitVec.zero_and
  · rw [val_eq]; change BitVec.ofBool (val s .op == 0b0100011#7) &&& _ = _
    rw [show val s .op = _ from op_val, hi, beq_eq_false_iff_ne.mpr hs]; exact BitVec.zero_and
  · unfold decodeStage3 decode
    simp only [beq_eq_false_iff_ne.mpr hl, beq_eq_false_iff_ne.mpr hs, Bool.false_eq_true, ↓reduceIte, apply_ite Stage3Instr.base,
      apply_ite (dataAccessOf st)]
    simp only [dataAccessOf, ite_self]

/-! ### The way to the access -/

theorem Walks.hit (h : Walks s) : hit s = 0#1 := by
  rcases h with h | h <;> exact hit_phase (by rw [h]; decide)

theorem Front.hit (h : Front s) : hit s = 0#1 := by
  rcases h with h | ⟨h, _⟩ | h
  · exact h.hit
  · exact hit_phase (by rw [h]; decide)
  · exact hit_phase (by rw [h]; decide)

/-- A cycle in which an address still has to be translated is no `hit`. -/
theorem hit_walk (h : val s .needWalk = 1#1) : hit s = 0#1 := by
  refine hit_refused ?_
  rw [val_eq]; change _ &&& ~~~(val s .crosses ||| val s .needWalk) = _
  rw [h]
  generalize val s .crosses = x
  exact (by decide : ∀ x y : BitVec 1, y &&& ~~~(x ||| 1#1) = 0#1) _ _

/-- **From the start of a load or store to its access.** Either the processor comes to the cycle `n` with the physical address, or the
    translation ends with an exception and no cycle is a `hit`. -/
theorem reach (h : Sync s st) (hh : st.halted = false) {w : BitVec 32} (hw : fetchWord st = some w) {k : Kind} {acc : MemAccess}
    {imm va : BitVec 64} (d : DataWord w k acc imm) (hva : readReg3 st (w.extractLsb' 15 5) + imm = va) :
    (∃ n pa, n ≤ 16 ∧ sent n s = [] ∧ (∀ j, j < n → hit (core.run j s) = 0#1) ∧ (∀ j, 0 < j → j ≤ n → Inside st (core.run j s)) ∧
      Placed (core.run n s) (bumpDataWalk (Stage3Clint.running st)) acc va pa ∧ (core.run n s).reg .ir = w ∧
      (core.run n s).reg .b = readReg3 st (w.extractLsb' 20 5)) ∨
    ((∀ pa, place (bumpDataWalk (Stage3Clint.running st)).dataView va acc ≠ .ok pa) ∧
      ∀ c, (∀ j, 0 < j → j < c → Inside st (core.run j s)) → ∀ j, j < c → hit (core.run j s) = 0#1) := by
  obtain ⟨m, hf⟩ := running st
  have hp : s.reg .phase = Phase.fetch := by rw [h.phase, hh]; rfl
  have F0 := fetched hp (h.phys hh) h.rel h.legal h.pc hh hf
  have ht := transTime_le (counted st) st.pc .exec
  generalize transTime (counted st) st.pc .exec = t at F0 ht
  unfold Fetched at F0
  replace hw : (match translateStage3 (bumpWalk (counted st)) st.pc 4 .exec with
    | .ok pa => if inDramRange pa 4 then some (readU32 st.mem pa) else none
    | _ => none) = some w := hw
  rw [show bumpDataWalk (Stage3Clint.running st) = bumpDataWalk (bumpWalk (counted st)) from rfl]
  generalize hk0 : ({ counted st with mmuWalks := m } : Stage3State) = stf at F0 hf
  rw [hf] at hw ⊢
  have fl : CsrLegal stf := by rw [← hk0]; exact h.legal
  have fp : stf.privMode = st.privMode := by rw [← hk0]
  have fr (x : BitVec 5) : readReg3 stf x = readReg3 st x := by rw [← hk0]; rfl
  rcases F0 with ⟨pa, e1, e2, r, t1, t2, t3, _, tw⟩ | ⟨e1, _⟩
  case inr =>
    exfalso
    split at hw
    · next pa hpa => rw [e1 pa hpa] at hw; cases hw
    · cases hw
  rw [e1] at hw
  simp only [e2, ↓reduceIte, Option.some.injEq] at hw
  rw [hw] at r
  have s2 : sent (t + 2) s = [] := by rw [sent_add, t1, List.nil_append]; exact two_quiet t2 t3
  have r2 : core.run (t + 2) s = core.step (core.step (core.run t s)) := by rw [run_add]; rfl
  rw [← r2] at r
  obtain ⟨r1, _, e2', e3⟩ := r.of_walks (st1 := bumpDataWalk stf) rfl
  have hl := e2' fl
  generalize bumpDataWalk stf = st1 at r1 hl e3 ⊢
  have w0 : ∀ j, 0 < j → j < t + 2 → Within st (core.run j s) := fun j j0 j1 => (tw j j0 j1).within
  have q0 : ∀ j, j < t + 2 → hit (core.run j s) = 0#1 := by
    intro j j1
    by_cases j0 : j = 0
    · subst j0; exact hit_phase (by rw [show core.run 0 s = s from rfl, hp]; decide)
    · exact (tw j (by omega) j1).hit
  have wx {s' : State R M} (a : s'.reg .ir = w) (b : s'.reg .priv = st.privMode)
      (c : s'.reg .phase = Phase.exec) : Within st s' :=
    ⟨by rw [begins_eq, (phase_exec c).1, BitVec.zero_and], by rw [c]; decide,
      fun _ => ⟨⟨pa, by rw [hf]; exact e1, e2, a.trans hw.symm⟩, b⟩⟩
  have w1 := within_snoc w0 (wx r.ir (r.rel.priv.trans fp) r.phase)
  have hrun (j : Nat) : core.run j (core.run (t + 2) s) = core.run (t + 2 + j) s := (run_add _ _ _).symm
  generalize hT : core.run (t + 2) s = T at r r1 hrun
  have f := d.flags T r.ir
  have hv : T.reg .a + (if val T .isStore = 1#1 then val T .immSx else val T .immIx) = va := by
    rw [d.off T r.ir, r.a, fr, hva]
  have hne : acc ≠ .exec := by rcases d.kind with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  cases hd : isDirect st1.dataView
  case true =>
    refine .inl ⟨t + 2, va, by omega, s2, q0, fun j j0 j1 => (w1 j j0 (by omega)).inside, ?_, by rw [hT]; exact r.ir,
      by rw [hT, r.b, fr]⟩
    rw [hT]
    refine ⟨r.phase, r1.rel, hl.satp, ?_, hv, .inl ⟨r.phys, hd⟩⟩
    unfold Core64.place; rw [hd]; rfl
  have e := data_translates r1.phase r1.phys r1.rel hl f d.kind hv hd
  have ht' := transTime_le st1.dataView va acc
  generalize transTime st1.dataView va acc = u at e ht'
  have qT : hit T = 0#1 := by
    refine hit_walk ?_
    rw [needWalk_view r1.rel hl.satp (acc := acc)
      (by rw [dataSide_exec r1.phase]; rcases d.kind with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      (not_walking (s := T) (by rw [r1.phase]; decide) (by rw [r1.phase]; decide)).1
      (by rw [(phase_exec r1.phase).1, (phase_exec r1.phase).2.1, f.load, f.store]
          rcases d.kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl) r1.phys]
    unfold view; rw [ite_eq_right hne, hd]; rfl
  have quiet (v : Nat) (hv : ∀ j, 0 < j → j < v → Walks (core.run j T)) (j : Nat) (hj : j < t + 2 + v) : hit (core.run j s) = 0#1 := by
    by_cases j1 : j < t + 2
    · exact q0 j j1
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j1)
    rw [← hrun]
    by_cases i0 : i = 0
    · subst i0; exact qT
    · exact (hv i (by omega) (by omega)).hit
  have fault {st' : Stage3State} (x : Trapped (core.run (u + 1) T) st1 st') (hw : ∀ j, 0 < j → j < u + 1 → Walks (core.run j T)) :
      ∀ c, (∀ j, 0 < j → j < c → Inside st (core.run j s)) → ∀ j, j < c → hit (core.run j s) = 0#1 := by
    intro c hc j hj
    by_cases j1 : j < t + 2 + (u + 1)
    · exact quiet _ hw j j1
    by_cases j2 : j = t + 2 + (u + 1)
    · subst j2; rw [← hrun]; exact hit_phase (by rw [x.phase]; decide)
    exfalso
    have b := (hc (t + 2 + (u + 1) + 1) (by omega) (by omega)).begins
    have hx : core.run (t + 2 + (u + 1) + 1) s = core.step (core.run (u + 1) T) := by rw [run_add _ 1, ← hrun]; rfl
    have hz := late_fetch x.phase (.inr rfl)
    rw [hx, begins_one hz (phys_fetch (by rw [x.phase]; decide) (by rw [x.phase]; decide) hz)] at b
    cases b
  cases hp : place st1.dataView va acc with
  | ok pa' =>
    rw [hp] at e
    obtain ⟨a, _, b, wk⟩ := e
    have hph : (core.run u T).reg .phase = Phase.exec := by rw [b.phase, ite_eq_right hne]
    have hir : (core.run u T).reg .ir = w := b.holds.ir.trans r.ir
    refine .inl ⟨t + 2 + u, pa', by omega, by rw [sent_add, s2, hT, a]; rfl, quiet u wk, fun j j0 j1 => ?_, ?_, by rw [← hrun]; exact hir,
      by rw [← hrun, b.holds.b, r.b, fr]⟩
    · by_cases j2 : j < t + 2 + 1
      · exact (w1 j j0 j2).inside
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show t + 2 ≤ j by omega)
      rw [← hrun]
      by_cases i1 : i < u
      · exact (wk i (by omega) i1).within.inside
      · obtain rfl : i = u := by omega
        exact (wx hir ((b.rel.priv.trans r1.rel.priv.symm).trans (r.rel.priv.trans fp)) hph).inside
    · rw [← hrun]
      refine ⟨hph, b.rel, hl.satp, hp, ?_, .inr ⟨b.phys, hd, b.pa⟩⟩
      rw [d.off _ hir, b.holds.a, r.a, fr, hva]
  | pageFault => rw [hp] at e; exact .inr ⟨fun _ x => (by cases x), fault e.2.2.1 e.2.2.2⟩
  | accessFault => rw [hp] at e; exact .inr ⟨fun _ x => (by cases x), fault e.2.2.1 e.2.2.2⟩
  | misaligned => rw [hp] at e; exact e.elim

/-! ### The two cases -/

theorem clintAt_width {pa : BitVec 64} {n : Nat} (h3 : n ≠ 3) (h7 : n ≠ 7) : clintAt pa (n + 1) = none := by
  unfold clintAt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Without an access to the timer** no cycle of the instruction is a `hit`. -/
theorem no_hit (h : Sync s st) (hh : st.halted = false) (hn : clintAccess st = none) {c : Nat}
    (hc : ∀ j, 0 < j → j < c → Inside st (core.run j s)) (j : Nat) (hj : j < c) : hit (core.run j s) = 0#1 := by
  have hp : s.reg .phase = Phase.fetch := by rw [h.phase, hh]; rfl
  by_cases j0 : j = 0
  · subst j0; exact hit_phase (by rw [show core.run 0 s = s from rfl, hp]; decide)
  by_cases he : (core.run j s).reg .phase = Phase.exec
  case neg => exact hit_phase he
  have hw := ((hc j (by omega) hj).exec he).1
  rcases data_word ((core.run j s).reg .ir) with ⟨k, acc, imm, d⟩ | ⟨x, _⟩
  case inr => exact hit_kind (x _ rfl).1 (x _ rfl).2
  generalize (core.run j s).reg .ir = w at hw d
  rcases reach h hh hw d rfl with ⟨n, pa, _, _, q, i, p, hir, _⟩ | ⟨_, q⟩
  case inr => exact q c hc j hj
  have f := d.flags _ hir
  have hk : k = .load ∨ k = .store := by rcases d.kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  by_cases j1 : j < n
  · exact q j j1
  by_cases j2 : j = n
  case neg =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j1)
    rw [run_add]
    refine tail_quiet p.phase (access_leaves p.phase f hk (startWalk_zero (p.need f d.kind))) (c := c - n) (fun i i0 i1 => ?_) u
      (by omega) (by omega)
    rw [← run_add]; exact (hc (n + i) (by omega) (by omega)).begins
  subst j2
  rw [hit_placed p f d.kind rfl]
  have h3 : val (core.run j s) .f3 = w.extractLsb' 12 3 := f3_val.trans (by rw [hir])
  rw [h3]
  unfold clintAccess at hn
  rw [hw] at hn
  dsimp only at hn
  cases ha : dataAccessOf st (decodeStage3 w) with
  | none => rw [clintAt_width (d.none st ha).1 (d.none st ha).2]; simp
  | some a =>
    obtain ⟨a1, a2, a3, _⟩ := d.some st a ha
    rw [ha] at hn
    dsimp only at hn
    rw [a1, a2, a3, translate_placed p.legal p.place] at hn
    cases c1 : dataCrosses (bumpDataWalk (Stage3Clint.running st)) (readReg3 st (w.extractLsb' 15 5) + imm)
        ((sizeOf (w.extractLsb' 12 3)).toNat + 1)
    · cases c2 : dataOk (bumpDataWalk (Stage3Clint.running st)) pa ((sizeOf (w.extractLsb' 12 3)).toNat + 1) acc
      · rfl
      · rw [c1, c2] at hn
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hn
        rw [hn]; rfl
    · rfl

/-- **An access to the timer.** `core` comes to the cycle `n`, where it has the address, the operands and the state of the model. -/
theorem the_hit (h : Sync s st) (hh : st.halted = false) {a : DataAccess} {r : ClintReg} {q : Part}
    (hn : clintAccess st = some (a, r, q)) : ∃ n pa w k imm, n ≤ 16 ∧ sent n s = [] ∧ (∀ j, j < n → hit (core.run j s) = 0#1) ∧
      (∀ j, 0 < j → j ≤ n → Inside st (core.run j s)) ∧ hit (core.run n s) = 1#1 ∧
      DataWord w k a.acc imm ∧ dataAccessOf st (decodeStage3 w) = some a ∧
      Placed (core.run n s) (bumpDataWalk (Stage3Clint.running st)) a.acc a.va pa ∧
      (core.run n s).reg .ir = w ∧ (core.run n s).reg .b = readReg3 st (w.extractLsb' 20 5) ∧ clintAt pa a.width = some (r, q) := by
  unfold clintAccess at hn
  cases hw : fetchWord st with
  | none => rw [hw] at hn; cases hn
  | some w =>
  rw [hw] at hn
  dsimp only at hn
  cases ha : dataAccessOf st (decodeStage3 w) with
  | none => rw [ha] at hn; cases hn
  | some a' =>
  rw [ha] at hn
  dsimp only at hn
  split at hn
  case h_2 => cases hn
  next pa' ht =>
  rw [Option.map_eq_some_iff] at hn
  obtain ⟨⟨r', q'⟩, hc, he⟩ := hn
  cases he
  rcases data_word w with ⟨k, acc, imm, d⟩ | ⟨_, x⟩
  case inr => rw [x st] at ha; cases ha
  obtain ⟨a1, a2, a3, _⟩ := d.some st a ha
  subst a1
  rcases reach h hh hw d a2.symm with ⟨n, pa, n16, hs, q, i, p, hir, hb⟩ | ⟨np, _⟩
  · have f := d.flags _ hir
    have h3 : val (core.run n s) .f3 = w.extractLsb' 12 3 := f3_val.trans (by rw [hir])
    rw [translate_placed p.legal p.place] at ht
    split at ht
    · split at ht <;> cases ht
    next c1 =>
    split at ht
    case isFalse => cases ht
    next c2 =>
    cases ht
    refine ⟨n, _, w, k, imm, n16, hs, q, i, ?_, d, ha, p, hir, hb, hc⟩
    rw [hit_placed p f d.kind rfl, h3, ← a3, hc, Bool.eq_false_iff.mpr c1, c2]; rfl
  · exfalso
    have hl : CsrLegal (bumpDataWalk (Stage3Clint.running st)) := by
      obtain ⟨m, hf⟩ := running st
      have : bumpDataWalk (Stage3Clint.running st) = bumpDataWalk { counted st with mmuWalks := m } := congrArg _ hf
      rw [this]; unfold bumpDataWalk; split <;> exact h.legal
    rw [translate_eq (st := (bumpDataWalk (Stage3Clint.running st)).dataView) hl.satp] at ht
    cases hq : place (bumpDataWalk (Stage3Clint.running st)).dataView a.va a.acc with
    | ok pa => exact np pa hq
    | pageFault => rw [hq] at ht; cases ht
    | accessFault => rw [hq] at ht; cases ht
    | misaligned => rw [hq] at ht; cases ht

/-- In this cycle `core` alone raises an exception: it changes nothing but its phase and the cause, and sends nothing. -/
theorem hit_rel {w : BitVec 32} {k : Kind} {acc : MemAccess} {imm va pa : BitVec 64} (d : DataWord w k acc imm)
    (p : Placed s st acc va pa) (hw : s.reg .ir = w) (hx : hit s = 1#1) : Rel (core.step s) st ∧ tx s = [] ∧ val s .writeRd = 0#1 ∧
      (core.step s).reg .physical = 0#1 := by
  have f := d.flags s hw
  have hk : k = .load ∨ k = .store := by rcases d.kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have h := hit_placed p f d.kind rfl
  rw [hx] at h
  have h' := (ofBool_eq_one _).mp h.symm
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h'
  obtain ⟨c1, c2, c3⟩ := h'
  obtain ⟨g1, _, g3⟩ := placed_checked p f d.kind rfl c1
  have h0 := startWalk_zero (p.need f d.kind)
  have out : allowed pa (sizeOf (val s .f3)).toNat = false ∧ inUart pa = false := by
    revert c3
    unfold clintAt
    rcases size_cases (val s .f3) with e | e | e | e <;> rw [e] <;> simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] <;>
      intro c3
    · cases c3
    · cases c3
    · split at c3
      · next e => subst e; decide
      split at c3
      · next e => subst e; decide
      split at c3
      · next e => subst e; decide
      split at c3
      · next e => subst e; decide
      split at c3
      · next e => subst e; decide
      · cases c3
    · split at c3
      · next e => subst e; decide
      split at c3
      · next e => subst e; decide
      · cases c3
  have t := access_trapped p.phase h0 p.rel f hk rfl g1 (by rw [p.addr, out.1, Bool.and_false]) g3
  refine ⟨t.rel, ?_, ?_, ?_⟩
  · have : val s .uartValid = 0#1 := by
      rw [uartValid_eq p.phase, storeUart_eq, isUart_eq, p.addr, out.2]
      simp
    rw [tx, this]; rfl
  · have e := exec_phase p.phase h0
    rw [t.phase] at e
    have ht : val s .trap = 1#1 := by
      revert e
      generalize val s .trap = x; generalize val s .isWfi = y; generalize val s .startLoad = z; generalize val s .mdStart = u
      revert x y z u; decide
    rw [val_eq]
    change _ &&& (val s .late ||| (val s .inExec &&& ~~~val s .trap &&& _)) = _
    rw [(phase_exec p.phase).2.1, (exec_not_late p.phase).2, ht]
    change _ &&& (0#1 ||| (1#1 &&& ~~~1#1 &&& _)) = _
    generalize (_ : BitVec 1) = x
    simp
  · obtain ⟨w1, w2⟩ := not_walking (s := s) (by rw [p.phase]; decide) (by rw [p.phase]; decide)
    change val s .startWalk ||| val s .inWalk ||| val s .inEntry = _
    rw [h0, w1, w2]; rfl

end PhysProofSoC.Core64
