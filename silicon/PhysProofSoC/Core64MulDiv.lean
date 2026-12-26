import PhysProofSoC.Core64Cycle
import PhysProofSoC.MulDiv

/-!
# PhysProofSoC.Core64MulDiv — the multiply and divide unit in the circuit

`muldiv_run` follows an instruction of the M extension through its 66 cycles after fetch and decode: one that takes the
absolute values, 64 rounds, and one that puts the sign back and writes `rd`. `PhysProofSoC.MulDiv.compute_eq` says that
the result is that of the ISA model. The number of cycles is the same for all operands.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl PhysProofSoC.MulDiv
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {s : State R M} {st : Stage3State} {f3 : BitVec 3} {w : Bool} {a b : BitVec 64}

/-! ### Operands -/

/-- The fields of the instruction that the unit uses: `funct3`, and whether it works on words. -/
structure Fields (s : State R M) (f3 : BitVec 3) (w : Bool) : Prop where
  f3 : val s .f3 = f3
  op : (val s .op).extractLsb' 3 1 = BitVec.ofBool w

theorem Fields.next (f : Fields s f3 w) {s' : State R M} (h : s'.reg .ir = s.reg .ir) : Fields s' f3 w := by
  refine ⟨?_, ?_⟩
  · rw [← f.f3, val_eq, val_eq]; change (s'.reg .ir).extractLsb' 12 3 = (s.reg .ir).extractLsb' 12 3; rw [h]
  · rw [← f.op, val_eq, val_eq]
    change ((s'.reg .ir).extractLsb' 0 7).extractLsb' 3 1 = ((s.reg .ir).extractLsb' 0 7).extractLsb' 3 1; rw [h]

private theorem oneOf_signedA (f3 : BitVec 3) : BitVec.ofBool (f3 == 1#3) ||| (BitVec.ofBool (f3 == 2#3) |||
    (BitVec.ofBool (f3 == 4#3) ||| BitVec.ofBool (f3 == 6#3))) = BitVec.ofBool (signedA f3) := by revert f3; decide
private theorem oneOf_signedB (f3 : BitVec 3) : BitVec.ofBool (f3 == 1#3) ||| (BitVec.ofBool (f3 == 4#3) |||
    BitVec.ofBool (f3 == 6#3)) = BitVec.ofBool (signedB f3) := by revert f3; decide
private theorem oneOf_fromLo (f3 : BitVec 3) : BitVec.ofBool (f3 == 0#3) ||| (BitVec.ofBool (f3 == 4#3) |||
    BitVec.ofBool (f3 == 5#3)) = BitVec.ofBool (fromLo f3) := by revert f3; decide

theorem ofBool_ite {α : Type} (c : Bool) (x y : α) :
    (if BitVec.ofBool c = 1#1 then x else y) = if c then x else y := by cases c <;> rfl

private theorem operand_eq (w sg : Bool) (x : BitVec 64) :
    (if BitVec.ofBool w = 1#1 then
      (if BitVec.ofBool sg = 1#1 then (x.extractLsb' 0 32).signExtend 64 else (x.extractLsb' 0 32).zeroExtend 64)
      else x) = operand w sg x := by
  rw [ofBool_ite, ofBool_ite]; rfl

theorem mdA_eq (f : Fields s f3 w) : val s .mdA = operand w (signedA f3) (s.reg .a) := by
  rw [val_eq]
  change (if (val s .op).extractLsb' 3 1 = 1#1 then (if BitVec.ofBool (val s .f3 == 1#3) ||| (BitVec.ofBool
    (val s .f3 == 2#3) ||| (BitVec.ofBool (val s .f3 == 4#3) ||| BitVec.ofBool (val s .f3 == 6#3))) = 1#1 then
      (val s .aw).signExtend 64 else (val s .aw).zeroExtend 64) else s.reg .a) = _
  rw [f.f3, f.op, oneOf_signedA, val_eq s .aw]
  exact operand_eq _ _ _

theorem mdB_eq (f : Fields s f3 w) : val s .mdB = operand w (signedB f3) (s.reg .b) := by
  rw [val_eq]
  change (if (val s .op).extractLsb' 3 1 = 1#1 then (if BitVec.ofBool (val s .f3 == 1#3) ||| (BitVec.ofBool
    (val s .f3 == 4#3) ||| BitVec.ofBool (val s .f3 == 6#3)) = 1#1 then
      (val s .bw).signExtend 64 else (val s .bw).zeroExtend 64) else s.reg .b) = _
  rw [f.f3, f.op, oneOf_signedB, val_eq s .bw]
  exact operand_eq _ _ _

private theorem top_bit (x : BitVec 64) : x.extractLsb' 63 1 = BitVec.ofBool x.msb := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  by_cases h : 2 ^ (64 - 1) ≤ x.toNat
  · rw [decide_eq_true h]; change _ = 1; omega
  · rw [decide_eq_false h]; change _ = 0; omega

theorem mdNegA_eq (f : Fields s f3 w) (ha : val s .mdA = a) : val s .mdNegA = BitVec.ofBool (isNeg (signedA f3) a) := by
  rw [val_eq]
  change (BitVec.ofBool (val s .f3 == 1#3) ||| (BitVec.ofBool (val s .f3 == 2#3) ||| (BitVec.ofBool (val s .f3 == 4#3) |||
    BitVec.ofBool (val s .f3 == 6#3)))) &&& (val s .mdA).extractLsb' 63 1 = _
  rw [f.f3, ha, oneOf_signedA, top_bit, BitVec.ofBool_and_ofBool]; rfl

theorem mdNegB_eq (f : Fields s f3 w) (hb : val s .mdB = b) : val s .mdNegB = BitVec.ofBool (isNeg (signedB f3) b) := by
  rw [val_eq]
  change (BitVec.ofBool (val s .f3 == 1#3) ||| (BitVec.ofBool (val s .f3 == 4#3) ||| BitVec.ofBool (val s .f3 == 6#3))) &&&
    (val s .mdB).extractLsb' 63 1 = _
  rw [f.f3, hb, oneOf_signedB, top_bit, BitVec.ofBool_and_ofBool]; rfl

private theorem one_bit (x : BitVec 1) : x = BitVec.ofBool (x == 1#1) := by revert x; decide

theorem mdNeg_eq (f : Fields s f3 w) (ha : val s .mdA = a) (hb : val s .mdB = b) :
    val s .mdNeg = BitVec.ofBool (negated f3 a b) := by
  rw [val_eq]
  change (if (val s .f3).extractLsb' 2 1 = 1#1 then (if (val s .f3).extractLsb' 1 1 = 1#1 then val s .mdNegA else
    (val s .mdNegA ^^^ val s .mdNegB) &&& ~~~BitVec.ofBool (val s .mdB == 0#64)) else val s .mdNegA ^^^ val s .mdNegB) = _
  rw [mdNegA_eq f ha, mdNegB_eq f hb, f.f3, hb, one_bit (f3.extractLsb' 2 1), one_bit (f3.extractLsb' 1 1), ofBool_ite,
    ofBool_ite]
  unfold negated isDiv isRem
  generalize isNeg (signedA f3) a = x
  generalize isNeg (signedB f3) b = y
  generalize (f3.extractLsb' 2 1 == 1#1) = u
  generalize (f3.extractLsb' 1 1 == 1#1) = v
  generalize (b == 0#64) = z
  revert x y u v z; decide

/-! ### Rounds -/

/-- The unit has done `k` rounds for an instruction with the fields `f3` and `w`, whose operands are `a` and `b`. -/
structure Rounds (s : State R M) (st : Stage3State) (ir : BitVec 32) (f3 : BitVec 3) (w : Bool) (a b : BitVec 64)
    (k : Nat) : Prop where
  phase  : s.reg .phase = Phase.mulDiv
  data   : RelData s st
  pc     : s.reg .pc = st.pc
  ir     : s.reg .ir = ir
  fields : Fields s f3 w
  cnt    : s.reg .cnt = BitVec.ofNat 7 (64 - k)
  neg    : s.reg .neg = BitVec.ofBool (negated f3 a b)
  m      : s.reg .b = mag (signedB f3) b
  pair   : (s.reg .hi, s.reg .a) = rounds (round f3 (mag (signedB f3) b)) k (0#64, mag (signedA f3) a)

theorem phase_mulDiv (h : s.reg .phase = Phase.mulDiv) :
    val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 ∧ val s .inMulDiv = 1#1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

/-- The first cycle takes the absolute values of the operands. -/
theorem muldiv_start (h : s.reg .phase = Phase.exec) (hr : Rel s st) (f : Flags s .mulDiv) (g : Fields s f3 w)
    (ha : operand w (signedA f3) (s.reg .a) = a) (hb : operand w (signedB f3) (s.reg .b) = b) :
    Rounds (core.step s) st (s.reg .ir) f3 w a b 0 ∧ tx s = [] := by
  have hj : val s .jump = 0#1 := by rw [jump_eq, f.jal, f.jalr, f.branch]; simp
  have hl : val s .isLoad = 0#1 := f.load
  have hs : val s .isStore = 0#1 := f.store
  have ht : val s .trap = 0#1 := by
    rw [trap_eq, f.illegal, f.ecall, f.ebreak, memFault_eq, hl, hs, misaligned_eq, hj]; simp
  have hm : val s .mdStart = 1#1 := (mdStart_eq h).trans f.mulDiv
  have hsl : val s .startLoad = 0#1 := by rw [startLoad_eq h, hl, BitVec.zero_and]
  have hd := data_same hr.data (f.quiet h (by decide)) (by rw [store_eq h, hs, BitVec.zero_and])
    (by rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]; simp)
  have hA := (mdA_eq g).trans ha
  have hB := (mdB_eq g).trans hb
  have hdec : BitVec.ofBool (s.reg .phase == Phase.decode) = 0#1 := by rw [h]; decide
  have hir : (core.step s).reg .ir = s.reg .ir := by
    change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else s.reg .ir) = _
    rw [hdec]; rfl
  refine ⟨⟨?_, hd, (exec_pc_stay h (.inr (.inr hm))).trans hr.pc, hir, g.next hir, ?_, ?_, ?_, ?_⟩,
    tx_nil h f (by decide)⟩
  · rw [exec_phase h, ht, f.wfi, hsl, hm]; rfl
  · change (if val s .inMulDiv = 1#1 then _ else 64#7) = _
    rw [(exec_not_late h).1]; rfl
  · change (if val s .inExec = 1#1 then val s .mdNeg else _) = _
    rw [(phase_exec h).2.1, mdNeg_eq g hA hB]; rfl
  · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else if val s .mdStart = 1#1 then
      (if val s .mdNegB = 1#1 then 0#64 - val s .mdB else val s .mdB) else _) = _
    rw [hdec, hm, mdNegB_eq g hB, hB, ofBool_ite]; rfl
  · refine Prod.ext ?_ ?_
    · change (if val s .inMulDiv = 1#1 then _ else 0#64) = _
      rw [(exec_not_late h).1]; rfl
    · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else if val s .mdStart = 1#1 then
        (if val s .mdNegA = 1#1 then 0#64 - val s .mdA else val s .mdA) else _) = _
      rw [hdec, hm, mdNegA_eq g hA, hA, ofBool_ite]; rfl

/-- One round. -/
theorem muldiv_round {ir : BitVec 32} {k : Nat} (h : Rounds s st ir f3 w a b k) (hk : k < 64) :
    Rounds (core.step s) st ir f3 w a b (k + 1) ∧ tx s = [] := by
  obtain ⟨p0, p1, p2, p3⟩ := phase_mulDiv h.phase
  have hc : BitVec.ofBool (s.reg .cnt == 0#7) = 0#1 := by
    rw [h.cnt, beq_eq_false_iff_ne.mpr]
    · rfl
    · rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hl : val s .late = 0#1 := by rw [late_eq, p2, hc]; simp
  have pt : val s .inTrap = 0#1 := by rw [inTrap_eq, h.phase]; rfl
  have hm : val s .mdStart = 0#1 := by
    rw [val_eq]; change val s .inExec &&& _ = _; rw [p1, BitVec.zero_and]
  have hdec : BitVec.ofBool (s.reg .phase == Phase.decode) = 0#1 := by rw [h.phase]; decide
  obtain ⟨i1, i2, i3, i4⟩ := idle p1 hl pt
  have hir : (core.step s).reg .ir = s.reg .ir := by
    change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else s.reg .ir) = _
    rw [hdec]; rfl
  refine ⟨⟨?_, data_same h.data (quiet_idle p0 p1 pt) i1 i2, i4.trans h.pc, hir.trans h.ir, h.fields.next hir, ?_, ?_, ?_, ?_⟩, i3⟩
  · change (if val s .inFetch = 1#1 then _ else if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else
      if val s .inExec = 1#1 then _ else if val s .late ||| val s .inTrap = 1#1 then _ else s.reg .phase) = _
    rw [p0, hdec, p1, hl, pt, h.phase]; rfl
  · change (if val s .inMulDiv = 1#1 then s.reg .cnt - 1#7 else _) = _
    rw [p3, h.cnt]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 7 (64 - k) - 1#7).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · change (if val s .inExec = 1#1 then _ else s.reg .neg) = _
    rw [p1]; exact h.neg
  · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else if val s .mdStart = 1#1 then _ else
      s.reg .b) = _
    rw [hdec, hm]; exact h.m
  · rw [rounds_succ, ← h.pair, ← h.m]
    have hsum : val s .mdSum = (s.reg .hi).zeroExtend 65 +
        if (s.reg .a).extractLsb' 0 1 = 1#1 then (s.reg .b).zeroExtend 65 else 0#65 := val_eq s _
    have hrest : val s .mdRest = s.reg .hi ++ (s.reg .a).extractLsb' 63 1 := val_eq s _
    have hdiff : val s .mdDiff = val s .mdRest - (s.reg .b).zeroExtend 65 := val_eq s _
    have hfits : val s .mdFits = BitVec.ofBool (!BitVec.ult (val s .mdRest) ((s.reg .b).zeroExtend 65)) := by
      rw [val_eq]; change ~~~BitVec.ofBool _ = _; exact BitVec.not_ofBool ..
    have e1 : (core.step s).reg .hi = if (val s .f3).extractLsb' 2 1 = 1#1 then
        (if val s .mdFits = 1#1 then (val s .mdDiff).extractLsb' 0 64 else (val s .mdRest).extractLsb' 0 64)
        else (val s .mdSum).extractLsb' 1 64 := by
      change (if val s .inMulDiv = 1#1 then _ else _) = _
      rw [p3]; rfl
    have e2 : (core.step s).reg .a = if (val s .f3).extractLsb' 2 1 = 1#1 then
        (s.reg .a).extractLsb' 0 63 ++ val s .mdFits
        else (val s .mdSum).extractLsb' 0 1 ++ (s.reg .a).extractLsb' 1 63 := by
      change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else if val s .mdStart = 1#1 then _ else
        if val s .inMulDiv = 1#1 then _ else _) = _
      rw [hdec, hm, p3]; rfl
    rw [e1, e2, h.fields.f3]
    unfold round
    by_cases hd : f3.extractLsb' 2 1 = 1#1
    · have hd' : isDiv f3 = true := beq_iff_eq.mpr hd
      simp only [hd, hd', ↓reduceIte, hdiff, hfits, hrest, ofBool_ite]; rfl
    · have hd' : isDiv f3 = false := beq_eq_false_iff_ne.mpr hd
      simp only [hd, hd', ↓reduceIte, hsum, Bool.false_eq_true]; rfl

/-- The last cycle puts the sign back and writes `rd`. -/
theorem muldiv_finish {ir : BitVec 32} (h : Rounds s st ir f3 w a b 64) {rd : BitVec 5}
    (hrd : ir.extractLsb' 7 5 = rd) :
    (core.step s).reg .phase = Phase.fetch ∧
      Rel (core.step s) { writeReg3 st rd (finish f3 w (negated f3 a b)
        (rounds (round f3 (mag (signedB f3) b)) 64 (0#64, mag (signedA f3) a))) with pc := st.pc + 4#64 } ∧
      tx s = [] := by
  obtain ⟨p0, p1, p2, p3⟩ := phase_mulDiv h.phase
  refine last_cycle p0 p1 (by rw [late_eq, p2, p3, h.cnt]; rfl)
    (by rw [inTrap_eq, h.phase]; rfl) (by rw [h.phase]; decide) h.data h.pc (by rw [val_eq]; change (s.reg .ir).extractLsb' 7 5 = _; rw [h.ir, hrd]) ?_
  rw [← h.pair]
  have hsel : val s .mdSel = if fromLo f3 then s.reg .a else s.reg .hi := by
    rw [val_eq]
    change (if BitVec.ofBool (val s .f3 == 0#3) ||| (BitVec.ofBool (val s .f3 == 4#3) |||
      BitVec.ofBool (val s .f3 == 5#3)) = 1#1 then s.reg .a else s.reg .hi) = _
    rw [h.fields.f3, oneOf_fromLo, ofBool_ite]
  have hcarry : val s .mdCarry = BitVec.ofBool (isDiv f3 || s.reg .a == 0#64) := by
    rw [val_eq]
    change (val s .f3).extractLsb' 2 1 ||| BitVec.ofBool (s.reg .a == 0#64) = _
    rw [h.fields.f3, one_bit (f3.extractLsb' 2 1), BitVec.ofBool_or_ofBool]; rfl
  have hsigned : val s .mdSigned = signed (negated f3 a b) (isDiv f3 || s.reg .a == 0#64)
      (if fromLo f3 then s.reg .a else s.reg .hi) := by
    rw [val_eq]
    change (if s.reg .neg = 1#1 then ~~~val s .mdSel + (if val s .mdCarry = 1#1 then 1#64 else 0#64) else val s .mdSel) = _
    rw [h.neg, hsel, hcarry, ofBool_ite, ofBool_ite]; rfl
  rw [val_eq]
  change (if val s .inMem = 1#1 then _ else if val s .inMulDiv = 1#1 then val s .mdVal else _) = _
  rw [p2, p3]
  change val s .mdVal = _
  rw [val_eq]
  change (if (val s .op).extractLsb' 3 1 = 1#1 then (val s .mdLow).signExtend 64 else val s .mdSigned) = _
  rw [val_eq s .mdLow]
  change (if (val s .op).extractLsb' 3 1 = 1#1 then ((val s .mdSigned).extractLsb' 0 32).signExtend 64 else
    val s .mdSigned) = _
  rw [h.fields.op, ofBool_ite, hsigned]; rfl

/-- **An instruction of the M extension** takes 66 cycles after fetch and decode, for all operands, and writes to `rd` what
    the ISA model says. -/
theorem muldiv_run (h : s.reg .phase = Phase.exec) (hr : Rel s st) (f : Flags s .mulDiv) (g : Fields s f3 w)
    (hw : w = true → f3 ≠ 1#3 ∧ f3 ≠ 2#3 ∧ f3 ≠ 3#3) {rd : BitVec 5} (hrd : (s.reg .ir).extractLsb' 7 5 = rd) :
    (∀ c, 0 < c → c < 66 → (core.run c s).reg .phase = Phase.mulDiv) ∧ (core.run 66 s).reg .phase = Phase.fetch ∧
      Rel (core.run 66 s) { writeReg3 st rd (model f3 w (s.reg .a) (s.reg .b)) with pc := st.pc + 4#64 } ∧
      sent 66 s = [] := by
  have inv (k : Nat) (hk : k ≤ 64) : Rounds (core.run (k + 1) s) st (s.reg .ir) f3 w (operand w (signedA f3) (s.reg .a))
      (operand w (signedB f3) (s.reg .b)) k ∧ sent (k + 1) s = [] := by
    induction k with
    | zero =>
      obtain ⟨h1, h2⟩ := muldiv_start h hr f g rfl rfl
      exact ⟨h1, by rw [sent, h2]; rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := muldiv_round h1 (by omega)
      exact ⟨by rw [run_add (k + 1) 1]; exact h3, by rw [sent_add (k + 1) 1, h2, sent, h4]; rfl⟩
  obtain ⟨h1, h2⟩ := inv 64 (Nat.le_refl _)
  obtain ⟨h3, h4, h5⟩ := muldiv_finish h1 hrd
  rw [← compute_eq f3 w hw]
  refine ⟨fun c c0 c1 => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    exact (inv k (by omega)).1.phase
  · rw [run_add 65 1]; exact h3
  · rw [run_add 65 1]; exact h4
  · rw [sent_add 65 1, h2, sent, h5]; rfl

end PhysProofSoC.Core64
