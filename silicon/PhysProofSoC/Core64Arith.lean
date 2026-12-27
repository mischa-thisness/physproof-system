import PhysProofSoC.Core64MulDiv

/-!
# PhysProofSoC.Core64Arith — decoding and arithmetic

`Runs s st ins` says that the phase `exec` does what the model does for the instruction `ins`. This file proves it
for the opcodes OP, OP-IMM, OP-32 and OP-IMM-32, with the M extension.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

/-- How `core` treats an instruction. -/
inductive Support where
  /-- One cycle after fetch and decode, or two for a load. -/
  | quick
  /-- An instruction of the M extension: 66 cycles after fetch and decode. -/
  | mulDiv
  deriving DecidableEq

def support : Stage3Instr → Support
  | .mul .. | .mulhu .. | .divu .. | .remu .. | .mulDiv .. => .mulDiv
  | _ => .quick

/-- What the processor does while the model goes from `st` to `st'`. In `s` it is in the phase `exec`. -/
inductive Outcome (s : State R M) (st st' : Stage3State) : Prop where
  /-- It is ready for the next instruction after one cycle … -/
  | went (h : Went s (core.step s) st st') (hp : st'.halted = false)
  /-- … or, for a load from the memory, after two. -/
  | loaded (h1 : (core.step s).reg .phase = Phase.mem) (t1 : tx s = []) (t2 : tx (core.step s) = [])
      (h2 : (core.step (core.step s)).reg .phase = Phase.fetch) (hr : Rel (core.step (core.step s)) st')
      (hu : st'.uartTx = st.uartTx) (hp : st'.halted = false)
  /-- Both stop, after `wfi`. -/
  | halted (h : (core.step s).reg .phase = Phase.halted) (hr : Rel (core.step s) st') (hh : st'.halted = true)
      (hu : st'.uartTx = st.uartTx) (t : tx s = [])
  /-- An exception. The next cycle leads to the handler (`trap_cycle`). -/
  | trapped {st0 : Stage3State} (h : Trapped (core.step s) st0 st') (t : tx s = [])
      (hu : st0.uartTx = st.uartTx := by rfl) (hp : st0.halted = st.halted := by rfl)

/-- Between the first cycle of the phase `exec`, in `s`, and the last one the processor walks through page tables, and then it is
    in the phase `exec` again with the same instruction and in the same mode. -/
def Waits (s s' : State R M) : Prop :=
  Walks s' ∨ s'.reg .phase = Phase.exec ∧ s'.reg .ir = s.reg .ir ∧ s'.reg .priv = s.reg .priv

/-- The result of the phase `exec`. For a load or store the translation of its address can come first. -/
def Result (s : State R M) (st st' : Stage3State) : Support → Prop
  | .quick   => ∃ k, k ≤ 7 ∧ sent k s = [] ∧ Calm k s ∧ Outcome (core.run k s) st st' ∧
      ∀ j, 0 < j → j ≤ k → Waits s (core.run j s)
  | .mulDiv  => (core.run 66 s).reg .phase = Phase.fetch ∧ (core.run 66 s).reg .physical = 0#1 ∧ Rel (core.run 66 s) st' ∧ sent 66 s = [] ∧
      st'.uartTx = st.uartTx ∧ st'.halted = false ∧ ∀ j, 0 < j → j < 66 → (core.run j s).reg .phase = Phase.mulDiv

variable {s : State R M}

theorem Outcome.now {st st' : Stage3State} (h : Outcome s st st') : Result s st st' .quick :=
  ⟨0, by decide, rfl, .zero, h, fun _ a b => absurd a (by omega)⟩

theorem Result.went {st st' : Stage3State} (h : Went s (core.step s) st st') (hp : st'.halted = false) :
    Result s st st' .quick := (Outcome.went h hp).now

theorem Result.trapped {st st' : Stage3State} (h : Trapped (core.step s) st st') (t : tx s = []) :
    Result s st st' .quick := (Outcome.trapped h t).now

theorem runs_write {st : Stage3State} (h : st.halted = false) (rd : BitVec 5) (v p : BitVec 64) :
    ({ writeReg3 st rd v with pc := p } : Stage3State).halted = false := (halted_writeReg st rd v).trans h

theorem op_val : core.settle s .op = (s.reg .ir).extractLsb' 0 7 := val_eq s _
theorem f3_val : core.settle s .f3 = (s.reg .ir).extractLsb' 12 3 := val_eq s _
theorem f7_val : core.settle s .f7 = (s.reg .ir).extractLsb' 25 7 := val_eq s _
theorem rd_val : core.settle s .rd = (s.reg .ir).extractLsb' 7 5 := val_eq s _

theorem or_one (x : BitVec 1) : x ||| 1#1 = 1#1 := by revert x; decide

/-- The words that are compared as a whole have the opcode SYSTEM. -/
theorem not_system {w : BitVec 32} {c : BitVec 7} (h : w.extractLsb' 0 7 = c) (hc : c ≠ 0b1110011#7) :
    (w == encWfi) = false ∧ (w == encMret) = false ∧ (w == encEcall) = false ∧ (w == encEbreak) = false ∧
      (w == encSret) = false ∧ (w == 0x10200073#32) = false := by
  subst h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [beq_eq_false_iff_ne]; rintro rfl; exact hc rfl)

/-- Computes the decoder signals from facts about the fields of the word. -/
macro "flags" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (constructor <;> (rw [val_eq]; simp [wire, oneOf, Expr.eval, Ref.val, op_val, f3_val, f7_val, rd_val, $ls,*])))

theorem compute_result (h : s.reg .phase = Phase.exec) {st : Stage3State} (hp : st.halted = false) (hr : Rel s st) {k : Kind}
    (f : Flags s k) (hk : k = .lui ∨ k = .auipc ∨ k = .imm ∨ k = .reg ∨ k = .immW ∨ k = .regW) {rd : BitVec 5}
    {v : BitVec 64} (hrd : (s.reg .ir).extractLsb' 7 5 = rd) (hv : val s .result = v) :
    Result s st { writeReg3 st rd v with pc := st.pc + 4#64 } .quick :=
  .went (went_compute h hr f hk (rd_val.trans hrd) hv) (runs_write hp _ _ _)

/-! ### Arithmetic -/

theorem bit_word (c : Bool) : (0#63 ++ BitVec.ofBool c : BitVec 64) = if c then 1#64 else 0#64 := by
  cases c <;> rfl

theorem alu_eq : val s .alu = match (s.reg .ir).extractLsb' 12 3 with
    | 0#3 => if val s .isReg &&& (s.reg .ir).extractLsb' 30 1 = 1#1 then s.reg .a - val s .opB else s.reg .a + val s .opB
    | 1#3 => s.reg .a <<< (val s .shamt).toNat
    | 2#3 => if BitVec.slt (s.reg .a) (val s .opB) then 1#64 else 0#64
    | 3#3 => if BitVec.ult (s.reg .a) (val s .opB) then 1#64 else 0#64
    | 4#3 => s.reg .a ^^^ val s .opB
    | 5#3 => if (s.reg .ir).extractLsb' 30 1 = 1#1 then (s.reg .a).sshiftRight (val s .shamt).toNat
              else s.reg .a >>> (val s .shamt).toNat
    | 6#3 => s.reg .a ||| val s .opB
    | 7#3 => s.reg .a &&& val s .opB := by
  rw [val_eq]
  simp only [wire, sel8_eval, Ref.val, f3_val]
  generalize BitVec.extractLsb' 12 3 (s.reg .ir) = x
  revert x
  apply fin8_eta
  · rfl
  · rfl
  · exact bit_word _
  · exact bit_word _
  · rfl
  · rfl
  · rfl
  · rfl

theorem opB_eq : val s .opB = if val s .isReg = 1#1 then s.reg .b else ((s.reg .ir).extractLsb' 20 12).signExtend 64 := by
  rw [val_eq]
  change (if val s .isReg = 1#1 then s.reg .b else val s .immIx) = _
  rw [val_eq s .immIx]
  change (if _ then _ else (val s .immI).signExtend 64) = _
  rw [val_eq s .immI]; rfl

theorem shamt_eq : val s .shamt =
    if val s .isReg = 1#1 then (s.reg .b).extractLsb' 0 6 else (s.reg .ir).extractLsb' 20 6 := val_eq s _

/-- The program counter, the word and the operands that the phase `decode` leaves behind. -/
structure Ready (s : State R M) (st : Stage3State) (w : BitVec 32) : Prop where
  phase : s.reg .phase = Phase.exec
  phys  : s.reg .physical = 0#1
  runs  : st.halted = false
  rel   : Rel s st
  ir    : s.reg .ir = w
  a     : s.reg .a = readReg3 st (w.extractLsb' 15 5)
  b     : s.reg .b = readReg3 st (w.extractLsb' 20 5)

variable {st : Stage3State} {w : BitVec 32}

/-- The phase `exec` agrees with the model if the word means `ins`. -/
def Runs (s : State R M) (st : Stage3State) (ins : Stage3Instr) : Prop :=
  Result s st (s3ExecBody st st (s.reg .ir) ins) (support ins)

theorem f3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  revert x; decide

theorem part_part (x : BitVec 32) {a n b m : Nat} (h : b + m ≤ n) :
    (x.extractLsb' a n).extractLsb' b m = x.extractLsb' (a + b) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : b + i < n := by omega
  simp only [BitVec.getLsbD_extractLsb', this, decide_true, Bool.true_and, Nat.add_assoc]

theorem bit30_f7 {c : BitVec 7} (h : w.extractLsb' 25 7 = c) : w.extractLsb' 30 1 = c.extractLsb' 5 1 := by
  rw [← h, part_part w (by decide)]

theorem bit30_hi {c : BitVec 6} (h : w.extractLsb' 26 6 = c) : w.extractLsb' 30 1 = c.extractLsb' 4 1 := by
  rw [← h, part_part w (by decide)]

theorem alu_result (h : s.reg .phase = Phase.exec) (hp : st.halted = false) (hr : Rel s st) {k : Kind} (f : Flags s k)
    (hk : k = .reg ∨ k = .imm) {v : BitVec 64} (hv : val s .alu = v) :
    Result s st { writeReg3 st ((s.reg .ir).extractLsb' 7 5) v with pc := st.pc + 4#64 } .quick :=
  compute_result h hp hr f (by rcases hk with rfl | rfl <;> decide) rfl (by
    rw [result_eq h f (by rcases hk with rfl | rfl <;> decide), f.lui, f.auipc, f.jal, f.jalr, f.immW, f.regW, f.load, hv]; rcases hk with rfl | rfl <;> rfl)

/-- Closes goals about a wire that depends on the instruction word. -/
macro "wire_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (rw [val_eq]; simp [wire, oneOf, Expr.eval, Ref.val, op_val, f3_val, f7_val, rd_val,
      or_one, one_or, $ls,*]))

theorem runs_illegal (r : Ready s st w) (f : Flags s .illegal) : Runs s st (.base (.illegal w)) := by
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  exact .trapped (trapped_system h hr f (.inr (.inr ⟨rfl, rfl, rfl⟩))) (tx_nil h f (by decide))

theorem muldiv_result (h : s.reg .phase = Phase.exec) (hp : st.halted = false) (hr : Rel s st) (f : Flags s .mulDiv)
    {f3 : BitVec 3} {w : Bool} (g : Fields s f3 w) (hw : w = true → f3 ≠ 1#3 ∧ f3 ≠ 2#3 ∧ f3 ≠ 3#3) {v : BitVec 64}
    (hv : MulDiv.model f3 w (s.reg .a) (s.reg .b) = v) :
    Result s st { writeReg3 st ((s.reg .ir).extractLsb' 7 5) v with pc := st.pc + 4#64 } .mulDiv := by
  obtain ⟨h0, h1, h2, h3⟩ := muldiv_run h hr f g hw rfl
  rw [hv] at h2
  have h65 := h0 65 (by decide) (by decide)
  have h4 : (core.run 66 s).reg .physical = 0#1 := by
    rw [run_add 65 1] at h1 ⊢
    exact phys_fetch (by rw [h65]; decide) (by rw [h65]; decide) h1
  exact ⟨h1, h4, h2, h3, writeReg3_uart _ _ _, runs_write hp _ _ _, h0⟩

theorem exec_reg (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b0110011#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (s.reg .ir).extractLsb' 25 7 = 1#7
  · have f : Flags s .mulDiv := by flags [hop, h1, n1, n2, n3, n4, n5, n6]
    rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
      simp only [h1, h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte] <;>
      exact muldiv_result h hp hr f (w := false)
        ⟨f3_val.trans h3, by rw [show val s .op = _ from op_val.trans hop]; rfl⟩ nofun (by rw [ha, hb]; rfl)
  by_cases h0 : (s.reg .ir).extractLsb' 25 7 = 0#7
  · have h30 := bit30_f7 h0
    have f : Flags s .reg := by flags [hop, h0, n1, n2, n3, n4, n5, n6]
    rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
      simp only [h0, h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte] <;>
      refine alu_result h hp hr f (.inl rfl) ?_ <;>
      simp only [alu_eq, h3, h30, opB_eq, shamt_eq, f.reg, ha, hb, ↓reduceIte] <;> rfl
  by_cases h2 : (s.reg .ir).extractLsb' 25 7 = 0b0100000#7
  · have h30 := bit30_f7 h2
    rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
      simp only [h2, h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    case inl | inr.inr.inr.inr.inr.inl =>
      have f : Flags s .reg := by flags [hop, h2, h3, n1, n2, n3, n4, n5, n6]
      refine alu_result h hp hr f (.inl rfl) ?_
      simp only [alu_eq, h3, h30, opB_eq, shamt_eq, f.reg, ha, hb, ↓reduceIte]; rfl
    all_goals exact hi (by flags [hop, h2, h3, n1, n2, n3, n4, n5, n6])
  · replace h1 := beq_eq_false_iff_ne.mpr h1; replace h0 := beq_eq_false_iff_ne.mpr h0
    replace h2 := beq_eq_false_iff_ne.mpr h2
    simp only [h1, h0, h2, Bool.false_eq_true, ↓reduceIte]
    exact hi (by flags [hop, h0, h1, h2, n1, n2, n3, n4, n5, n6])

theorem exec_imm (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b0010011#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte]
  case inr.inl =>
    by_cases h0 : (s.reg .ir).extractLsb' 26 6 = 0#6
    · have f : Flags s .imm := by flags [hop, h3, h0, n1, n2, n3, n4, n5, n6]
      simp only [h0, BitVec.reduceBEq, ↓reduceIte]
      refine alu_result h hp hr f (.inr rfl) ?_
      simp only [alu_eq, h3, shamt_eq, f.reg, ha]; rfl
    · replace h0 := beq_eq_false_iff_ne.mpr h0
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact hi (by flags [hop, h3, h0, n1, n2, n3, n4, n5, n6])
  case inr.inr.inr.inr.inr.inl =>
    by_cases h0 : (s.reg .ir).extractLsb' 26 6 = 0#6
    · have f : Flags s .imm := by flags [hop, h3, h0, n1, n2, n3, n4, n5, n6]
      simp only [h0, BitVec.reduceBEq, ↓reduceIte]
      refine alu_result h hp hr f (.inr rfl) ?_
      simp only [alu_eq, h3, bit30_hi h0, shamt_eq, f.reg, ha]; rfl
    by_cases h1 : (s.reg .ir).extractLsb' 26 6 = 0b010000#6
    · have f : Flags s .imm := by flags [hop, h3, h1, n1, n2, n3, n4, n5, n6]
      simp only [h1, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine alu_result h hp hr f (.inr rfl) ?_
      simp only [alu_eq, h3, bit30_hi h1, shamt_eq, f.reg, ha]; rfl
    · replace h0 := beq_eq_false_iff_ne.mpr h0; replace h1 := beq_eq_false_iff_ne.mpr h1
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      exact hi (by flags [hop, h3, h0, h1, n1, n2, n3, n4, n5, n6])
  all_goals
    have f : Flags s .imm := by flags [hop, h3, n1, n2, n3, n4, n5, n6]
    refine alu_result h hp hr f (.inr rfl) ?_
    simp only [alu_eq, h3, opB_eq, f.reg, ha, reduceCtorEq, ↓reduceIte, BitVec.zero_and, BitVec.reduceEq]

/-! ### Arithmetic on words -/

theorem aluwx_eq : val s .aluwx = (val s .aluw).signExtend 64 := val_eq s _
theorem opBw_eq : val s .opBw =
    if val s .isRegW = 1#1 then (s.reg .b).extractLsb' 0 32 else ((s.reg .ir).extractLsb' 20 12).signExtend 32 := by
  rw [val_eq]
  change (if val s .isRegW = 1#1 then (s.reg .b).extractLsb' 0 32 else val s .immIw) = _
  rw [val_eq s .immIw]
  change (if _ then _ else (val s .immI).signExtend 32) = _
  rw [val_eq s .immI]; rfl
theorem shamtw_eq : val s .shamtw =
    if val s .isRegW = 1#1 then (s.reg .b).extractLsb' 0 5 else (s.reg .ir).extractLsb' 20 5 := val_eq s _
theorem aluw_eq : val s .aluw =
    if BitVec.ofBool ((s.reg .ir).extractLsb' 12 3 == 0#3) = 1#1 then
      (if val s .isRegW &&& (s.reg .ir).extractLsb' 30 1 = 1#1 then (s.reg .a).extractLsb' 0 32 - val s .opBw
        else (s.reg .a).extractLsb' 0 32 + val s .opBw)
    else if BitVec.ofBool ((s.reg .ir).extractLsb' 12 3 == 1#3) = 1#1 then
      (s.reg .a).extractLsb' 0 32 <<< (val s .shamtw).toNat
    else if (s.reg .ir).extractLsb' 30 1 = 1#1 then ((s.reg .a).extractLsb' 0 32).sshiftRight (val s .shamtw).toNat
    else (s.reg .a).extractLsb' 0 32 >>> (val s .shamtw).toNat := by
  rw [val_eq, ← f3_val, show (s.reg .a).extractLsb' 0 32 = val s .aw from (val_eq s .aw).symm]; rfl

theorem aluw_result (h : s.reg .phase = Phase.exec) (hp : st.halted = false) (hr : Rel s st) {k : Kind} (f : Flags s k)
    (hk : k = .regW ∨ k = .immW) {v : BitVec 32} (hv : val s .aluw = v) :
    Result s st { writeReg3 st ((s.reg .ir).extractLsb' 7 5) (v.signExtend 64) with pc := st.pc + 4#64 } .quick :=
  compute_result h hp hr f (by rcases hk with rfl | rfl <;> decide) rfl (by
    rw [result_eq h f (by rcases hk with rfl | rfl <;> decide), f.lui, f.auipc, f.jal, f.jalr, f.immW, f.regW, aluwx_eq, hv]; rcases hk with rfl | rfl <;> rfl)

theorem exec_immW (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b0011011#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3
  simp only [hop, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, Bool.false_and, Bool.true_and, ↓reduceIte]
  case inl =>
    have f : Flags s .immW := by flags [hop, h3, n1, n2, n3, n4, n5, n6]
    refine aluw_result h hp hr f (.inr rfl) ?_
    simp only [aluw_eq, h3, opBw_eq, f.regW, ha, reduceCtorEq, ↓reduceIte, BitVec.zero_and, BitVec.reduceEq]; rfl
  case inr.inl =>
    by_cases h0 : (s.reg .ir).extractLsb' 25 7 = 0#7
    · have f : Flags s .immW := by flags [hop, h3, h0, n1, n2, n3, n4, n5, n6]
      simp only [h0, BitVec.reduceBEq, ↓reduceIte]
      refine aluw_result h hp hr f (.inr rfl) ?_
      simp only [aluw_eq, h3, shamtw_eq, f.regW, ha]; rfl
    · replace h0 := beq_eq_false_iff_ne.mpr h0
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact hi (by flags [hop, h3, h0, n1, n2, n3, n4, n5, n6])
  case inr.inr.inr.inr.inr.inl =>
    by_cases h0 : (s.reg .ir).extractLsb' 25 7 = 0#7
    · have f : Flags s .immW := by flags [hop, h3, h0, n1, n2, n3, n4, n5, n6]
      simp only [h0, BitVec.reduceBEq, ↓reduceIte]
      refine aluw_result h hp hr f (.inr rfl) ?_
      simp only [aluw_eq, h3, bit30_f7 h0, shamtw_eq, f.regW, ha]; rfl
    by_cases h1 : (s.reg .ir).extractLsb' 25 7 = 0b0100000#7
    · have f : Flags s .immW := by flags [hop, h3, h1, n1, n2, n3, n4, n5, n6]
      simp only [h1, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine aluw_result h hp hr f (.inr rfl) ?_
      simp only [aluw_eq, h3, bit30_f7 h1, shamtw_eq, f.regW, ha]; rfl
    · replace h0 := beq_eq_false_iff_ne.mpr h0; replace h1 := beq_eq_false_iff_ne.mpr h1
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      exact hi (by flags [hop, h3, h0, h1, n1, n2, n3, n4, n5, n6])
  all_goals exact hi (by flags [hop, h3, n1, n2, n3, n4, n5, n6])

theorem exec_regW (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b0111011#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3
  simp only [hop, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (s.reg .ir).extractLsb' 25 7 = 0#7
  · rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
      simp only [h0, h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    case inl | inr.inl | inr.inr.inr.inr.inr.inl =>
      have f : Flags s .regW := by flags [hop, h0, h3, n1, n2, n3, n4, n5, n6]
      refine aluw_result h hp hr f (.inl rfl) ?_
      simp only [aluw_eq, h3, bit30_f7 h0, opBw_eq, shamtw_eq, f.regW, ha, hb]; rfl
    all_goals exact hi (by flags [hop, h0, h3, n1, n2, n3, n4, n5, n6])
  by_cases h2 : (s.reg .ir).extractLsb' 25 7 = 0b0100000#7
  · rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
      simp only [h2, h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    case inl | inr.inr.inr.inr.inr.inl =>
      have f : Flags s .regW := by flags [hop, h2, h3, n1, n2, n3, n4, n5, n6]
      refine aluw_result h hp hr f (.inl rfl) ?_
      simp only [aluw_eq, h3, bit30_f7 h2, opBw_eq, shamtw_eq, f.regW, ha, hb]; rfl
    all_goals exact hi (by flags [hop, h2, h3, n1, n2, n3, n4, n5, n6])
  by_cases h1 : (s.reg .ir).extractLsb' 25 7 = 1#7
  · rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
      simp only [h1, h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    case inl | inr.inr.inr.inr.inl | inr.inr.inr.inr.inr.inl | inr.inr.inr.inr.inr.inr.inl
        | inr.inr.inr.inr.inr.inr.inr =>
      have f : Flags s .mulDiv := by flags [hop, h1, h3, n1, n2, n3, n4, n5, n6]
      exact muldiv_result h hp hr f (w := true)
        ⟨f3_val.trans h3, by rw [show val s .op = _ from op_val.trans hop]; rfl⟩ (fun _ => by decide)
        (by rw [ha, hb]; rfl)
    all_goals exact hi (by flags [hop, h1, h3, n1, n2, n3, n4, n5, n6])
  · replace h1 := beq_eq_false_iff_ne.mpr h1; replace h0 := beq_eq_false_iff_ne.mpr h0
    replace h2 := beq_eq_false_iff_ne.mpr h2
    simp only [h1, h0, h2, Bool.false_eq_true, ↓reduceIte]
    exact hi (by flags [hop, h0, h1, h2, n1, n2, n3, n4, n5, n6])

end PhysProofSoC.Core64
