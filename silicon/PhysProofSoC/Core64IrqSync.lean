import PhysProofSoC.Core64Irq
import PhysProofSoC.Core64Correct

/-!
# PhysProofSoC.Core64IrqSync — `core` inside the processor with interrupts

What it means that `coreIrq` and the model `PhysProofISA.Stage3Irq` are at the same point (`SyncIrq`), and one cycle of
`coreIrq` in terms of one cycle of `core`: they differ only if the processor takes an interrupt, wakes up, or has an access to
`mie` or `mip` in the phase `exec` (`inner_step`).
-/

namespace PhysProofSoC.Core64Irq

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M Csr Sync ramByte)
open PhysProofISA.Rv64 PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq

variable {s : State RI M} {m : IrqState}

/-- The bytes sent in the first `n` cycles. -/
def sent : Nat → (Nat → BitVec 3) → State RI M → List (BitVec 8)
  | 0,     _,     _ => []
  | n + 1, lines, s => Core64.tx (inner s) ++ sent n (fun i => lines (i + 1)) (coreIrq.step (drive (lines 0) s))

/-- The processor and the model are at the same point. -/
structure SyncIrq (s : State RI M) (m : IrqState) : Prop where
  core : Sync (inner s) m.base
  mie  : s.reg .mie = m.mie
  soft : s.reg .soft = m.soft

/-! ### The expressions of `core` -/

theorem eval_lift (s : State RI M) (ws : Wires WI) {w : Nat} (e : Core64.E w) :
    (lift e).eval s ws = e.eval (inner s) (fun x => ws (.core x)) := by
  have hr {w : Nat} (x : Ref R W w) : (x.map (fun r => (.core r : RI _)) (fun x => (.core x : WI _))).val s ws =
      x.val (inner s) (fun x => ws (.core x)) := by cases x <;> rfl
  induction e <;> simp_all only [Expr.map, Expr.eval] <;> rfl

/-- The value of a wire of `coreIrq`. -/
abbrev val (s : State RI M) {w : Nat} (x : WI w) : BitVec w := coreIrq.settle s x

theorem val_eq (s : State RI M) {w : Nat} (x : WI w) : val s x = (wire x).eval s (coreIrq.settle s) :=
  coreIrq.settle_eq coreIrq_acyclic s x

/-- The wires of `core` have the values that they have in `core`. -/
theorem settle_core (s : State RI M) {w : Nat} (x : W w) : coreIrq.settle s (.core x) = Core64.val (inner s) x :=
  Core64.core.settle_unique Core64.core_acyclic (inner s) (fun x => coreIrq.settle s (.core x))
    (fun x => (coreIrq.settle_eq coreIrq_acyclic s (.core x)).trans (eval_lift s _ _)) x

theorem eval_core (s : State RI M) {w : Nat} (e : Core64.E w) :
    (lift e).eval s (coreIrq.settle s) = e.eval (inner s) (Core64.core.settle (inner s)) := by
  rw [eval_lift]
  exact Expr.eval_congr (depth := fun _ => 0) (k := 1) (fun x _ => settle_core s x) e (by
    have hr {w : Nat} (x : Ref R W w) : x.belowDepth (fun _ => 0) 1 = true := by cases x <;> rfl
    induction e <;> simp_all [Expr.belowDepth])

/-! ### One cycle -/

theorem step_reg (h1 : val s .take = 0#1) (h2 : val s .wake = 0#1) {w : Nat} (r : R w) :
    (coreIrq.step s).reg (.core r) = (Core64.core.step (inner s)).reg r := by
  have ho : ¬ (val s .take ||| val s .wake = 1#1) := by rw [h1, h2]; decide
  have ht : ¬ (val s .take = 1#1) := by rw [h1]; decide
  cases r
  case phase => exact (ite_eq_right ho).trans (eval_core s _)
  case physical => exact (ite_eq_right ho).trans (eval_core s _)
  case pc => exact (ite_eq_right ht).trans (eval_core s _)
  case priv => exact (ite_eq_right ht).trans (eval_core s _)
  case csr c => exact (ite_eq_right ht).trans (eval_core s _)
  all_goals exact eval_core s _

theorem step_bank (i : Fin 8) (a : BitVec 13) :
    (coreIrq.step s).mem (.bank i) a = (Core64.core.step (inner s)).mem (.bank i) a := by
  change (if (lift (Core64.write (.bank i)).en).eval s (coreIrq.settle s) = 1#1 ∧
    a = (lift (Core64.write (.bank i)).addr).eval s (coreIrq.settle s) then
      (lift (Core64.write (.bank i)).data).eval s (coreIrq.settle s) else _) = _
  rw [eval_core, eval_core, eval_core]; rfl

theorem step_regfile (r : BitVec 5) : (coreIrq.step s).mem .regs r =
    if Core64.val (inner s) .writeRd = 1#1 ∧ r = Core64.val (inner s) .rd then
      (if val s .access = 1#1 then val s .old else Core64.val (inner s) .result) else s.mem .regs r := by
  change (if (lift (Core64.write .regs).en).eval s (coreIrq.settle s) = 1#1 ∧
    r = (lift (Core64.write .regs).addr).eval s (coreIrq.settle s) then
      (if val s .access = 1#1 then val s .old else (lift (Core64.write .regs).data).eval s (coreIrq.settle s)) else _) = _
  rw [eval_core, eval_core, eval_core]; rfl

/-- The cycle is one of `core` if nothing about interrupts happens in it. -/
theorem inner_step (h1 : coreIrq.settle s .take = 0#1) (h2 : coreIrq.settle s .wake = 0#1)
    (h3 : coreIrq.settle s .access = 0#1) : inner (coreIrq.step s) = Core64.core.step (inner s) := by
  have e1 : @State.reg R M (inner (coreIrq.step s)) = @State.reg R M (Core64.core.step (inner s)) := by
    funext w r; exact step_reg h1 h2 r
  have e2 : @State.mem R M (inner (coreIrq.step s)) = @State.mem R M (Core64.core.step (inner s)) := by
    funext a d k
    cases k with
    | regs => funext r; refine (step_regfile r).trans ?_; rw [show val s .access = 0#1 from h3]; rfl
    | bank i => funext r; exact step_bank i r
  revert e1 e2
  generalize inner (coreIrq.step s) = x; generalize Core64.core.step (inner s) = y
  intro e1 e2
  cases x; cases y; cases e1; cases e2; rfl

@[simp] theorem inner_drive (l : BitVec 3) (s : State RI M) : inner (drive l s) = inner s := rfl

/-! ### The wires for interrupts -/

theorem mip_val : val s .mip = s.reg .soft ||| lineBits (s.reg .lines) := val_eq s _
theorem mipHeld_val : val s .mipHeld = s.reg .soft ||| lineBits (s.reg .held) := val_eq s _

theorem pend_val : val s .pend = (s.reg .soft ||| lineBits (s.reg .lines)) &&& s.reg .mie := by
  rw [val_eq, ← mip_val]; rfl

theorem somePend_val : val s .somePend = BitVec.ofBool (val s .pend != 0#64) := by
  rw [val_eq]; change ~~~BitVec.ofBool (val s .pend == 0#64) = _; rw [Core64.not_bool]; rfl

theorem take_val : val s .take = Core64.val (inner s) .begins &&&
    BitVec.ofBool ((s.reg (.core .priv) != PRIV_M || (s.reg (.core (.csr .mstatus))).getLsbD 3) && val s .pend != 0#64) := by
  rw [val_eq]
  change val s (.core .begins) &&& (val s .irqOn &&& val s .somePend) = _
  rw [somePend_val, val_eq s .irqOn, show val s (.core .begins) = _ from settle_core s _]
  change _ &&& ((~~~BitVec.ofBool (s.reg (.core .priv) == PRIV_M) ||| (s.reg (.core (.csr .mstatus))).extractLsb' 3 1) &&& _) = _
  rw [Core64.not_bool, Core64.bit_eq, BitVec.ofBool_or_ofBool, BitVec.ofBool_and_ofBool]; rfl

theorem wake_zero (h : s.reg (.core .phase) ≠ Core64.Phase.halted) : val s .wake = 0#1 := by
  rw [val_eq]
  change BitVec.ofBool (s.reg (.core .phase) == Core64.Phase.halted) &&& _ = _
  rw [beq_eq_false_iff_ne.mpr h]; exact BitVec.zero_and

theorem take_zero (h : Core64.val (inner s) .begins = 0#1) : val s .take = 0#1 := by
  rw [take_val, h, BitVec.zero_and]

/-- In the first cycle of an instruction the processor takes an interrupt if the model does. -/
theorem take_none {l : BitVec 3} (h : SyncIrq s m) (ht : m.taken l = none) : val (drive l s) .take = 0#1 := by
  have hp : val (drive l s) .pend = m.pending l := by
    rw [pend_val]; change (s.reg .soft ||| lineBits l) &&& s.reg .mie = _; rw [h.soft, h.mie]; rfl
  rw [take_val, hp]
  change _ &&& BitVec.ofBool (((inner s).reg .priv != PRIV_M || ((inner s).reg (.csr .mstatus)).getLsbD 3) && _) = _
  rw [h.core.rel.priv, h.core.rel.csr]
  unfold IrqState.taken at ht
  split at ht
  · cases ht
  · next hn =>
    rw [show ((m.base.privMode != PRIV_M || (Core64.csrOf m.base .mstatus).getLsbD 3) && m.pending l != 0#64) = false from
      Bool.eq_false_iff.mpr hn]
    exact BitVec.and_zero

theorem access_val : val s .access = Core64.val (inner s) .inExec &&& Core64.val (inner s) .isCsr &&&
    BitVec.ofBool (Core64.val (inner s) .csrNo == CSR_MIE || Core64.val (inner s) .csrNo == CSR_MIP) := by
  rw [val_eq]
  change val s (.core .inExec) &&& val s (.core .isCsr) &&& (BitVec.ofBool (val s (.core .csrNo) == CSR_MIE) |||
    BitVec.ofBool (val s (.core .csrNo) == CSR_MIP)) = _
  rw [BitVec.ofBool_or_ofBool, show val s (.core .inExec) = _ from settle_core s _,
    show val s (.core .isCsr) = _ from settle_core s _, show val s (.core .csrNo) = _ from settle_core s _]

theorem access_zero (h : Core64.val (inner s) .inExec = 0#1) : val s .access = 0#1 := by
  rw [access_val, h, BitVec.zero_and, BitVec.zero_and]

theorem we_val : val s .we = val s .access &&& Core64.val (inner s) .csrWrites := by
  rw [val_eq, ← settle_core]; rfl

theorem old_val : val s .old = if Core64.val (inner s) .csrNo == CSR_MIE then s.reg .mie else
    s.reg .soft ||| lineBits (s.reg .held) := by
  rw [val_eq, ← mipHeld_val, ← settle_core]
  change (if BitVec.ofBool (val s (.core .csrNo) == CSR_MIE) = 1#1 then _ else _) = _
  rw [Core64.ofBool_ite]; rfl

theorem new_val : val s .new = if (Core64.val (inner s) .f3).extractLsb' 1 1 = 1#1 then
      (if (Core64.val (inner s) .f3).extractLsb' 0 1 = 1#1 then val s .old &&& ~~~Core64.val (inner s) .csrSrc
        else val s .old ||| Core64.val (inner s) .csrSrc)
    else Core64.val (inner s) .csrSrc := by
  rw [val_eq, ← settle_core, ← settle_core]; rfl

theorem step_mie : (coreIrq.step s).reg .mie = if val s .we &&& BitVec.ofBool (Core64.val (inner s) .csrNo == CSR_MIE) = 1#1 then
    val s .new &&& MIE_FIELDS else s.reg .mie := by rw [← settle_core]; rfl

theorem step_soft : (coreIrq.step s).reg .soft = if val s .we &&& BitVec.ofBool (Core64.val (inner s) .csrNo == CSR_MIP) = 1#1 then
    val s .new &&& MIP_FIELDS else s.reg .soft := by rw [← settle_core]; rfl

theorem step_held : (coreIrq.step s).reg .held =
    if Core64.val (inner s) .begins = 1#1 then s.reg .lines else s.reg .held := by rw [← settle_core]; rfl

/-- Without an access to them, `mie` and the bits of `mip` stay. -/
theorem step_kept (h : val s .access = 0#1) : (coreIrq.step s).reg .mie = s.reg .mie ∧ (coreIrq.step s).reg .soft = s.reg .soft := by
  have hw : val s .we = 0#1 := by rw [we_val, h, BitVec.zero_and]
  rw [step_mie, step_soft, hw, BitVec.zero_and, BitVec.zero_and]; exact ⟨rfl, rfl⟩

end PhysProofSoC.Core64Irq
