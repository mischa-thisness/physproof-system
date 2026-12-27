import PhysProofSoC.Core64Irq
import PhysProofSoC.Core64Correct

/-! # PhysProofSoC.Core64IrqCorrect — the processor with interrupts runs programs as the model does -/

namespace PhysProofSoC.Core64Irq

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M Csr Sync ramByte)
open PhysProofISA.Rv64 PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq

variable {s : State RI M} {m : IrqState}

/-- INTERFACE (from Core64Correct, to be proved there): a cycle inside an instruction of the model state `st`. -/
structure Inside (st : Stage3State) (s : State R M) : Prop where
  begins : Core64.val s .begins = 0#1
  phase  : s.reg .phase ≠ Core64.Phase.halted
  exec   : s.reg .phase = Core64.Phase.exec → fetchWord st = some (s.reg .ir) ∧ s.reg .priv = st.privMode

theorem core_step_inside {s : State R M} {st : Stage3State} (h : Sync s st) (hh : st.halted = false) :
    ∃ c, 1 ≤ c ∧ c ≤ 75 ∧ (∀ j, 0 < j → j < c → Inside st (Core64.core.run j s)) ∧
      Sync (Core64.core.run c s) (stepStage3 st) ∧ (stepStage3 st).uartTx = st.uartTx ++ Core64.sent c s := sorry

/-- The bytes sent in the first `n` cycles. -/
def sent : Nat → (Nat → BitVec 3) → State RI M → List (BitVec 8)
  | 0,     _,     _ => []
  | n + 1, lines, s => Core64.tx (inner s) ++ sent n (fun i => lines (i + 1)) (coreIrq.step (drive (lines 0) s))

structure SyncIrq (s : State RI M) (m : IrqState) : Prop where
  core : Sync (inner s) m.base
  mie  : s.reg .mie = m.mie
  soft : s.reg .soft = m.soft

/-- The cycle projects to a cycle of `core` if nothing about interrupts happens in it. -/
theorem inner_step (h1 : coreIrq.settle s .take = 0#1) (h2 : coreIrq.settle s .wake = 0#1)
    (h3 : coreIrq.settle s .access = 0#1) : inner (coreIrq.step s) = Core64.core.step (inner s) := sorry

theorem irq_step (h : SyncIrq s m) (lines : Nat → BitVec 3) : ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
    SyncIrq (run c lines s) (stepIrq (lines 0) m) ∧
    (stepIrq (lines 0) m).base.uartTx = m.base.uartTx ++ sent c lines s := sorry

/-- The case of an instruction that accesses `mie` or `mip`: fetch, decode and `exec`, three cycles. -/
theorem irq_access_step (h : SyncIrq s m) (lines : Nat → BitVec 3) (hh : m.base.halted = false)
    (ht : m.taken (lines 0) = none) {a : CsrAccess} (ha : irqAccess m.base = some a) :
    SyncIrq (run 3 lines s) (m.access (lines 0) a) ∧ sent 3 lines s = [] := sorry

/-- The state of the model for the contents of the memories. -/
def modelOf (s : State RI M) : IrqState := { base := Core64.modelOf (inner s) }

/-- **Main theorem.** `t i` is the cycle in which step `i` of the model begins; the model sees the lines of that cycle. -/
theorem core64_irq_correct (h : ∀ {w} (r : RI w), s.reg r = coreIrq.init r) (lines : Nat → BitVec 3) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) ∧ ∀ n,
      SyncIrq (run (t n) lines s) (runIrq n (fun i => lines (t i)) (modelOf s)) ∧
      (runIrq n (fun i => lines (t i)) (modelOf s)).base.uartTx = sent (t n) lines s := sorry

end PhysProofSoC.Core64Irq
