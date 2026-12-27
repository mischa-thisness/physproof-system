import PhysProofSoC.Core64Correct
import PhysProofISA.Stage3Interrupts

/-!
# PhysProofSoC.Core64Inside — no instruction begins inside another one

`core_step` says in which state the processor is when it has done one step of the model. `core_step_inside` adds what holds in the
cycles between: no instruction begins there, so the cycle that `core_step` names is the next one in which an instruction
begins, and in the phase `exec` the processor has the word that the model fetches. `PhysProofSoC.Core64Irq` looks for interrupts in
the first cycle of an instruction and needs this.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA PhysProofISA.Rv64 PhysProofISA.Stage3Isa

/-- A cycle inside the instruction that the model runs in `st`, but not its first one. -/
structure Inside (st : Stage3State) (s : State R M) : Prop where
  begins : val s .begins = 0#1
  phase  : s.reg .phase ≠ Phase.halted
  /-- The word in execution is the one at the program counter, and the mode is still the one of `st`. -/
  exec   : s.reg .phase = Phase.exec → Stage3Irq.fetchWord st = some (s.reg .ir) ∧ s.reg .priv = st.privMode

theorem Within.inside {s : State R M} {st : Stage3State} (h : Within st s) : Inside st s := by
  refine ⟨h.begins, h.phase, fun e => ?_⟩
  obtain ⟨⟨pa, h1, h2, h3⟩, h4⟩ := h.exec e
  refine ⟨?_, h4⟩
  unfold Stage3Irq.fetchWord
  rw [h1, h3]
  simp only [h2, ↓reduceIte]

/-- **One step of the model, with the cycles between.** -/
theorem core_step_inside {s : State R M} {st : Stage3State} (h : Sync s st) (hh : st.halted = false) :
    ∃ c, 1 ≤ c ∧ c ≤ 75 ∧ (∀ j, 0 < j → j < c → Inside st (core.run j s)) ∧
      Sync (core.run c s) (stepStage3 st) ∧ (stepStage3 st).uartTx = st.uartTx ++ sent c s := by
  obtain ⟨d1, d2⟩ := did_step h hh
  by_cases hm : ∃ i, instruction st = some i ∧ support i = .mulDiv
  · obtain ⟨i, i1, i2⟩ := hm
    have := transTime_le (counted st) st.pc .exec
    obtain ⟨d, _⟩ := d2 i i1 i2
    exact ⟨_, by omega, by omega, fun j j0 j1 => (d.within j j0 j1).inside, d.sync h, d.sent⟩
  · obtain ⟨c, c1, c2, d⟩ := d1 fun i i1 i2 => hm ⟨i, i1, i2⟩
    exact ⟨c, by omega, by omega, fun j j0 j1 => (d.within j j0 j1).inside, d.sync h, d.sent⟩

end PhysProofSoC.Core64
