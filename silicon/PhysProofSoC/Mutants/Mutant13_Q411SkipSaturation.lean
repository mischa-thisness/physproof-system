import PhysProofSoC.Q411MacTile

/-!
# Mutant 13 — Drop Output Saturation Clamp on `Q4.11` MAC Tile (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: drops `satQ411` clamp on the finalized `Q4.11` output
(`edivFloor2048`), allowing overflowed outputs outside `[-32768, 32767]`.
The Lean 4 kernel MUST reject `mutant13_unsat_stays_in_q411_range`!
-/

namespace PhysProofSoC.Mutants.Mutant13

open PhysProofSoC.Q411MacTile

/-- Finalized Q4.11 output stays in `[-32768, 32767]` on the unclipped overflow witness. -/
abbrev Spec (fin : Int → Int) : Prop :=
  isQ411 (fin mutant13_unclipped_acc) = true

-- CONTROL: edivFloor2048 => finalizeQ411
/-- MUST FAIL: omitting `satQ411` produces an out-of-range Q4.11 output. -/
theorem mutant13_unsat_stays_in_q411_range : Spec edivFloor2048 := by
  decide

/-- Counterexample: `isQ411 (edivFloor2048 mutant13_unclipped_acc) ≠ true`. -/
theorem mutant13_counterexample : ¬ Spec edivFloor2048 := by
  decide

end PhysProofSoC.Mutants.Mutant13
