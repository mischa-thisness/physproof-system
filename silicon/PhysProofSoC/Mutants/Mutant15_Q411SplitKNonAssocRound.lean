import PhysProofSoC.Q411MacTile

/-!
# Mutant 15 — Intermediate Rounding Inside Split-K Branches (MUST FAIL LEAN KERNEL)

Adversarial numerical determinism bug: rounds/truncates partial sums inside each split-K
branch (`mutant15_splitK2_earlyRound`) before merging — mirroring IEEE-754 FP32/BF16 non-associativity
so `splitK2Rounded ≠ finalizeQ411 (macSplitK1)`.
The Lean 4 kernel MUST reject `mutant15_rounded_splitK_matches_exact`!
-/

namespace PhysProofSoC.Mutants.Mutant15

open PhysProofSoC.Q411MacTile

def macSplitK2Exact (xs : List (Int × Int)) : Int :=
  finalizeQ411 (macSplitK2 xs)

/-- Split-K=2 reduction matches exact `finalizeQ411 (macSplitK1)` on the drift witness. -/
abbrev Spec (red : List (Int × Int) → Int) : Prop :=
  red mutant15_splitK_drift_witness =
    finalizeQ411 (macSplitK1 mutant15_splitK_drift_witness)

-- CONTROL: mutant15_splitK2_earlyRound => macSplitK2Exact
/-- MUST FAIL: rounding partial sums inside split-K branches causes non-associative drift. -/
theorem mutant15_rounded_splitK_matches_exact : Spec mutant15_splitK2_earlyRound := by
  decide

/-- Counterexample: `mutant15_splitK2_earlyRound` diverges from `finalizeQ411 (macSplitK1)`. -/
theorem mutant15_counterexample : ¬ Spec mutant15_splitK2_earlyRound := by
  decide

end PhysProofSoC.Mutants.Mutant15
