import PhysProofSoC.Q411MacTile

/-!
# Mutant 12 — Truncate `Q4.11` MAC Accumulator to Wrapping `Int16` (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: replaces widened `Int64` accumulation with 16-bit wrapping
addition (`wrapI16`), causing `+16.5` (`33792`) to wrap around to `-15.5` (`-31744`)
instead of saturating to `+15.9995` (`32767`).
The Lean 4 kernel MUST reject `mutant12_i16_wrap_matches_sat`!
-/

namespace PhysProofSoC.Mutants.Mutant12

open PhysProofSoC.Q411MacTile

/-- Saturated Q4.11 output matches `satQ411` at overflow input `33792`. -/
abbrev Spec (clamp : Int → Int) : Prop :=
  clamp 33792 = satQ411 33792

-- CONTROL: wrapI16 => satQ411
/-- MUST FAIL: wrapping 16-bit truncation yields `-31744` instead of saturating to `32767`. -/
theorem mutant12_i16_wrap_matches_sat : Spec wrapI16 := by
  decide

/-- Counterexample: `wrapI16 33792 ≠ satQ411 33792`. -/
theorem mutant12_counterexample : ¬ Spec wrapI16 := by
  decide

end PhysProofSoC.Mutants.Mutant12
