import PhysProofSoC.RtlConstTime

/-!
# Mutant 10 — Data-Dependent Early-Exit RV64M Multiplier (MUST FAIL LEAN KERNEL)

Adversarial hardware constant-time bug: `rtlStepEarlyExitMul` retires `mul rd, rs1, rs2` in
3 cycles (bypassing `.wb` straight back to `.fetch`) whenever `rs1 == 0`, leaking whether a
secret key or plaintext limb is zero via cycle-accurate timing/phase/PC side channels!
The Lean 4 kernel MUST reject `mutant10_rtl_early_exit_mul_ct`!
-/

namespace PhysProofSoC.Mutants.Mutant10

open PhysProofSoC.SocCore
open PhysProofSoC.RtlConstTime

/-- Two runs that differ only in a secret multiplier operand give the same 4-cycle trace. -/
abbrev Spec (trace : Nat → SocState → List RtlCtObs) : Prop :=
  trace 4 earlyExitMulStateZero = trace 4 earlyExitMulStateOne

-- CONTROL: collectRtlCtTraceEarlyExit => collectRtlCtTrace
/-- MUST FAIL: data-dependent 3-cycle early-exit on `a0 == 0` breaks cycle-accurate RTL CT! -/
theorem mutant10_rtl_early_exit_mul_ct : Spec collectRtlCtTraceEarlyExit := by
  decide

/-- Counterexample: the two traces differ. -/
theorem mutant10_counterexample : ¬ Spec collectRtlCtTraceEarlyExit := by
  decide

end PhysProofSoC.Mutants.Mutant10
