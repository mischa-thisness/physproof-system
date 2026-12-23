import PhysProofSoC.RtlIr

/-!
# Mutant 11 — Inject Data-Dependent `rs1 == 0` Early-Exit Into `ctMulCtrlModule` RTL IR (MUST FAIL LEAN KERNEL)

Adversarial hardware constant-time bug: mutates `ctMulCtrlModule.wires` directly so that
`early_exit_en = mul_busy & (rs1_val == 64'h0)` and `mul_done = (mul_busy & at_final_cycle) | early_exit_en`,
causing `pp_ct_mul_ctrl` to drop `mul_stall` and retire early whenever secret operand `rs1_val == 0`
while stalling on non-zero `rs1_val`.
The Lean 4 kernel MUST reject `mutant11_ct_mul_ctrl_operand_independent`!
-/

namespace PhysProofSoC.Mutants.Mutant11

open PhysProofSoC.RtlIr

def ctMulCtrlEarlyExitMutant : RtlModule :=
  { ctMulCtrlModule with
      wires :=
        [ { target := "op_ct_mul",      width := 1
          , rhs := .bitOr (.wire "op_is_mul") (.wire "op_is_mac61") }
        , { target := "mul_busy",       width := 1
          , rhs := .bitAnd (.bitAnd (.wire "rst_n") (.wire "op_valid")) (.wire "op_ct_mul") }
        , { target := "at_final_cycle", width := 1
          , rhs := .eq (.wire "cycle_cnt") (.const 2 3) }
        , { target := "early_exit_en",  width := 1
          , rhs := .bitAnd (.wire "mul_busy") (.eq (.wire "rs1_val") (.const 64 0)) } -- BUG: rs1 == 0 early-exit!
        , { target := "mul_done",       width := 1
          , rhs := .bitOr (.bitAnd (.wire "mul_busy") (.wire "at_final_cycle"))
                          (.wire "early_exit_en") } -- BUG: completes early on rs1 == 0!
        , { target := "mul_stall",      width := 1
          , rhs := .bitAnd (.wire "mul_busy") (.bitNot 1 (.wire "mul_done")) }
        , { target := "next_cycle_cnt", width := 2
          , rhs := .mux (.wire "mul_stall") (.add (.wire "cycle_cnt") (.const 2 1)) (.const 2 0) }
        ]
  }

/-- Two runs with equal public control inputs have equal timing outputs, whatever the operands. -/
abbrev Spec (m : RtlModule) : Prop :=
  ∀ env1 env2 : String → BitVec 128,
    env1 "rst_n" = env2 "rst_n" →
    env1 "op_valid" = env2 "op_valid" →
    env1 "op_is_mul" = env2 "op_is_mul" →
    env1 "op_is_mac61" = env2 "op_is_mac61" →
    env1 "cycle_cnt" = env2 "cycle_cnt" →
    let out1 := evalWires env1 m.wires
    let out2 := evalWires env2 m.wires
    out1 "mul_busy"       = out2 "mul_busy" ∧
    out1 "mul_stall"      = out2 "mul_stall" ∧
    out1 "mul_done"       = out2 "mul_done" ∧
    out1 "early_exit_en"  = 0#128 ∧
    out2 "early_exit_en"  = 0#128 ∧
    out1 "next_cycle_cnt" = out2 "next_cycle_cnt"

-- CONTROL: ctMulCtrlEarlyExitMutant => ctMulCtrlModule
/-- MUST FAIL: data-dependent `rs1_val == 0` early-exit breaks operand-independent timing wires. -/
theorem mutant11_ct_mul_ctrl_operand_independent : Spec ctMulCtrlEarlyExitMutant := by
  intro env1 env2 hRst hValid hMul hMac hCyc
  have hMask1 : widthMask 1 = 1#128 := by decide
  simp [ctMulCtrlEarlyExitMutant, evalWires, evalExpr, hMask1, hRst, hValid, hMul, hMac, hCyc]

/-- Counterexample: a valid multiply in its first cycle, with `rs1_val = 0` and `rs1_val = 1`. -/
theorem mutant11_counterexample : ¬ Spec ctMulCtrlEarlyExitMutant := by
  intro h
  let env (rs1 : BitVec 128) : String → BitVec 128 := fun k =>
    if k = "rst_n" ∨ k = "op_valid" ∨ k = "op_is_mul" then 1#128
    else if k = "rs1_val" then rs1 else 0#128
  have h1 := (h (env 0#128) (env 1#128) rfl rfl rfl rfl rfl).2.1
  revert h1
  decide

end PhysProofSoC.Mutants.Mutant11
