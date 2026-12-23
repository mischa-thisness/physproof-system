import PhysProofSoC.RtlIr

/-!
# Mutant 14 — Inject Zero-Weight Early-Exit Into `q411MacTileModule` RTL IR (MUST FAIL LEAN KERNEL)

Adversarial constant-time bug (`SOC-012`/`SOC-015`): mutates `pp_q411_mac_tile` so that
`early_exit_en = mac_busy & (w_q411 == 16'h0)` and `mac_done = (mac_busy & at_final) | early_exit_en`,
leaking weight sparsity via variable completion cycles.
The Lean 4 kernel MUST reject `mutant14_q411_tile_ct_operand_independent`!
-/

namespace PhysProofSoC.Mutants.Mutant14

open PhysProofSoC.RtlIr

def q411MacTileEarlyExitMutant : RtlModule :=
  { q411MacTileModule with
      wires :=
        [ { target := "mac_busy",       width := 1
          , rhs := .bitAnd (.wire "rst_n") (.wire "op_valid") }
        , { target := "at_final_cycle", width := 1
          , rhs := .eq (.wire "cycle_cnt") (.const 2 3) }
        , { target := "early_exit_en",  width := 1
          , rhs := .bitAnd (.wire "mac_busy") (.eq (.wire "w_q411") (.const 16 0)) } -- BUG: w==0 early exit!
        , { target := "mac_done",       width := 1
          , rhs := .bitOr (.bitAnd (.wire "mac_busy") (.wire "at_final_cycle"))
                          (.wire "early_exit_en") } -- BUG: finishes early on zero weight!
        , { target := "mac_stall",      width := 1
          , rhs := .bitAnd (.wire "mac_busy") (.bitNot 1 (.wire "mac_done")) }
        , { target := "next_cycle_cnt", width := 2
          , rhs := .mux (.wire "mac_stall") (.add (.wire "cycle_cnt") (.const 2 1)) (.const 2 0) }
        , { target := "prod_w",         width := 64
          , rhs := .mul (.zext 48 (.wire "w_q411")) (.zext 48 (.wire "x_q411")) }
        , { target := "acc_next",       width := 64
          , rhs := .add (.wire "acc_in") (.wire "prod_w") }
        ]
  }

/-- Two runs with equal public control inputs have equal timing outputs, regardless of `w_q411`. -/
abbrev Spec (m : RtlModule) : Prop :=
  ∀ env1 env2 : String → BitVec 128,
    env1 "rst_n" = env2 "rst_n" →
    env1 "op_valid" = env2 "op_valid" →
    env1 "cycle_cnt" = env2 "cycle_cnt" →
    let out1 := evalWires env1 m.wires
    let out2 := evalWires env2 m.wires
    out1 "mac_busy"       = out2 "mac_busy" ∧
    out1 "mac_stall"      = out2 "mac_stall" ∧
    out1 "mac_done"       = out2 "mac_done" ∧
    out1 "early_exit_en"  = 0#128 ∧
    out2 "early_exit_en"  = 0#128 ∧
    out1 "next_cycle_cnt" = out2 "next_cycle_cnt"

-- CONTROL: q411MacTileEarlyExitMutant => q411MacTileModule
/-- MUST FAIL: data-dependent `w_q411 == 0` early-exit breaks operand-independent timing wires. -/
theorem mutant14_q411_tile_ct_operand_independent : Spec q411MacTileEarlyExitMutant := by
  intro env1 env2 hRst hValid hCyc
  have hMask1 : widthMask 1 = 1#128 := by decide
  simp [q411MacTileEarlyExitMutant, evalWires, evalExpr, hMask1, hRst, hValid, hCyc]

/-- Counterexample: a valid MAC in its first cycle, with `w_q411 = 0` vs `w_q411 = 1`. -/
theorem mutant14_counterexample : ¬ Spec q411MacTileEarlyExitMutant := by
  intro h
  let env (w : BitVec 128) : String → BitVec 128 := fun k =>
    if k = "rst_n" ∨ k = "op_valid" then 1#128
    else if k = "w_q411" then w else 0#128
  have h1 := (h (env 0#128) (env 1#128) rfl rfl rfl).2.1
  revert h1
  decide

end PhysProofSoC.Mutants.Mutant14
