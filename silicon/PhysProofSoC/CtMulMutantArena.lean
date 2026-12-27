import PhysProofSoC.RtlIr
import PhysProofSoC.Mac61Tile

/-!
# PhysProofSoC.CtMulMutantArena — Isolated `pp_ct_mul_ctrl` RTL Timing-Leakage Mutant Arena

Self-contained zero-Mathlib Lean 4 (`v4.37.0`) kernel bundle isolating the constant-time
`Zkt` RV64M / `pp.mac61` multiply controller (`pp_ct_mul_ctrl`), its bit-exact hardware
Mersenne-61 MAC refinement (`hwMac61_eq_wcMac61`), and **three distinct constructive RTL
timing-leakage mutant refutations**. `M1` to `M3` are the names of this file: `Mutant12` and `Mutant13` in
`PhysProofSoC/Mutants` are other mutants (of the Q4.11 tile), only `M1` is the same fault as `Mutant11` there.

1. **`ctMulMutant_rs1ZeroEarlyExit` (`M1`):** secret `rs1_val == 0` triggers
   `early_exit_en = 1`, retiring on `cycle_cnt = 0` instead of stalling through 4 cycles.
2. **`ctMulMutant_rs2ZeroSkipStall` (`M2`):** secret `rs2_val == 0` suppresses
   `mul_stall` and zeroes `next_cycle_cnt`, leaking zero-operand multipliers on cycle 0.
3. **`ctMulMutant_msbBranchLatency` (`M3`):** secret `rs1_val[63] == 0` forces a
   2-cycle early retirement (`cycle_cnt = 1`), leaking operand sign/MSB timing.

Isolated strictly inside `PhysProofSoC` (`silicon/` -> `isa/` only, zero `os/` dependency)
so its `nanoda_lib 0.4.33` Wasm closure remains `< 5 MiB` raw (`+0 B` on
`leanos_superopt_poly1305`).

Strict kernel bar: **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, **0 custom axioms**
(`⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace PhysProofSoC.CtMulMutantArena

open PhysProofISA.ItsCrypto
open PhysProofSoC.RtlIr
open PhysProofSoC.Mac61Tile

/-! ### Three Adversarial `pp_ct_mul_ctrl` Timing-Leakage RTL Mutants -/

/-- Mutant M1 (`Mutant11`): data-dependent `rs1_val == 0` early-exit bypass wired into `pp_ct_mul_ctrl`. -/
def ctMulMutant_rs1ZeroEarlyExit : RtlModule :=
  { ctMulCtrlModule with
      wires :=
        [ { target := "op_ct_mul",      width := 1
          , rhs := .bitOr (.wire "op_is_mul") (.wire "op_is_mac61") }
        , { target := "mul_busy",       width := 1
          , rhs := .bitAnd (.bitAnd (.wire "rst_n") (.wire "op_valid")) (.wire "op_ct_mul") }
        , { target := "at_final_cycle", width := 1
          , rhs := .eq (.wire "cycle_cnt") (.const 2 3) }
        , { target := "early_exit_en",  width := 1
          , rhs := .bitAnd (.wire "mul_busy") (.eq (.wire "rs1_val") (.const 64 0)) }
        , { target := "mul_done",       width := 1
          , rhs := .bitOr (.bitAnd (.wire "mul_busy") (.wire "at_final_cycle"))
                          (.wire "early_exit_en") }
        , { target := "mul_stall",      width := 1
          , rhs := .bitAnd (.wire "mul_busy") (.bitNot 1 (.wire "mul_done")) }
        , { target := "next_cycle_cnt", width := 2
          , rhs := .mux (.wire "mul_stall") (.add (.wire "cycle_cnt") (.const 2 1)) (.const 2 0) }
        ]
  }

/-- Mutant M2: secret `rs2_val == 0` suppresses `mul_stall` and skips counter increment. -/
def ctMulMutant_rs2ZeroSkipStall : RtlModule :=
  { ctMulCtrlModule with
      wires :=
        [ { target := "op_ct_mul",      width := 1
          , rhs := .bitOr (.wire "op_is_mul") (.wire "op_is_mac61") }
        , { target := "mul_busy",       width := 1
          , rhs := .bitAnd (.bitAnd (.wire "rst_n") (.wire "op_valid")) (.wire "op_ct_mul") }
        , { target := "at_final_cycle", width := 1
          , rhs := .eq (.wire "cycle_cnt") (.const 2 3) }
        , { target := "early_exit_en",  width := 1
          , rhs := .const 1 0 }
        , { target := "mul_done",       width := 1
          , rhs := .bitAnd (.wire "mul_busy") (.wire "at_final_cycle") }
        , { target := "rs2_nonzero",    width := 1
          , rhs := .neq (.wire "rs2_val") (.const 64 0) }
        , { target := "mul_stall",      width := 1
          , rhs := .bitAnd (.bitAnd (.wire "mul_busy") (.bitNot 1 (.wire "mul_done")))
                           (.wire "rs2_nonzero") }
        , { target := "next_cycle_cnt", width := 2
          , rhs := .mux (.wire "mul_stall") (.add (.wire "cycle_cnt") (.const 2 1)) (.const 2 0) }
        ]
  }

/-- Mutant M3: secret `rs1_val[63] == 0` forces 2-cycle early retirement at `cycle_cnt = 1`. -/
def ctMulMutant_msbBranchLatency : RtlModule :=
  { ctMulCtrlModule with
      wires :=
        [ { target := "op_ct_mul",      width := 1
          , rhs := .bitOr (.wire "op_is_mul") (.wire "op_is_mac61") }
        , { target := "mul_busy",       width := 1
          , rhs := .bitAnd (.bitAnd (.wire "rst_n") (.wire "op_valid")) (.wire "op_ct_mul") }
        , { target := "rs1_msb",        width := 1
          , rhs := .slice (.wire "rs1_val") 63 63 }
        , { target := "short_retire",   width := 1
          , rhs := .bitAnd (.eq (.wire "cycle_cnt") (.const 2 1)) (.bitNot 1 (.wire "rs1_msb")) }
        , { target := "at_final_cycle", width := 1
          , rhs := .bitOr (.eq (.wire "cycle_cnt") (.const 2 3)) (.wire "short_retire") }
        , { target := "early_exit_en",  width := 1
          , rhs := .const 1 0 }
        , { target := "mul_done",       width := 1
          , rhs := .bitAnd (.wire "mul_busy") (.wire "at_final_cycle") }
        , { target := "mul_stall",      width := 1
          , rhs := .bitAnd (.wire "mul_busy") (.bitNot 1 (.wire "mul_done")) }
        , { target := "next_cycle_cnt", width := 2
          , rhs := .mux (.wire "mul_stall") (.add (.wire "cycle_cnt") (.const 2 1)) (.const 2 0) }
        ]
  }

/-! ### Constructive Secret-Differing Witness Environments -/

/-- Canonical active `pp.mac61` control environment parameterized by `(cycleCnt, rs1, rs2)`. -/
def mkActiveMac61Env (cycleCnt rs1 rs2 : BitVec 128) : String → BitVec 128 :=
  fun k =>
    if k == "rst_n" then 1#128
    else if k == "op_valid" then 1#128
    else if k == "op_is_mul" then 0#128
    else if k == "op_is_mac61" then 1#128
    else if k == "cycle_cnt" then cycleCnt
    else if k == "rs1_val" then rs1
    else if k == "rs2_val" then rs2
    else 0#128

/-- **Mutant M1 Refutation (`mutant1_rs1_zero_leaks_timing`)**:
    Under identical public control inputs (`cycle_cnt = 0`, `pp.mac61` active), secret `rs1 = 0`
    vs `rs1 = 1` causes `ctMulMutant_rs1ZeroEarlyExit` to leak via `early_exit_en`, `mul_done`,
    `mul_stall`, and `next_cycle_cnt`. -/
theorem mutant1_rs1_zero_leaks_timing :
    let e0 := mkActiveMac61Env 0#128 0#128 7#128
    let e1 := mkActiveMac61Env 0#128 1#128 7#128
    let o0 := evalWires e0 ctMulMutant_rs1ZeroEarlyExit.wires
    let o1 := evalWires e1 ctMulMutant_rs1ZeroEarlyExit.wires
    e0 "rst_n" = e1 "rst_n" ∧
    e0 "op_valid" = e1 "op_valid" ∧
    e0 "op_is_mul" = e1 "op_is_mul" ∧
    e0 "op_is_mac61" = e1 "op_is_mac61" ∧
    e0 "cycle_cnt" = e1 "cycle_cnt" ∧
    o0 "early_exit_en" = 1#128 ∧
    o1 "early_exit_en" = 0#128 ∧
    o0 "mul_done" ≠ o1 "mul_done" ∧
    o0 "mul_stall" ≠ o1 "mul_stall" ∧
    o0 "next_cycle_cnt" ≠ o1 "next_cycle_cnt" := by
  decide

/-- **Mutant M2 Refutation (`mutant2_rs2_zero_leaks_timing`)**:
    Under identical public control inputs (`cycle_cnt = 0`, `pp.mac61` active), secret `rs2 = 0`
    vs `rs2 = 1` causes `ctMulMutant_rs2ZeroSkipStall` to drop `mul_stall` and freeze
    `next_cycle_cnt = 0` instead of advancing to `1`. -/
theorem mutant2_rs2_zero_leaks_timing :
    let e0 := mkActiveMac61Env 0#128 7#128 0#128
    let e1 := mkActiveMac61Env 0#128 7#128 1#128
    let o0 := evalWires e0 ctMulMutant_rs2ZeroSkipStall.wires
    let o1 := evalWires e1 ctMulMutant_rs2ZeroSkipStall.wires
    e0 "rst_n" = e1 "rst_n" ∧
    e0 "op_valid" = e1 "op_valid" ∧
    e0 "op_is_mul" = e1 "op_is_mul" ∧
    e0 "op_is_mac61" = e1 "op_is_mac61" ∧
    e0 "cycle_cnt" = e1 "cycle_cnt" ∧
    o0 "mul_stall" = 0#128 ∧
    o1 "mul_stall" = 1#128 ∧
    o0 "mul_stall" ≠ o1 "mul_stall" ∧
    o0 "next_cycle_cnt" ≠ o1 "next_cycle_cnt" := by
  decide

/-- **Mutant M3 Refutation (`mutant3_msb_branch_leaks_timing`)**:
    Under identical public control inputs (`cycle_cnt = 1`, `pp.mac61` active), secret `rs1 = 0`
    (MSB=0) vs `rs1 = 0x8000_0000_0000_0000` (MSB=1) causes `ctMulMutant_msbBranchLatency` to
    retire 2 cycles early on MSB=0 (`mul_done = 1`, `next_cycle_cnt = 0`) vs stalling on MSB=1
    (`mul_done = 0`, `next_cycle_cnt = 2`). -/
theorem mutant3_msb_branch_leaks_timing :
    let e0 := mkActiveMac61Env 1#128 0#128 7#128
    let e1 := mkActiveMac61Env 1#128 0x8000000000000000#128 7#128
    let o0 := evalWires e0 ctMulMutant_msbBranchLatency.wires
    let o1 := evalWires e1 ctMulMutant_msbBranchLatency.wires
    e0 "rst_n" = e1 "rst_n" ∧
    e0 "op_valid" = e1 "op_valid" ∧
    e0 "op_is_mul" = e1 "op_is_mul" ∧
    e0 "op_is_mac61" = e1 "op_is_mac61" ∧
    e0 "cycle_cnt" = e1 "cycle_cnt" ∧
    o0 "mul_done" = 1#128 ∧
    o1 "mul_done" = 0#128 ∧
    o0 "mul_done" ≠ o1 "mul_done" ∧
    o0 "mul_stall" ≠ o1 "mul_stall" ∧
    o0 "next_cycle_cnt" ≠ o1 "next_cycle_cnt" := by
  decide

/-! ### Isolated Arena 2 Silicon Wasm Closure (`< 5 MiB`, `+0 B` on Poly1305) -/

/-- **Arena 2 Isolated `pp_ct_mul_ctrl` + `wcMac61` Timing-Leakage Mutant Arena Bundle
    (`ct_mul_mutant_arena_wasm_bundle`)**:
    Unites (1) `pp_ct_mul_ctrl` operand-independent fixed-latency timing across arbitrary
    `(rs1_val, rs2_val)`, (2) non-vacuous 4-cycle schedule `0 → 1 → 2 → 3 → 0`,
    (3) bit-exact `hwMac61 = wcMac61` over $\mathbb{F}_{2^{61}-1}$, and
    (4) constructive Lean-kernel refutations of all 3/3 adversarial RTL timing-leakage mutants
    (`rs1==0` early-exit, `rs2==0` stall-drop, `rs1[63]==0` MSB 2-cycle skip). -/
theorem ct_mul_mutant_arena_wasm_bundle :
    (∀ env1 env2 : String → BitVec 128,
      env1 "rst_n" = env2 "rst_n" →
      env1 "op_valid" = env2 "op_valid" →
      env1 "op_is_mul" = env2 "op_is_mul" →
      env1 "op_is_mac61" = env2 "op_is_mac61" →
      env1 "cycle_cnt" = env2 "cycle_cnt" →
      let out1 := evalWires env1 ctMulCtrlModule.wires
      let out2 := evalWires env2 ctMulCtrlModule.wires
      out1 "mul_busy" = out2 "mul_busy" ∧
      out1 "mul_stall" = out2 "mul_stall" ∧
      out1 "mul_done" = out2 "mul_done" ∧
      out1 "early_exit_en" = 0#128 ∧
      out2 "early_exit_en" = 0#128 ∧
      out1 "next_cycle_cnt" = out2 "next_cycle_cnt") ∧
    (∀ env : String → BitVec 128,
      let out := evalWires env ctMulCtrlModule.wires
      (env "rst_n" = 0#128 →
        out "mul_busy" = 0#128 ∧ out "mul_stall" = 0#128 ∧ out "mul_done" = 0#128 ∧
        out "early_exit_en" = 0#128 ∧ out "next_cycle_cnt" = 0#128) ∧
      (env "rst_n" = 1#128 → env "op_valid" = 1#128 →
        ((env "op_is_mul" ||| env "op_is_mac61") &&& 1#128) = 1#128 →
        (env "cycle_cnt" = 0#128 →
          out "mul_busy" = 1#128 ∧ out "mul_stall" = 1#128 ∧ out "mul_done" = 0#128 ∧
          out "early_exit_en" = 0#128 ∧ out "next_cycle_cnt" = 1#128) ∧
        (env "cycle_cnt" = 1#128 →
          out "mul_busy" = 1#128 ∧ out "mul_stall" = 1#128 ∧ out "mul_done" = 0#128 ∧
          out "early_exit_en" = 0#128 ∧ out "next_cycle_cnt" = 2#128) ∧
        (env "cycle_cnt" = 2#128 →
          out "mul_busy" = 1#128 ∧ out "mul_stall" = 1#128 ∧ out "mul_done" = 0#128 ∧
          out "early_exit_en" = 0#128 ∧ out "next_cycle_cnt" = 3#128) ∧
        (env "cycle_cnt" = 3#128 →
          out "mul_busy" = 1#128 ∧ out "mul_stall" = 0#128 ∧ out "mul_done" = 1#128 ∧
          out "early_exit_en" = 0#128 ∧ out "next_cycle_cnt" = 0#128))) ∧
    (∀ (k1 k2 msg : Fin P61),
      (hwMac61 (BitVec.ofNat 64 k1.val) (BitVec.ofNat 64 k2.val) (BitVec.ofNat 64 msg.val)).toNat =
        (wcMac61 k1 k2 msg).val) ∧
    (evalWires (mkActiveMac61Env 0#128 0#128 7#128) ctMulMutant_rs1ZeroEarlyExit.wires "mul_done" ≠
     evalWires (mkActiveMac61Env 0#128 1#128 7#128) ctMulMutant_rs1ZeroEarlyExit.wires "mul_done") ∧
    (evalWires (mkActiveMac61Env 0#128 7#128 0#128) ctMulMutant_rs2ZeroSkipStall.wires "mul_stall" ≠
     evalWires (mkActiveMac61Env 0#128 7#128 1#128) ctMulMutant_rs2ZeroSkipStall.wires "mul_stall") ∧
    (evalWires (mkActiveMac61Env 1#128 0#128 7#128) ctMulMutant_msbBranchLatency.wires "mul_done" ≠
     evalWires (mkActiveMac61Env 1#128 0x8000000000000000#128 7#128) ctMulMutant_msbBranchLatency.wires "mul_done") :=
  ⟨ir_ct_mul_ctrl_operand_independent,
   ir_ct_mul_ctrl_fixed_latency_schedule,
   hwMac61_eq_wcMac61,
   mutant1_rs1_zero_leaks_timing.2.2.2.2.2.2.2.1,
   mutant2_rs2_zero_leaks_timing.2.2.2.2.2.2.2.1,
   mutant3_msb_branch_leaks_timing.2.2.2.2.2.2.2.1⟩

end PhysProofSoC.CtMulMutantArena
