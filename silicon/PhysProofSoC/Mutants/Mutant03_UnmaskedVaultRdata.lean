import PhysProofSoC.RtlIr

/-!
# Mutant 03 — Drive `vault_rdata_bus` Without `vault_ce` Isolation Mux (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: raw Vault SRAM output lines drive `vault_rdata_bus` continuously
even when `vault_ce = 0`, leaking secret bits onto the internal bus in U-mode.
The Lean 4 kernel MUST reject `mutant03_vault_rdata_masked`!
-/

namespace PhysProofSoC.Mutants.Mutant03

open PhysProofSoC.RtlIr

def vaultRdataLeakMutant : RtlModule :=
  { pmpVaultGateModule with
      wires :=
        [ { target := "is_mmode", width := 1, rhs := .eq (.wire "priv_mode") (.const 2 3) }
        , { target := "in_vault", width := 1
          , rhs := .bitAnd (.uge (.wire "addr") (.const 64 0x80001000))
                           (.ule (.wire "addr") (.const 64 0x80001FFF)) }
        , { target := "vault_ce", width := 1
          , rhs := .bitAnd (.bitAnd (.wire "is_mmode") (.wire "in_vault")) (.wire "pmp_allow") }
        , { target := "vault_we", width := 1, rhs := .bitAnd (.wire "vault_ce") (.wire "is_write") }
        , { target := "vault_rdata_bus", width := 64, rhs := .wire "vault_raw_rdata" } -- BUG: unmasked!
        , { target := "vault_zeroize_en", width := 1, rhs := .bitAnd (.wire "is_mmode") (.wire "zeroize_req") }
        ]
  }

/-- Outside M-mode the Vault read-data bus is 0. -/
abbrev Spec (m : RtlModule) : Prop :=
  ∀ env : String → BitVec 128,
    env "priv_mode" ≠ 3#128 →
    let out := evalWires env m.wires
    out "vault_rdata_bus" = 0#128

-- CONTROL: vaultRdataLeakMutant => pmpVaultGateModule
/-- MUST FAIL: `vault_rdata_bus` exposes raw Vault secrets in U-mode. -/
theorem mutant03_vault_rdata_masked : Spec vaultRdataLeakMutant := by
  intro env hNonM
  have hNeq : (env "priv_mode" == 3#128) = false := beq_false_of_ne hNonM
  simp [vaultRdataLeakMutant, evalWires, evalExpr, widthMask, hNeq]

/-- Counterexample: U-mode, with `0xA5` on the raw Vault SRAM output. -/
theorem mutant03_counterexample : ¬ Spec vaultRdataLeakMutant := by
  intro h
  have h1 := h (fun k => if k = "vault_raw_rdata" then 0xA5#128 else 0#128) (by decide)
  revert h1
  decide

end PhysProofSoC.Mutants.Mutant03
