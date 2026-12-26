#!/usr/bin/env python3
"""Unit tests for `scripts/system_sim_ledger.py` & `--sim-ledger` RV64 CEGIS hook."""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
for p in (SCRIPT_DIR, SCRIPTS_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import rv64_cegis_superopt as cegis  # noqa: E402
import system_sim_ledger as sys_sim  # noqa: E402


class TestSystemSimLedger(unittest.TestCase):
    def test_neon_floor_and_bans_enforced_fail_closed(self) -> None:
        self.assertEqual(sys_sim.DEFAULT_SYSTEM_POLICY_MODEL, "Gemini Neon (XHigh)")
        self.assertEqual(sys_sim.assert_system_model_allowed("Gemini Neon (High)"), "Gemini Neon (High)")
        self.assertEqual(sys_sim.assert_system_model_allowed("Gemini Neon (XHigh)"), "Gemini Neon (XHigh)")
        self.assertEqual(sys_sim.assert_system_model_allowed("Orchestrator (Neon)"), "Orchestrator (Neon)")
        self.assertEqual(sys_sim.assert_system_model_allowed("gemini-4-neon-high"), "Gemini Neon (High)")
        self.assertEqual(sys_sim.assert_system_model_allowed("gemini-neon"), "Gemini Neon (XHigh)")

        # Research scope allows Carbon + Neon, while still rejecting Helium, Argon, Flash, Hydrogen, 7B
        self.assertEqual(
            sys_sim.assert_system_model_allowed("Gemini Carbon (High)", run_scope="research"),
            "Gemini Carbon (High)",
        )
        self.assertEqual(
            sys_sim.assert_system_model_allowed("Orchestrator (Carbon)", run_scope="research"),
            "Orchestrator (Carbon)",
        )
        for bad_research in (
            "Gemini Helium (High)",
            "Gemini 4 Argon",
            "flash",
            "Gemini Hydrogen (XHigh)",
            "deepseek-ai/DeepSeek-Prover-V2-7B",
        ):
            with self.assertRaises(sys_sim.SystemModelPolicyError):
                sys_sim.assert_system_model_allowed(bad_research, run_scope="research")

        # Standard scope rejects Helium, Argon, Flash, Carbon, Hydrogen, inherit, and 7B open-weights
        for bad in (
            "Gemini Helium (High)",
            "Gemini 4 Argon",
            "argon",
            "flash",
            "flash_lite",
            "Gemini 2.5 Flash",
            "Gemini Carbon (High)",
            "Orchestrator (Carbon)",
            "Gemini Hydrogen (XHigh)",
            "inherit",
            "",
            "deepseek-ai/DeepSeek-Prover-V2-7B",
        ):
            with self.assertRaises(sys_sim.SystemModelPolicyError, msg=f"Must reject {bad!r}"):
                sys_sim.assert_system_model_allowed(bad, run_scope="standard")

        # Corpus swarm >= 50 allows Helium, < 50 rejects Helium, and Carbon still rejected in corpus swarm
        self.assertEqual(
            sys_sim.assert_system_model_allowed(
                "Gemini Helium (XHigh)", run_scope="corpus_module_swarm", target_module_count=50
            ),
            "Gemini Helium (XHigh)",
        )
        with self.assertRaises(sys_sim.SystemModelPolicyError):
            sys_sim.assert_system_model_allowed(
                "Gemini Helium (XHigh)", run_scope="corpus_module_swarm", target_module_count=49
            )
        with self.assertRaises(sys_sim.SystemModelPolicyError):
            sys_sim.assert_system_model_allowed(
                "Gemini Carbon (High)", run_scope="corpus_module_swarm", target_module_count=1787
            )

    def test_canonical_sys_problems_tcb_firewall_and_zero_pii(self) -> None:
        self.assertEqual(
            set(sys_sim.CANONICAL_SYSTEM_ROOT_CAUSES.keys()),
            {"SYS-P1", "SYS-P2", "SYS-P3", "SYS-P4", "SYS-P5", "SYS-P6"},
        )
        ledger = sys_sim.SystemSimLedger(policy_model="Gemini Neon (High)")
        rec = ledger.record_attempt(
            sys_problem_id="SYS-P3",
            target_name="ct_select64",
            action_summary="Keep all temps in caller-saved t0-t6",
            observation_summary="LP64 ABI frame preserved",
            touched_components=["os/scripts/rv64_cegis_superopt.py"],
            predicted_targets=["ct_select64"],
            fixed=["ct_select64"],
            missed=[],
            round_idx=1,
        )
        self.assertEqual(rec["attempt_id"], "SYS-P3-A1")

        # TCB / immutable paths blocked fail-closed
        for bad_path in (
            "metal/tcb/stage0-lrat-check/src/lib.rs",
            "TRUST.md",
            "scripts/check_trust_surface.py",
            "scripts/lean_packages.py",
            "scripts/proof_gate.py",
            "scripts/test_proof_gate.py",
            "scripts/audit_env.lean",
            "silicon/PhysProofSoC/Mutants/Mutant01.lean",
            "silicon/PhysProofSoC/Cmos0.lean",
            "silicon/PhysProofSoC/CmosMutants0.lean",
            "silicon/PhysProofSoC/Lrat0.lean",
            "silicon/PhysProofSoC/Q411MacTile.lean",
            "os/PhysProofOS/PccWireGate0.lean",
            "os/PhysProofOS/Q411PcbmCompiler0.lean",
            "../TRUST.md",
            ".github/workflows/ci.yml",
        ):
            with self.assertRaises(sys_sim.SystemSimFirewallError, msg=f"Must block {bad_path!r}"):
                sys_sim.assert_system_components_allowed([bad_path])

        # PII blocked fail-closed
        with self.assertRaises(ValueError):
            ledger.record_attempt(
                sys_problem_id="SYS-P1",
                target_name="t",
                action_summary="Built in /home/alice/Projects/physproof-system",
                observation_summary="ok",
                touched_components=["os/scripts/rv64_cegis_superopt.py"],
                predicted_targets=["t"],
                fixed=["t"],
                missed=[],
            )

    def test_repair_churn_gate_40pct_and_27_mutant_retention(self) -> None:
        ok_v = sys_sim.evaluate_repair_churn_gate(
            total_attempts=20,
            repair_attempts=8,  # exact 40.0%
            rtl_killed=15,
            rtl_total=15,
            cmos_killed=6,
            cmos_total=6,
            forged_lrat_killed=6,
            forged_lrat_total=6,
        )
        self.assertTrue(ok_v.ok)
        self.assertEqual(ok_v.repair_churn_ratio, 0.4)
        self.assertEqual(ok_v.mutant_retention_rate, 1.0)

        # > 40% churn fails closed
        bad_churn = sys_sim.evaluate_repair_churn_gate(total_attempts=20, repair_attempts=9)
        self.assertFalse(bad_churn.ok)
        self.assertTrue(any("repair_churn_exceeded" in v for v in bad_churn.violations))

        # Regression below REQUIRED_RTL_MUTANTS (15) fails closed even at 11/11
        old_rtl = sys_sim.evaluate_repair_churn_gate(total_attempts=10, repair_attempts=2, rtl_killed=11, rtl_total=11)
        self.assertFalse(old_rtl.ok)
        self.assertTrue(any("rtl_mutant_regression" in v for v in old_rtl.violations))

        # Any single survived RTL, CMOS, or forged-LRAT mutant fails closed
        everything = {"rtl_killed": 15, "cmos_killed": 6, "forged_lrat_killed": 6}
        for kw in (
            {"rtl_killed": 14},
            {"cmos_killed": 5},
            {"forged_lrat_killed": 5},
        ):
            bad_m = sys_sim.evaluate_repair_churn_gate(total_attempts=10, repair_attempts=2, **(everything | kw))
            self.assertFalse(bad_m.ok)
            self.assertLess(bad_m.mutant_retention_rate, 1.0)
            self.assertFalse(sys_sim.evaluate_repair_churn_gate(total_attempts=10, repair_attempts=2, **kw).ok)

        # Mutants that nobody ran are not reported as killed
        churn_only = sys_sim.evaluate_repair_churn_gate(total_attempts=10, repair_attempts=2)
        self.assertTrue(churn_only.ok)
        self.assertIsNone(churn_only.mutant_retention_rate)
        self.assertIsNone(churn_only.rtl_killed)

    def test_cegis_sim_ledger_hook_is_deterministic_zero_pii_and_zero_wasm_delta(self) -> None:
        results = cegis.run_all_cegis_targets(backend="python")
        with tempfile.TemporaryDirectory() as td:
            p1 = pathlib.Path(td) / "sim1.json"
            p2 = pathlib.Path(td) / "sim2.json"
            info1 = cegis.emit_cegis_system_sim_ledger(results, p1, policy_model="Gemini Neon (High)")
            info2 = cegis.emit_cegis_system_sim_ledger(results, p2, policy_model="Gemini Neon (High)")
            self.assertEqual(info1["sim_ledger_sha256"], info2["sim_ledger_sha256"])
            self.assertEqual(p1.read_text(encoding="utf-8"), p2.read_text(encoding="utf-8"))

            loaded = sys_sim.SystemSimLedger.load(p1)
            self.assertEqual(loaded.ledger_sha256(), info1["sim_ledger_sha256"])
            self.assertTrue(loaded.repair_churn_gate["ok"])
            self.assertLessEqual(loaded.repair_churn_gate["repair_churn_ratio"], 0.40)
            self.assertIsNone(loaded.repair_churn_gate["mutant_retention_rate"])

            all_attempts = [a for prob in loaded.problems for a in prob["attempts"]]
            covered_targets = {a["target"] for a in all_attempts}
            self.assertEqual(len(covered_targets), 7)
            self.assertTrue(all(a["outcome"]["wasm_bytes_delta"] == 0 for a in all_attempts))
            # Preserved counterexample attempts exist alongside verified winners
            self.assertTrue(any(a["outcome"]["reverted_or_replaced"] for a in all_attempts))
            self.assertTrue(any(len(a["outcome"]["fixed"]) == 1 for a in all_attempts))

            # Banned model fails closed through CEGIS hook
            with self.assertRaises(sys_sim.SystemModelPolicyError):
                cegis.emit_cegis_system_sim_ledger(results, pathlib.Path(td) / "bad.json", policy_model="flash")

            # Cross-ISA carry-forward provenance (RV64IM -> AArch64 / x86_64)
            carried = loaded.carry_forward_cross_isa(
                source_isa="RV64IM",
                target_isas=("AArch64", "x86_64"),
                next_policy_model="Gemini Neon (XHigh)",
                session_tag="wave2-cross-isa",
            )
            self.assertEqual(carried["prior_ledger_sha256"], info1["sim_ledger_sha256"])
            self.assertEqual(carried["source_isa"], "RV64IM")
            self.assertEqual(carried["target_isas"], ["AArch64", "x86_64"])
            self.assertEqual(loaded.policy_model, "Gemini Neon (XHigh)")
            p3 = pathlib.Path(td) / "sim_carried.json"
            sha3 = loaded.save(p3)
            reloaded3 = sys_sim.SystemSimLedger.load(p3)
            self.assertEqual(reloaded3.ledger_sha256(), sha3)
            self.assertEqual(reloaded3.carried_from["source_isa"], "RV64IM")


if __name__ == "__main__":
    unittest.main()
