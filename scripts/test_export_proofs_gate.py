#!/usr/bin/env python3
"""Unit tests for the CI 3-axis browser Wasm proof-size gate in scripts/export_proofs.py."""
from __future__ import annotations

import pathlib
import sys
import unittest

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import export_proofs as ep  # noqa: E402


class WasmThreeAxisGateTests(unittest.TestCase):
    def test_clean_closure_passes(self) -> None:
        r = ep.evaluate_wasm_gate(
            "leanos_const_time",
            raw_bytes=18 * 1024 * 1024,
            peak_ram_bytes=64 * 1_000_000,
            verify_ms=1150.0,
        )
        self.assertEqual(r["status"], "PASS")
        self.assertEqual(r["warnings"], [])
        self.assertEqual(r["failures"], [])

    def test_warns_above_22_mib_under_25_mib(self) -> None:
        r = ep.evaluate_wasm_gate(
            "leanos_superopt_equiv",
            raw_bytes=int(23.5 * 1024 * 1024),
            peak_ram_bytes=110 * 1_000_000,
            verify_ms=2900.0,
        )
        self.assertEqual(r["status"], "WARN")
        self.assertEqual(len(r["warnings"]), 1)
        self.assertIn("22.00 MiB", r["warnings"][0])
        self.assertEqual(r["failures"], [])

    def test_fails_above_25_mib_raw(self) -> None:
        r = ep.evaluate_wasm_gate(
            "new_closure_too_big",
            raw_bytes=int(25.1 * 1024 * 1024),
            peak_ram_bytes=80 * 1_000_000,
            verify_ms=900.0,
        )
        self.assertEqual(r["status"], "FAIL")
        self.assertTrue(any("25.00 MiB" in f for f in r["failures"]))

    def test_fails_above_256_mb_peak_ram(self) -> None:
        r = ep.evaluate_wasm_gate(
            "new_closure_oom",
            raw_bytes=15 * 1024 * 1024,
            peak_ram_bytes=260 * 1_000_000,
            verify_ms=900.0,
        )
        self.assertEqual(r["status"], "FAIL")
        self.assertTrue(any("256.0 MB" in f for f in r["failures"]))

    def test_fails_above_5000_ms_latency(self) -> None:
        r = ep.evaluate_wasm_gate(
            "new_closure_slow",
            raw_bytes=15 * 1024 * 1024,
            peak_ram_bytes=80 * 1_000_000,
            verify_ms=5200.0,
        )
        self.assertEqual(r["status"], "FAIL")
        self.assertTrue(any("5000 ms" in f for f in r["failures"]))

    def test_zero_legacy_pins_remaining(self) -> None:
        self.assertEqual(
            ep.LEGACY_WASM_CEILINGS,
            {},
            "All 4 legacy browser Wasm pins must remain eliminated (LEGACY_WASM_CEILINGS == {})",
        )

    def test_former_legacy_closures_enforced_strictly(self) -> None:
        for key in (
            "leanos_stage3_sv39_opt",
            "leanos_stage3_vault_pmp",
            "leanos_microkernel_opt",
            "soc_cycle_ni",
        ):
            ok = ep.evaluate_wasm_gate(
                key,
                raw_bytes=20 * 1024 * 1024,
                peak_ram_bytes=120 * 1_000_000,
                verify_ms=1500.0,
            )
            self.assertEqual(ok["status"], "PASS", f"{key} should PASS within strict 3-axis budget")
            self.assertEqual(ok["warnings"], [])
            self.assertEqual(ok["failures"], [])

            bad_raw = ep.evaluate_wasm_gate(
                key,
                raw_bytes=int(25.5 * 1024 * 1024),
                peak_ram_bytes=120 * 1_000_000,
                verify_ms=1500.0,
            )
            self.assertEqual(bad_raw["status"], "FAIL", f"{key} must FAIL above 25 MiB raw")

            bad_ram = ep.evaluate_wasm_gate(
                key,
                raw_bytes=10 * 1024 * 1024,
                peak_ram_bytes=270 * 1_000_000,
                verify_ms=1500.0,
            )
            self.assertEqual(bad_ram["status"], "FAIL", f"{key} must FAIL above 256 MB RAM")

            bad_time = ep.evaluate_wasm_gate(
                key,
                raw_bytes=10 * 1024 * 1024,
                peak_ram_bytes=120 * 1_000_000,
                verify_ms=5200.0,
            )
            self.assertEqual(bad_time["status"], "FAIL", f"{key} must FAIL above 5000 ms latency")

    def test_legacy_pin_ceiling_enforcement_when_patched(self) -> None:
        from unittest import mock

        fake_pins = {
            "synthetic_legacy_key": {
                "max_raw_bytes": int(28.5 * 1024 * 1024),
                "max_ram_bytes": ep.WASM_RAM_MAX_BYTES,
                "max_verify_ms": ep.WASM_TIME_MAX_MS,
                "reason": "synthetic unit-test ceiling",
            }
        }
        with mock.patch.dict(ep.LEGACY_WASM_CEILINGS, fake_pins, clear=True):
            ok = ep.evaluate_wasm_gate(
                "synthetic_legacy_key",
                raw_bytes=int(27.84 * 1024 * 1024),
                peak_ram_bytes=148 * 1_000_000,
                verify_ms=1050.0,
            )
            self.assertEqual(ok["status"], "LEGACY_PIN")
            self.assertEqual(ok["failures"], [])

            bad = ep.evaluate_wasm_gate(
                "synthetic_legacy_key",
                raw_bytes=int(29.0 * 1024 * 1024),
                peak_ram_bytes=148 * 1_000_000,
                verify_ms=1050.0,
            )
            self.assertEqual(bad["status"], "FAIL")
            self.assertTrue(any("28.50 MiB" in f for f in bad["failures"]))

    def test_markdown_summary_table_formatting(self) -> None:
        row = ep.evaluate_wasm_gate(
            "leanos_const_time",
            raw_bytes=18 * 1024 * 1024,
            peak_ram_bytes=64 * 1_000_000,
            verify_ms=1150.0,
        )
        row["gz_bytes"] = 2_800_000
        md = ep.format_wasm_telemetry_markdown([row])
        self.assertIn("| `leanos_const_time` | 18.00 |", md)
        self.assertIn("**PASS**", md)
        self.assertIn("1/1 cleared", md)

    def test_publish_rejects_skip_wasm_gate_flag(self) -> None:
        import subprocess
        res = subprocess.run(
            [sys.executable, str(SCRIPTS_DIR / "export_proofs.py"), "--publish", "--skip-wasm-gate"],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("--skip-wasm-gate", res.stderr)

    def test_layer1_ndjson_signature_gate_self_test_and_pins_present(self) -> None:
        import json
        import ndjson_signature_gate as nsg  # noqa: E402

        nsg.run_self_test()
        pins_path = SCRIPTS_DIR / "headline_signature_pins.json"
        self.assertTrue(pins_path.is_file(), "Missing scripts/headline_signature_pins.json")
        doc = json.loads(pins_path.read_text(encoding="utf-8"))
        self.assertEqual(doc.get("proof_count"), len(ep.SYSTEM_PROOFS))
        self.assertEqual(set(doc.get("proofs", {}).keys()), {p["key"] for p in ep.SYSTEM_PROOFS})

    def test_publish_only_verifies_checksums_and_wasm_gate_fail_closed(self) -> None:
        import hashlib
        import json
        import tempfile

        with tempfile.TemporaryDirectory() as td:
            d = pathlib.Path(td)
            keys = ["k1", "k2"]
            sums = []
            for k in keys:
                payload = f"gz-{k}".encode("utf-8")
                (d / f"{k}.ndjson.gz").write_bytes(payload)
                sums.append(f"{hashlib.sha256(payload).hexdigest()}  {k}.ndjson.gz")
            (d / "SHA256SUMS.txt").write_text("\n".join(sums) + "\n", encoding="utf-8")
            (d / "wasm-gate-report.json").write_text(
                json.dumps(
                    {
                        "schema": "ppl-wasm-gate-v1",
                        "passed": True,
                        "failures": [],
                        "proofs": [{"key": k, "status": "PASS"} for k in keys],
                    }
                ),
                encoding="utf-8",
            )
            (d / "proofs.json").write_text(
                json.dumps({"schema": "ppl-proofs-v1", "proofs": [{"key": k} for k in keys]}),
                encoding="utf-8",
            )

            uploaded: list[str] = []

            def fake_put(_ep: str, _tok: str, target: str, _data: bytes, _ct: str) -> None:
                uploaded.append(target)

            rc = ep.publish_verified_dir(d, "https://example.invalid", "tok", put_fn=fake_put, expected_keys=keys)
            self.assertEqual(rc, 0)
            self.assertEqual(uploaded, ["proofs/k1.ndjson.gz", "proofs/k2.ndjson.gz", "proofs/manifest.json"])

            # Tamper artifact bytes -> SHA-256 mismatch must fail closed before any PUT
            uploaded.clear()
            (d / "k1.ndjson.gz").write_bytes(b"TAMPERED")
            with self.assertRaisesRegex(RuntimeError, "SHA-256 mismatch"):
                ep.publish_verified_dir(d, "https://example.invalid", "tok", put_fn=fake_put, expected_keys=keys)
            self.assertEqual(uploaded, [])

            # Restore artifact, mark Wasm gate failed -> must fail closed before any PUT
            (d / "k1.ndjson.gz").write_bytes(b"gz-k1")
            (d / "wasm-gate-report.json").write_text(
                json.dumps({"schema": "ppl-wasm-gate-v1", "passed": False, "failures": ["too big"], "proofs": []}),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "wasm-gate-report.json"):
                ep.publish_verified_dir(d, "https://example.invalid", "tok", put_fn=fake_put, expected_keys=keys)
            self.assertEqual(uploaded, [])

    def test_zero_axiom_tier_resolution_and_backward_compat(self) -> None:
        import ndjson_signature_gate as nsg  # noqa: E402

        # All 39 SYSTEM_PROOFS: 6 pure-CIC_0 cmos0_* entries default to zero_axiom; 33 kernel_pure default to kernel_pure
        self.assertEqual(len(ep.SYSTEM_PROOFS), 39)
        cmos_specs = [s for s in ep.SYSTEM_PROOFS if s["key"].startswith("cmos0_")]
        non_cmos_specs = [s for s in ep.SYSTEM_PROOFS if not s["key"].startswith("cmos0_")]
        self.assertEqual(len(cmos_specs), 6)
        self.assertEqual(len(non_cmos_specs), 33)
        for spec in cmos_specs:
            self.assertEqual(ep.resolve_entry_tier(spec), "zero_axiom")
            self.assertEqual(nsg.resolve_entry_tier(spec), "zero_axiom")
            self.assertTrue(spec.get("zero_axioms"))
            self.assertEqual(spec.get("wasm_profile"), "mobile_instant")
        for spec in non_cmos_specs:
            self.assertEqual(ep.resolve_entry_tier(spec), "kernel_pure")
            self.assertEqual(nsg.resolve_entry_tier(spec), "kernel_pure")
            # CLI --tier zero_axiom overrides any entry to zero_axiom
            self.assertEqual(ep.resolve_entry_tier(spec, "zero_axiom"), "zero_axiom")
            self.assertEqual(nsg.resolve_entry_tier(spec, "zero_axiom"), "zero_axiom")

        # Per-entry tier: "zero_axiom" and audit_tier: "zero_axiom" both activate zero_axiom
        self.assertEqual(ep.resolve_entry_tier({"tier": "zero_axiom"}), "zero_axiom")
        self.assertEqual(nsg.resolve_entry_tier({"tier": "zero_axiom"}), "zero_axiom")
        self.assertEqual(ep.resolve_entry_tier({"tier": "UI Label", "audit_tier": "zero_axiom"}), "zero_axiom")
        self.assertEqual(nsg.resolve_entry_tier({"tier": "UI Label", "audit_tier": "zero_axiom"}), "zero_axiom")

        with self.assertRaises(ValueError):
            ep.resolve_entry_tier({}, "bogus_tier")
        with self.assertRaises(ValueError):
            nsg.resolve_entry_tier({}, "bogus_tier")

    def test_cmos0_reconciliation_no_duplicates_and_metadata_preserved(self) -> None:
        import json
        import tempfile

        fake_base = [{"key": f"pp_{i:02d}", "tier": "PhysProof"} for i in range(46)]
        fake_manifest_proofs = (
            fake_base
            + [{"key": s["key"], "tier": s["tier"]} for s in ep.SYSTEM_PROOFS]
        )
        with tempfile.TemporaryDirectory() as td:
            mp = pathlib.Path(td) / "proofs.json"
            mp.write_text(json.dumps({"schema": "ppl-proofs-v1", "proofs": fake_manifest_proofs}), encoding="utf-8")
            loaded = ep.load_base_physproof_entries(mp, "https://example.invalid")
            self.assertEqual(len(loaded), 46)
            self.assertFalse(any(p["key"].startswith("cmos0_") for p in loaded))

            exported = [
                ep.build_exported_entry(s, 1000, 5000, ep.resolve_entry_tier(s))
                for s in ep.SYSTEM_PROOFS
            ]
            merged = ep.canonicalize_merged_proofs(loaded, exported)
            self.assertEqual(len(merged), 85)
            self.assertEqual(len({p["key"] for p in merged}), 85)
            # Deterministic order: [46 PhysProof] + [6 cmos0_*] + [33 system]
            self.assertTrue(all(p["key"].startswith("pp_") for p in merged[:46]))
            self.assertTrue(all(p["key"].startswith("cmos0_") for p in merged[46:52]))
            self.assertTrue(all(p["key"].startswith(("leanos_", "soc_", "system_")) for p in merged[52:]))
            for p in merged[46:52]:
                self.assertIs(p.get("zero_axioms"), True)
                self.assertEqual(p.get("wasm_profile"), "mobile_instant")

    def test_zero_axiom_six_conjunct_report_validation(self) -> None:
        clean_rep = {
            "ok": True,
            "target_found": True,
            "target_is_proof": True,
            "standard_axioms_only": True,
            "axioms": [],
        }
        clean_sig = {"target_is_proof": True, "axioms": [], "quots": [], "opaques": []}
        self.assertEqual(ep.validate_verify_report_for_tier(clean_rep, "k", "zero_axiom", sig_res=clean_sig), [])

        # propext allowed in kernel_pure, rejected in zero_axiom
        propext_rep = {**clean_rep, "axioms": ["propext"]}
        self.assertEqual(ep.validate_verify_report_for_tier(propext_rep, "k", "kernel_pure"), [])
        errs_ax = ep.validate_verify_report_for_tier(propext_rep, "k", "zero_axiom", sig_res=clean_sig)
        self.assertTrue(any("forbids axioms" in e for e in errs_ax), errs_ax)

        # quots rejected in zero_axiom (via either verifier report or Layer 1 sig_res)
        errs_q1 = ep.validate_verify_report_for_tier({**clean_rep, "quots": 1}, "k", "zero_axiom", sig_res=clean_sig)
        self.assertTrue(any("forbids quots" in e for e in errs_q1), errs_q1)
        errs_q2 = ep.validate_verify_report_for_tier(clean_rep, "k", "zero_axiom", sig_res={**clean_sig, "quots": ["Quot"]})
        self.assertTrue(any("forbids quots" in e for e in errs_q2), errs_q2)

        # opaques rejected in zero_axiom (including String.Internal.append)
        errs_o1 = ep.validate_verify_report_for_tier({**clean_rep, "opaques": ["String.Internal.append"]}, "k", "zero_axiom", sig_res=clean_sig)
        self.assertTrue(any("forbids opaques" in e for e in errs_o1), errs_o1)
        errs_o2 = ep.validate_verify_report_for_tier(clean_rep, "k", "zero_axiom", sig_res={**clean_sig, "opaques": ["String.Internal.append"]})
        self.assertTrue(any("forbids opaques" in e for e in errs_o2), errs_o2)

        # target_is_proof=False rejected in zero_axiom
        errs_np = ep.validate_verify_report_for_tier({**clean_rep, "target_is_proof": False}, "k", "zero_axiom", sig_res=clean_sig)
        self.assertTrue(any("target_is_proof=False" in e for e in errs_np), errs_np)


if __name__ == "__main__":
    unittest.main()
