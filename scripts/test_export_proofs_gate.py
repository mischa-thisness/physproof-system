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

    def test_legacy_pin_passes_within_ceiling_and_fails_regression(self) -> None:
        ok = ep.evaluate_wasm_gate(
            "soc_cycle_ni",
            raw_bytes=int(27.84 * 1024 * 1024),
            peak_ram_bytes=148 * 1_000_000,
            verify_ms=1050.0,
        )
        self.assertEqual(ok["status"], "LEGACY_PIN")
        self.assertEqual(ok["failures"], [])

        bad = ep.evaluate_wasm_gate(
            "soc_cycle_ni",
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


if __name__ == "__main__":
    unittest.main()
