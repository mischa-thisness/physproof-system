#!/usr/bin/env python3
"""Tests for the dependency scan of metal/ and for the time limit of a published export."""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import check_trust_surface as cts  # noqa: E402
import export_proofs as ep  # noqa: E402


class MetalDependencyTests(unittest.TestCase):
    def test_external_dependencies_in_every_spelling(self) -> None:
        for text in (
            '[dependencies]\nserde = "1"\n',
            '[dependencies]\nserde_path_to_error = "0.1"\n',
            '[dependencies]\nserde = { git = "https://example.invalid/path" }\n',
            '[dependencies.serde]\nversion = "1"\n',
            "[target.'cfg(unix)'.dependencies]\nlibc = \"0.2\"\n",
            "[target.'cfg(unix)'.dev-dependencies.libc]\nversion = \"0.2\"\n",
            'dependencies.serde = "1"\n',
            "[dependencies\n",
        ):
            with self.subTest(text):
                self.assertEqual(len(cts.scan_metal_dependencies("Cargo.toml", text, tcb=False)), 1)

    def test_paths_and_the_edge_out_of_tcb(self) -> None:
        inside = '[dependencies]\na = { path = "../a", default-features = false }\n[dependencies.b]\npath = "../b"\n'
        self.assertEqual(cts.scan_metal_dependencies("Cargo.toml", inside, tcb=True), [])
        edge = '[dependencies.emu]\npath = "../../synth/vm-rv64-emu"\n'
        self.assertEqual(cts.scan_metal_dependencies("Cargo.toml", edge, tcb=False), [])
        self.assertEqual(len(cts.scan_metal_dependencies("Cargo.toml", edge, tcb=True)), 1)


class TimeLimitTests(unittest.TestCase):
    def test_publish_refuses_a_raised_limit(self) -> None:
        for limit in ("60000", "nan"):
            argv = ["export_proofs.py", "--publish", "--wasm-max-ms", limit]
            with self.subTest(limit), mock.patch.object(sys, "argv", argv), mock.patch.object(ep, "find_bin") as find_bin:
                find_bin.side_effect = AssertionError("the export must not start")
                with self.assertRaisesRegex(SystemExit, "--wasm-max-ms"):
                    ep.main()

    def test_report_with_a_raised_or_unknown_limit_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out = pathlib.Path(td)
            (out / "k.ndjson.gz").write_bytes(b"k")
            digest = hashlib.sha256(b"k").hexdigest()
            (out / "SHA256SUMS.txt").write_text(f"{digest}  k.ndjson.gz\n", encoding="utf-8")
            (out / "system-proofs.json").write_text('{"proof_count": 1, "proofs": [{"key": "k"}]}', encoding="utf-8")
            report = {
                "passed": True,
                "failures": [],
                "proofs": [{"key": "k", "status": "PASS", "arithmetic": {"gz_sha256": digest}}],
            }

            def verify(**fields: object) -> dict:
                (out / "wasm-gate-report.json").write_text(json.dumps(report | fields), encoding="utf-8")
                return ep.verify_export_dir(out, ["k"])

            self.assertEqual(verify(budgets={"verify_max_ms": ep.WASM_TIME_MAX_MS})["proof_count"], 1)
            for fields in ({"budgets": {"verify_max_ms": 60000.0}}, {"budgets": {}}, {}):
                with self.subTest(fields), self.assertRaisesRegex(RuntimeError, "time limit"):
                    verify(**fields)


if __name__ == "__main__":
    unittest.main()
