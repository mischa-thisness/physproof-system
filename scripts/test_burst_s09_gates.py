#!/usr/bin/env python3
"""Tests of gates that passed without checking anything."""
from __future__ import annotations

import contextlib
import gzip
import io
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import export_proofs as ep  # noqa: E402
import ndjson_signature_gate as nsg  # noqa: E402


class AuditDirNeedsPins(unittest.TestCase):
    DECL = "PhysProofOS.Demo.headline_ok"

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = pathlib.Path(tmp.name)
        raw = nsg._build_synthetic_ndjson(target_type_ie=22)
        (self.dir / "demo.ndjson.gz").write_bytes(gzip.compress(raw))
        self.pin = {key: value for key, value in nsg.audit_ndjson_bytes(raw, self.DECL).items() if key == "decl" or key.endswith("_sha256")}

    def audit(self, proofs: dict | None) -> tuple[int, str]:
        pins = self.dir / "pins.json"
        pins.unlink(missing_ok=True)
        if proofs is not None:
            pins.write_text(json.dumps({"proofs": proofs}), encoding="utf-8")
        with (
            mock.patch.object(ep, "SYSTEM_PROOFS", [{"key": "demo", "decl": self.DECL}]),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            return nsg.main(["--audit-dir", str(self.dir), "--pins", str(pins), "--jobs", "1"]), err.getvalue()

    def test_audit_fails_without_a_pin(self) -> None:
        self.assertEqual(self.audit({"demo": self.pin}), (0, ""))
        for proofs, reason in ((None, "no pin file"), ({}, "no signature pin"), ({"other": self.pin}, "no signature pin")):
            with self.subTest(reason=reason):
                code, err = self.audit(proofs)
                self.assertEqual(code, 1)
                self.assertIn(reason, err)


class NoNetworkWrapper(unittest.TestCase):
    def test_nothing_runs_without_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake = pathlib.Path(td) / "bwrap"
            fake.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")  # as on a machine that forbids user namespaces
            fake.chmod(0o755)
            proc = subprocess.run(
                [shutil.which("bash"), str(SCRIPTS_DIR / "run_bwrap_lake.sh"), "echo", "it ran"],
                env={"PATH": f"{td}:/usr/bin:/bin", "HOME": td},
                capture_output=True,
                text=True,
            )
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout, "")
        self.assertIn("was not run", proc.stderr)


if __name__ == "__main__":
    unittest.main()
