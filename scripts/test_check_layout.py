#!/usr/bin/env python3
"""Unit tests for scripts/check_layout.py: each rule must report a violation."""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_layout as cl  # noqa: E402


def make_repo(root: Path) -> None:
    files = {"lean-toolchain": "leanprover/lean4:v4.37.0\n"}
    for pkg in cl.ALL_PACKAGES:
        files[f"{pkg}/lean-toolchain"] = "leanprover/lean4:v4.37.0\n"
        files[f"{pkg}/lake-manifest.json"] = '{"packages": []}'
    del files["isa/lake-manifest.json"]
    files["silicon/lakefile.toml"] = '[[require]]\nname = "PhysProofISA"\npath = "../isa"\n'
    files["silicon/PhysProofSoC/RtlIr.lean"] = "import PhysProofISA.Rv64Isa\n"
    files["isa/PhysProofISA/ConstTime.lean"] = "import PhysProofISA.Rv64Isa\n"
    files["os/PhysProofOS/ConstTime.lean"] = "import PhysProofISA.ConstTime\n"
    for rel, text in files.items():
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text(text, encoding="utf-8")


class LayoutTests(unittest.TestCase):
    def report(self, rel: str | None = None, text: str | None = None) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            make_repo(root)
            if rel and text is None:
                (root / rel).unlink()
            elif rel:
                (root / rel).write_text(text or "", encoding="utf-8")
            return cl.problems(root)

    def test_good_layout(self) -> None:
        self.assertEqual(self.report(), [])

    def test_repository(self) -> None:
        self.assertEqual(cl.problems(cl.REPO), [])

    def test_each_rule_reports_a_violation(self) -> None:
        cases = [
            ("os/lean-toolchain", "leanprover/lean4:v4.36.0\n", "os/lean-toolchain differs"),
            ("silicon/lakefile.toml", 'path = "../os"\n', "mentions ../os"),
            ("silicon/PhysProofSoC/RtlIr.lean", "import PhysProofOS.BootProof\n", "imports PhysProofOS.BootProof"),
            ("isa/PhysProofISA/ConstTime.lean", "import Std.Data\n", "must import only PhysProofISA modules"),
            ("isa/PhysProofISA/ConstTime.lean", "def x := 1\n", "must import only PhysProofISA modules"),
            ("os/PhysProofOS/ConstTime.lean", "import PhysProofISA.ConstTime\nimport PhysProofOS.BootProof\n", "must import only PhysProofISA.ConstTime"),
            ("integration/lake-manifest.json", '{"packages": [{"name": "mathlib"}]}', "contains Mathlib"),
            ("os-aeneas/lean-toolchain", None, "missing file: os-aeneas/lean-toolchain"),
            ("silicon/lake-manifest.json", None, "missing file: silicon/lake-manifest.json"),
            ("os/PhysProofOS/ConstTime.lean", None, "missing file: os/PhysProofOS/ConstTime.lean"),
        ]
        for rel, text, expected in cases:
            with self.subTest(file=rel, text=text):
                self.assertTrue(any(expected in line for line in self.report(rel, text)))


if __name__ == "__main__":
    unittest.main()
