#!/usr/bin/env python3
"""Unit tests for Arena 2 cross-repo wcMac61 / ML-KEM / pp_ct_mul_ctrl spec digest."""
from __future__ import annotations

import pathlib
import sys
import tempfile
import unittest
from collections.abc import Callable

OS_SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
SYSTEM_ROOT = OS_SCRIPTS_DIR.parent.parent
sys.path.insert(0, str(OS_SCRIPTS_DIR))
sys.path.insert(0, str(SYSTEM_ROOT / "scripts"))

import arena2_spec_digest as asd  # noqa: E402
import export_proofs as ep  # noqa: E402


def copy_specs(root: pathlib.Path, edit: Callable[[str], str]) -> None:
    """Copy the five Lean files of the spec digest to `root`, with `edit` applied to the mutant arena."""
    for rel in (
        "isa/PhysProofISA/ItsCrypto.lean",
        "os/PhysProofOS/SuperoptPQC.lean",
        "silicon/PhysProofSoC/Mac61Tile.lean",
        "silicon/PhysProofSoC/RtlIr.lean",
        "silicon/PhysProofSoC/CtMulMutantArena.lean",
    ):
        dst = root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        txt = (SYSTEM_ROOT / rel).read_text(encoding="utf-8")
        dst.write_text(edit(txt) if rel.endswith("CtMulMutantArena.lean") else txt, encoding="utf-8")


class Arena2SpecDigestTests(unittest.TestCase):
    def test_live_system_repo_passes_spec_digest(self) -> None:
        rep = asd.verify_arena2_spec_digest(SYSTEM_ROOT)
        self.assertTrue(rep["ok"], rep["errors"])
        self.assertEqual(len(rep["spec_sha256"]), 64)
        self.assertEqual(rep["spec"]["its_mac61"]["modulus_int"], (1 << 61) - 1)
        self.assertEqual(rep["spec"]["mlkem_768"]["q"], 3329)
        self.assertEqual(rep["spec"]["mlkem_768"]["qinv"], 3327)
        self.assertEqual(len(rep["spec"]["pp_ct_mul_ctrl"]["mutants"]), 3)

    def test_missing_mutant_refutation_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake = pathlib.Path(td)
            copy_specs(fake, lambda txt: txt.replace("mutant3_msb_branch_leaks_timing", "removed_mutant"))
            rep = asd.verify_arena2_spec_digest(fake)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("M3 refutation" in e for e in rep["errors"]), rep["errors"])

    def test_diamond_violation_import_os_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake = pathlib.Path(td)
            copy_specs(fake, lambda txt: "import PhysProofOS.SuperoptChaChaPoly\n" + txt)
            rep = asd.verify_arena2_spec_digest(fake)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("4-package diamond" in e for e in rep["errors"]), rep["errors"])

    def test_poly1305_proof_entry_untouched(self) -> None:
        poly_entries = [p for p in ep.SYSTEM_PROOFS if p["key"] == "leanos_superopt_poly1305"]
        self.assertEqual(len(poly_entries), 1)
        self.assertEqual(
            poly_entries[0]["decl"],
            "PhysProofOS.SuperoptChaChaPoly.superopt_poly1305_headline_bundle",
        )


if __name__ == "__main__":
    unittest.main()
