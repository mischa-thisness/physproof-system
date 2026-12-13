#!/usr/bin/env python3
"""Unit tests for fail-closed mutant classification in silicon/scripts/soc_loop.py."""
from __future__ import annotations

import pathlib
import sys
import unittest

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import soc_loop as sl  # noqa: E402


class MutantClassificationTests(unittest.TestCase):
    def test_real_unsolved_goals_and_decide_kills_accepted(self) -> None:
        killed1, st1, _ = sl.classify_mutant_result(
            1, "PhysProofSoC/Mutants/Mutant01.lean:28:61: error: unsolved goals\n|- false = true"
        )
        self.assertTrue(killed1)
        self.assertEqual(st1, "killed_proof_rejected")

        killed2, st2, _ = sl.classify_mutant_result(
            1, "PhysProofSoC/Mutants/Mutant10.lean:20:2: error: Tactic `decide` proved that the proposition"
        )
        self.assertTrue(killed2)
        self.assertEqual(st2, "killed_proof_rejected")

    def test_survived_rc0_rejected(self) -> None:
        killed, st, _ = sl.classify_mutant_result(0, "")
        self.assertFalse(killed)
        self.assertEqual(st, "survived")

    def test_timeout_rc124_fails_closed(self) -> None:
        killed, st, _ = sl.classify_mutant_result(
            124, "TIMEOUT after 300s: lake env lean Mutant01.lean"
        )
        self.assertFalse(killed)
        self.assertEqual(st, "error_timeout")

    def test_syntax_and_missing_import_fail_closed(self) -> None:
        for out in (
            "Mutant01.lean:1:0: error: unknown module prefix 'PhysProofSoC'",
            "Mutant01.lean:1:0: error: bad import 'PhysProofSoC.RtlIr'",
            "Mutant01.lean:12:4: error: unexpected token 'def'; expected 'by'",
            "Mutant01.lean:18:10: error: unknown identifier 'brokenName'",
        ):
            with self.subTest(out=out):
                killed, st, _ = sl.classify_mutant_result(1, out)
                self.assertFalse(killed)
                self.assertEqual(st, "error_infra_or_syntax")

    def test_unrecognized_exit_code_fails_closed(self) -> None:
        killed, st, _ = sl.classify_mutant_result(137, "Killed (OOM)")
        self.assertFalse(killed)
        self.assertEqual(st, "error_unrecognized_failure")


if __name__ == "__main__":
    unittest.main()
