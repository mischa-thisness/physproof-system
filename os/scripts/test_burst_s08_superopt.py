#!/usr/bin/env python3
"""Tests for the search scripts and the spec digest: constants, checkers, axiom report and ledger."""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import arena2_spec_digest as asd  # noqa: E402
import rv64_cegis_superopt as cegis  # noqa: E402
import rv64_superopt_search as sopt  # noqa: E402

RET = sopt.RET_WORD


class SpecDigestTests(unittest.TestCase):
    def test_every_constant_is_compared(self) -> None:
        changes = {
            "its_mac61": {"modulus_expr": "2^31 - 1", "modulus_int": 7, "hw_mask_hex": "0x1"},
            "mlkem_768": {"q": 3331, "qinv": 3328, "barrett_v": 1, "barrett_r_hex": "0x01000000"},
            "pp_ct_mul_ctrl": {
                "module_name": "other",
                "fixed_latency_cycles": 3,
                "isolated_wasm_decl": "PhysProofSoC.CtMulMutantArena.other",
                "max_isolated_raw_bytes": 0,
                "warn_isolated_raw_bytes": 0,
            },
        }
        self.assertTrue(asd.verify_arena2_spec_digest()["ok"])
        for part, values in changes.items():
            for key, value in values.items():
                with self.subTest(key), mock.patch.dict(asd.SPEC_CONSTANTS[part], {key: value}):
                    self.assertFalse(asd.verify_arena2_spec_digest()["ok"])

    def test_report_says_whether_physproof_was_checked(self) -> None:
        self.assertIs(asd.verify_arena2_spec_digest()["physproof_checked"], False)
        with tempfile.TemporaryDirectory() as td:
            rep = asd.verify_arena2_spec_digest(physproof_root=pathlib.Path(td))
        self.assertIs(rep["physproof_checked"], True)
        self.assertFalse(rep["ok"])


class CheckerTests(unittest.TestCase):
    """The expected answers follow `checkBlockCt` in ConstTime.lean and `checkLeafAbiFrame` in SuperoptEquiv.lean."""

    def test_block_checker(self) -> None:
        nop = sopt.enc_addi(0, 0, 0)
        store, branch = sopt.enc_sb(11, 10, 0), sopt.enc_beq(11, 0, 4)  # a1 is the address and the condition
        divu = sopt.enc_r(0x33, 12, 5, 11, 11, 0x01)
        for word in (store, branch, divu):
            with self.subTest(hex(word)):
                self.assertTrue(sopt.check_block_ct_ok([nop, word], [10]))
                self.assertFalse(sopt.check_block_ct_ok([nop, word], [11]))
                self.assertFalse(sopt.check_block_ct_ok([word, RET], [10]))
        self.assertFalse(sopt.check_block_ct_ok([RET, RET], [10]))
        self.assertTrue(sopt.check_block_ct_ok([nop, sopt.enc_jal(0, 8)], [10]))

    def test_frame_checker_accepts_only_branches_inside_the_program(self) -> None:
        self.assertTrue(sopt.check_leaf_abi_frame([sopt.enc_beq(10, 0, 4), RET]))
        for off in (-4, 2, 8):
            with self.subTest(off):
                self.assertFalse(sopt.check_leaf_abi_frame([sopt.enc_beq(10, 0, off), RET]))


class SearchTests(unittest.TestCase):
    def test_no_candidate_is_generated_twice(self) -> None:
        spec = mock.Mock()
        spec.name = "syscall_required_cap"
        programs = [tuple(p) for p in sopt.gen_candidates_for_target(spec, [])]
        self.assertEqual(len(programs), len(set(programs)))

    def test_load_imm64_at_the_lui_boundary(self) -> None:
        for high in (0, 1, 0x7FFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF):
            for low in (0, 0x7FF, 0x800, 0x7FFFF7FF, 0x7FFFF800, 0x7FFFFFFF, 0x80000000, 0x800007FF, 0xFFFFF800, 0xFFFFFFFF):
                val = high << 32 | low
                with self.subTest(hex(val)):
                    ok, regs, _ = sopt.emulate_leaf(sopt.load_imm64(10, val) + [RET], {})
                    self.assertTrue(ok)
                    self.assertEqual(regs[10], val)


class AxiomReportTests(unittest.TestCase):
    def test_wrapped_lists_and_missing_theorems(self) -> None:
        good = "'N.a' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'N.b' does not depend on any axioms\n"
        sopt.check_axiom_report(good, ["N.a", "N.b"])
        with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms in N\.a: \['N\.evil'\]"):
            sopt.check_axiom_report(good.replace("Quot.sound", "N.evil"), ["N.a", "N.b"])
        with self.assertRaisesRegex(RuntimeError, r"No `#print axioms` result for N\.c"):
            sopt.check_axiom_report(good, ["N.a", "N.b", "N.c"])


class LedgerTests(unittest.TestCase):
    def test_attempts_name_no_model(self) -> None:
        results = cegis.run_all_cegis_targets(backend="python")
        with tempfile.TemporaryDirectory() as td:
            path = pathlib.Path(td) / "sim.json"
            cegis.emit_cegis_system_sim_ledger(results, path)
            doc = json.loads(path.read_text(encoding="utf-8"))
        attempts = [a for p in doc["problems"] for a in p["attempts"]]
        self.assertTrue(attempts)
        for attempt in attempts:
            self.assertIsNone(attempt["policy_model"])
            self.assertEqual(attempt["candidate_source"], "fixed candidate list")


if __name__ == "__main__":
    unittest.main()
