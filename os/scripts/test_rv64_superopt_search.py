#!/usr/bin/env python3
"""Unit & regression tests for the deterministic offline RV64IM superoptimizer."""

from __future__ import annotations

import pathlib
import struct
import sys
import unittest

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
OS_DIR = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

import rv64_superopt_search as sopt  # noqa: E402


class TestRv64SuperoptSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rustc_words = sopt.parse_rustc_words()
        cls.results = sopt.run_all_targets()

    def test_parses_live_rustc_words(self) -> None:
        self.assertEqual(len(self.rustc_words["rv64_encode_pmp_napot_4k_words"]), 6)
        self.assertEqual(len(self.rustc_words["rv64_syscall_authorized_words"]), 12)
        self.assertEqual(len(self.rustc_words["rv64_syscall_required_cap_words"]), 9)
        self.assertEqual(len(self.rustc_words["rv64_sv39_pte_is_valid_leaf_words"]), 12)
        self.assertEqual(len(self.rustc_words["rv64_stage1_pmpcfg0_is_wx_locked_words"]), 25)

    def test_all_five_targets_strictly_compressed_ct_and_abi_safe(self) -> None:
        expected_lens = {
            "encode_pmp_napot_4k": (6, 5),
            "syscall_authorized": (12, 5),
            "syscall_required_cap": (9, 7),
            "sv39_pte_is_valid_leaf": (12, 6),
            "stage1_pmpcfg0_is_wx_locked": (25, 12),
        }
        for name, (r_len, o_len) in expected_lens.items():
            res = self.results[name]
            self.assertEqual(len(res.rustc_words), r_len)
            self.assertEqual(len(res.opt_words), o_len)
            self.assertLess(len(res.opt_words), len(res.rustc_words))
            self.assertTrue(res.opt_ct_ok, f"{name} must pass ConstTime")
            self.assertTrue(res.opt_abi_ok, f"{name} must pass C-ABI frame check")
            self.assertTrue(res.opt_branchless, f"{name} must be branchless")
            self.assertGreater(res.candidates_tested, 0)
            self.assertGreater(res.verified_vectors, 500)

    def test_ct_checker_rejects_branchy_rustc_sv39_and_accepts_superopt(self) -> None:
        self.assertFalse(self.results["sv39_pte_is_valid_leaf"].rustc_ct_ok)
        self.assertTrue(self.results["sv39_pte_is_valid_leaf"].opt_ct_ok)

    def test_abi_frame_checker_rejects_callee_saved_clobber_and_stores(self) -> None:
        clobber_s0 = [sopt.enc_addi(8, 10, 1), sopt.RET_WORD]
        clobber_s1 = [sopt.enc_addi(9, 10, 1), sopt.RET_WORD]
        clobber_sp = [sopt.enc_addi(2, 2, -16), sopt.RET_WORD]
        mem_store = [sopt.enc_sb(10, 11, 0), sopt.RET_WORD]
        missing_ret = [sopt.enc_addi(10, 10, 1)]
        self.assertFalse(sopt.check_leaf_abi_frame(clobber_s0))
        self.assertFalse(sopt.check_leaf_abi_frame(clobber_s1))
        self.assertFalse(sopt.check_leaf_abi_frame(clobber_sp))
        self.assertFalse(sopt.check_leaf_abi_frame(mem_store))
        self.assertFalse(sopt.check_leaf_abi_frame(missing_ret))

    def test_committed_superopt_certs_matches_deterministic_generator(self) -> None:
        emitted = sopt.emit_lean_certificates(self.results)
        committed = (OS_DIR / "PhysProofOS" / "SuperoptCerts.lean").read_text(encoding="utf-8")
        self.assertEqual(committed, emitted)

    def test_qemu_selftest_harness_passes_and_catches_faulty_mutant(self) -> None:
        words = sopt.build_qemu_selftest_words(self.results)
        ok, uart, cyc = sopt.emulate_qemu_harness(words)
        self.assertTrue(ok)
        self.assertEqual(uart, "SOPT_OK\n")
        self.assertGreater(cyc, 500)

        # Verify ELF64 magic & RISC-V e_machine (243)
        raw = b"".join(struct.pack("<I", w & sopt.MASK32) for w in words)
        elf = sopt.wrap_elf64_riscv(raw, flags=5, memsz=max(0x4000, len(raw)))
        self.assertEqual(elf[:4], b"\x7fELF")
        self.assertEqual(struct.unpack_from("<H", elf, 18)[0], 243)

        # Inject a broken candidate into syscall_authorized -> harness MUST print SOPT_FAIL\n
        broken = dict(self.results)
        bad_auth = list(self.results["syscall_authorized"].opt_words)
        bad_auth[1] = sopt.enc_addi(12, 0, 1)  # drop sltiu bounds check -> sid=65 fails!
        broken["syscall_authorized"] = sopt.SynthResult(
            **{**self.results["syscall_authorized"].__dict__, "opt_words": bad_auth}
        )
        bad_words = sopt.build_qemu_selftest_words(broken)
        ok_bad, uart_bad, _ = sopt.emulate_qemu_harness(bad_words)
        self.assertTrue(ok_bad)
        self.assertEqual(uart_bad, "SOPT_FAIL\n")

    def test_qemu_selftest_harness_catches_callee_saved_clobber(self) -> None:
        broken = dict(self.results)
        bad_napot = [sopt.enc_addi(9, 10, 1)] + list(self.results["encode_pmp_napot_4k"].opt_words)
        broken["encode_pmp_napot_4k"] = sopt.SynthResult(
            **{**self.results["encode_pmp_napot_4k"].__dict__, "opt_words": bad_napot}
        )
        bad_words = sopt.build_qemu_selftest_words(broken)
        ok_bad, uart_bad, _ = sopt.emulate_qemu_harness(bad_words)
        self.assertTrue(ok_bad)
        self.assertEqual(uart_bad, "SOPT_FAIL\n")


if __name__ == "__main__":
    unittest.main()
