#!/usr/bin/env python3
"""Tests for `rv64_cegis_superopt.py`: candidate selection, emitted Lean file and test ROM."""

from __future__ import annotations

import dataclasses
import pathlib
import struct
import sys
import unittest
from unittest import mock

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
OS_DIR = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import rv64_cegis_superopt as cegis  # noqa: E402
import rv64_superopt_search as sopt  # noqa: E402


class _FakeSymBv:
    """Minimal concrete-backed stand-in for `z3.BitVec` to unit-test Z3 symbolic lowering."""

    def __init__(self, val: int, bits: int = 64) -> None:
        self.bits = bits
        self.val = val & ((1 << bits) - 1)

    def _other(self, o: object) -> int:
        return o.val if isinstance(o, _FakeSymBv) else int(o)  # type: ignore[arg-type]

    def __add__(self, o: object) -> "_FakeSymBv":
        return _FakeSymBv(self.val + self._other(o), self.bits)

    def __sub__(self, o: object) -> "_FakeSymBv":
        return _FakeSymBv(self.val - self._other(o), self.bits)

    def __mul__(self, o: object) -> "_FakeSymBv":
        return _FakeSymBv(self.val * self._other(o), self.bits)

    def __and__(self, o: object) -> "_FakeSymBv":
        return _FakeSymBv(self.val & self._other(o), self.bits)

    def __or__(self, o: object) -> "_FakeSymBv":
        return _FakeSymBv(self.val | self._other(o), self.bits)

    def __xor__(self, o: object) -> "_FakeSymBv":
        return _FakeSymBv(self.val ^ self._other(o), self.bits)

    def __lshift__(self, o: object) -> "_FakeSymBv":
        return _FakeSymBv(self.val << self._other(o), self.bits)

    def __rshift__(self, o: object) -> "_FakeSymBv":
        s = self.val - (1 << self.bits) if self.val & (1 << (self.bits - 1)) else self.val
        return _FakeSymBv(s >> self._other(o), self.bits)

    def __lt__(self, o: object) -> bool:
        a = self.val - (1 << self.bits) if self.val & (1 << (self.bits - 1)) else self.val
        ov = self._other(o)
        b = ov - (1 << self.bits) if ov & (1 << (self.bits - 1)) else ov
        return a < b


class _FakeZ3Module:
    @staticmethod
    def BitVecVal(v: int, bits: int) -> _FakeSymBv:
        return _FakeSymBv(v, bits)

    @staticmethod
    def LShR(a: _FakeSymBv, sh: object) -> _FakeSymBv:
        n = sh.val if isinstance(sh, _FakeSymBv) else int(sh)  # type: ignore[arg-type]
        return _FakeSymBv(a.val >> n, a.bits)

    @staticmethod
    def ULT(a: _FakeSymBv, b: _FakeSymBv) -> bool:
        return a.val < b.val

    @staticmethod
    def If(cond: bool, t: _FakeSymBv, f: _FakeSymBv) -> _FakeSymBv:
        return t if cond else f

    @staticmethod
    def ZeroExt(extra: int, a: _FakeSymBv) -> _FakeSymBv:
        return _FakeSymBv(a.val, a.bits + extra)

    @staticmethod
    def Extract(hi: int, lo: int, a: _FakeSymBv) -> _FakeSymBv:
        w = hi - lo + 1
        return _FakeSymBv((a.val >> lo) & ((1 << w) - 1), w)


class TestRv64CegisSuperopt(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.specs = {s.name: s for s in cegis.build_crypto_target_specs()}
        cls.results = cegis.run_all_cegis_targets(backend="python")

    def test_parses_live_rustc_wc_mac_block_words(self) -> None:
        rustc_map = sopt.parse_rustc_words(cegis.RUSTC_CRYPTO_LEAN)
        self.assertEqual(len(rustc_map["rv64_wc_mac_block_words"]), 48)
        self.assertEqual(self.specs["wc_mac_block_p61"].baseline_words, rustc_map["rv64_wc_mac_block_words"])

    def test_extended_rv64im_encoders_and_simulator(self) -> None:
        self.assertEqual(sopt.decode_rv64(cegis.enc_mul(14, 10, 12)), ("mul", 14, 10, 12))
        self.assertEqual(sopt.decode_rv64(cegis.enc_mulhu(15, 10, 12)), ("mulhu", 15, 10, 12))
        self.assertEqual(sopt.decode_rv64(cegis.enc_slti(10, 10, 1)), ("slti", 10, 10, 1))
        self.assertEqual(sopt.decode_rv64(cegis.enc_slt(10, 11, 12)), ("slt", 10, 11, 12))
        self.assertEqual(sopt.decode_rv64(cegis.enc_srai(10, 10, 63)), ("srai", 10, 10, 63))
        self.assertEqual(sopt.decode_rv64(cegis.enc_sra(10, 11, 12)), ("sra", 10, 11, 12))
        self.assertEqual(sopt.decode_rv64(cegis.enc_bltu(10, 11, 12)), ("bltu", 10, 11, 12))
        self.assertEqual(sopt.decode_rv64(cegis.enc_bgeu(10, 11, -8)), ("bgeu", 10, 11, -8))

        # Exact 128-bit high product via mulhu
        prog = [cegis.enc_mulhu(10, 10, 11), sopt.RET_WORD]
        ok, regs, _ = sopt.emulate_leaf(prog, {10: 1 << 32, 11: 1 << 32})
        self.assertTrue(ok)
        self.assertEqual(regs[10], 1)
        ok2, regs2, _ = sopt.emulate_leaf(prog, {10: sopt.MASK64, 11: sopt.MASK64})
        self.assertTrue(ok2)
        self.assertEqual(regs2[10], sopt.MASK64 - 1)

        # Verify load_imm64_exact handles 32-bit lui sign-extension boundary 0x7FFFF800..0x7FFFFFFF & 64-bit constants
        for val in (
            0, 1, 2047, 2048, 0x7FFFF7FF, 0x7FFFF800, 0x7FFFFFFF, 0x80000000,
            (1 << 32) + 2, cegis.P61 - 1, cegis.P61, 1 << 63, sopt.MASK64 - 8, sopt.MASK64,
        ):
            ok_i, r_i, _ = sopt.emulate_leaf(cegis.load_imm64_exact(10, val) + [sopt.RET_WORD], {})
            self.assertTrue(ok_i)
            self.assertEqual(r_i[10], val, f"load_imm64_exact failed on {hex(val)}")

    def test_all_seven_targets_are_shorter_and_reject_wrong_candidates_first(self) -> None:
        expected = {
            "wc_mac_block_p61": (48, 14, 3),
            "p61_mul": (17, 9, 3),
            "p61_mod_reduce": (10, 9, 2),
            "p61_add_mod": (8, 7, 3),
            "ct_select64": (7, 6, 2),
            "ct_eq64": (5, 3, 3),
            "ct_is_zero64": (5, 2, 3),
        }
        tot_b = 0
        tot_o = 0
        for name, (b_len, o_len, min_iters) in expected.items():
            res = self.results[name]
            tot_b += len(res.baseline_words)
            tot_o += len(res.opt_words)
            self.assertEqual(len(res.baseline_words), b_len)
            self.assertEqual(len(res.opt_words), o_len)
            self.assertLess(len(res.opt_words), len(res.baseline_words))
            self.assertGreaterEqual(res.iterations, min_iters, f"{name} must reject wrong candidates first")
            self.assertEqual(len(res.cegis_trace), res.iterations)
            self.assertTrue(res.cegis_trace[-1].verified)
            for prev in res.cegis_trace[:-1]:
                self.assertFalse(prev.verified)
                self.assertIsNotNone(prev.counterexample)
            self.assertTrue(res.opt_ct_ok)
            self.assertTrue(res.opt_abi_ok)
            self.assertTrue(res.opt_branchless)
            self.assertGreater(res.verified_vectors, 1000)

        self.assertEqual(tot_b, 100)
        self.assertEqual(tot_o, 50)

    def test_near_misses_of_the_shifted_product_kernels_are_rejected(self) -> None:
        # wc_mac_block_p61 without the `+ 1` in the quotient estimate leaves a sum of P61 unreduced.
        res = self.results["wc_mac_block_p61"]
        self.assertEqual([it.candidate_len for it in res.cegis_trace], [3, 13, 14])
        cex = res.cegis_trace[1].counterexample
        assert cex is not None
        self.assertEqual((cex[10] * cex[12] + cex[11]) % cegis.P61, 0)
        self.assertNotEqual(cex[11], 0)
        # p61_mul without the carry of the fold is wrong by one when the two halves overflow 2^61.
        res = self.results["p61_mul"]
        self.assertEqual([it.candidate_len for it in res.cegis_trace], [2, 7, 9])
        cex = res.cegis_trace[1].counterexample
        assert cex is not None
        prod = cex[10] * cex[11]
        self.assertGreaterEqual((prod & cegis.P61) + (prod >> 61), 1 << 61)

    def test_shifted_product_kernels_need_canonical_inputs(self) -> None:
        """The proved precondition is `< P61` for every operand, and `p61_mul` needs it: it returns P61
        itself for P61 * 1, and from 2^61 on the first shift loses bits. (The 13-instruction program it
        replaced agrees with it on all operands up to P61.)"""
        run = lambda words, regs: sopt.emulate_leaf(words, regs)[1][10]
        mul = self.results["p61_mul"].opt_words
        self.assertEqual(run(mul, {10: cegis.P61, 11: 1}), cegis.P61)
        self.assertNotEqual(run(mul, {10: 1 << 61, 11: 1}), 1)
        # The reference routine ends in a conditional subtraction and gives 0 there.
        self.assertEqual(run(cegis.ref_p61_mul_words(), {10: cegis.P61, 11: 1}), 0)

    def test_cegis_ct_upgrades_on_branchy_baselines(self) -> None:
        self.assertFalse(self.results["ct_eq64"].baseline_ct_ok)
        self.assertTrue(self.results["ct_eq64"].opt_ct_ok)
        self.assertFalse(self.results["ct_is_zero64"].baseline_ct_ok)
        self.assertTrue(self.results["ct_is_zero64"].opt_ct_ok)
        # ct_is_zero64: the trace goes past both `xori 1` (cex=2) and signed `slti 1` (cex=2^63)!
        z_res = self.results["ct_is_zero64"]
        cexs = [it.counterexample[10] for it in z_res.cegis_trace[:-1] if it.counterexample is not None]
        self.assertIn(2, cexs)
        self.assertIn(1 << 63, cexs)

    def test_backend_detection_and_determinism(self) -> None:
        self.assertEqual(cegis.resolve_backend("python"), "python")
        if cegis.HAS_Z3:
            self.assertEqual(cegis.resolve_backend("auto"), "z3")
            self.assertEqual(cegis.resolve_backend("z3"), "z3")
        else:
            self.assertEqual(cegis.resolve_backend("auto"), "python")
            with self.assertRaises(RuntimeError):
                cegis.resolve_backend("z3")

        # The Python backend gives the same result on every run
        r2 = cegis.run_all_cegis_targets(backend="python")
        for name, r1 in self.results.items():
            self.assertEqual(r1.opt_words, r2[name].opt_words)
            self.assertEqual(r1.witness_history, r2[name].witness_history)
            self.assertEqual(r1.iterations, r2[name].iterations)

    def test_z3_gives_up_after_a_time_and_the_result_says_who_checked(self) -> None:
        # z3 does not finish the queries with a 64-bit product. A stand-in that never answers unless it
        # has a time limit, and accepts everything for the kernels without a product.
        class Solver:
            timeout: "int | None" = None

            def set(self, key: str, value: int) -> None:
                self.timeout = value if key == "timeout" else None

            def add(self, query: str) -> None:
                self.hard = query == "with a product"

            def check(self) -> str:
                if self.hard and not self.timeout:
                    raise AssertionError("z3 would run without a time limit")
                return "unknown" if self.hard else "unsat"

        class Expr(str):
            def __ne__(self, other: object) -> str:  # type: ignore[override]
                return str(self)

        def expression(_z3: object, words: "list[int]", _regs: object) -> Expr:
            ops = {sopt.decode_rv64(w)[0] for w in words}
            return Expr("with a product" if ops & {"mul", "mulhu"} else "easy")

        fake = mock.Mock(Solver=Solver, sat="sat", unsat="unsat", BitVec=lambda name, bits: name)
        with mock.patch.multiple(cegis, create=True, z3=fake, HAS_Z3=True, z3_eval_rv64_straight_leaf=expression):
            for name, by in (("p61_mul", "python"), ("ct_eq64", "z3")):
                spec = dataclasses.replace(self.specs[name], z3_precond=lambda _z, _r: [], z3_spec_expr=lambda _z, _r: Expr())
                words = self.results[name].opt_words
                verdict = cegis.verify_candidate(spec, words, "z3")
                self.assertTrue(verdict.ok)
                self.assertEqual(verdict.backend, by)
                with mock.patch.object(cegis, "gen_cegis_candidates", return_value=[words]):
                    self.assertEqual(cegis.cegis_synthesize_target(spec, backend="z3").backend, by)

    def test_z3_symbolic_leaf_evaluator_matches_emulator_on_all_winners(self) -> None:
        fake_z3 = _FakeZ3Module()
        for name, res in self.results.items():
            spec = self.specs[name]
            for vec in spec.boundary_probes()[:12]:
                sym_in = {r: _FakeSymBv(v, 64) for r, v in vec.items()}
                sym_out = cegis.z3_eval_rv64_straight_leaf(fake_z3, res.opt_words, sym_in)
                ok, regs, _ = sopt.emulate_leaf(res.opt_words, vec)
                self.assertTrue(ok)
                self.assertEqual(sym_out.val, regs[10], f"Z3 symbolic evaluator mismatch on {name} vec={vec}")

    def test_verifier_rejects_all_four_negative_control_mutants(self) -> None:
        # 1. wc_mac_block zero-if-P61 mutant (17 insns) -> boundary counterexample
        mut_mac = cegis.mut_wc_mac_zero_if_p61_words()
        vr1 = cegis.verify_candidate_python(self.specs["wc_mac_block_p61"], mut_mac)
        self.assertFalse(vr1.ok)
        # t = (s & P61) + (s >>> 61) = 2^61, which should give 1
        self.assertEqual(vr1.counterexample, {10: (1 << 32) + 2, 11: cegis.P61 - 1, 12: (1 << 31) - 1})

        # 2. p61_mod_reduce dropped +1 bias -> boundary counterexample at P61
        mut_mod = list(self.results["p61_mod_reduce"].opt_words)
        mut_mod[2] = sopt.enc_addi(11, 11, 0)
        vr2 = cegis.verify_candidate_python(self.specs["p61_mod_reduce"], mut_mod)
        self.assertFalse(vr2.ok)
        self.assertIsNotNone(vr2.counterexample)

        # 3. ct_select64 callee-saved s0 clobber -> ABI violation
        mut_sel = [sopt.enc_addi(8, 8, 1)] + list(self.results["ct_select64"].opt_words)
        vr3 = cegis.verify_candidate_python(self.specs["ct_select64"], mut_sel)
        self.assertFalse(vr3.ok)
        self.assertEqual(vr3.reason, "ct_or_abi_violation")

        # 4. ct_eq64 secret branch -> CT violation
        vr4 = cegis.verify_candidate_python(self.specs["ct_eq64"], cegis.ref_ct_eq64_words())
        self.assertFalse(vr4.ok)
        self.assertEqual(vr4.reason, "ct_or_abi_violation")

    def test_committed_superopt_crypto_certs_matches_deterministic_generator(self) -> None:
        emitted = cegis.emit_lean_crypto_certificates(self.results)
        committed = (OS_DIR / "PhysProofOS" / "SuperoptCryptoCerts.lean").read_text(encoding="utf-8")
        self.assertEqual(committed.replace("\r\n", "\n"), emitted.replace("\r\n", "\n"))

    def test_qemu_crypto_rom_passes_and_catches_faulty_mutants(self) -> None:
        words = cegis.build_crypto_qemu_selftest_words(self.results)
        raw = b"".join(struct.pack("<I", w & sopt.MASK32) for w in words)

        # Verify committed binary artifact matches generator byte-for-byte
        bin_path = OS_DIR / "build" / "boot_superopt_crypto_certs.bin"
        self.assertTrue(bin_path.is_file(), f"Missing committed ROM artifact: {bin_path}")
        self.assertEqual(bin_path.read_bytes(), raw)

        # Verify local RV64IM emulation prints CEGIS_OK
        ok, uart, cyc = cegis.emulate_crypto_qemu_harness(words)
        self.assertTrue(ok)
        self.assertEqual(uart, "CEGIS_OK\n")
        self.assertGreater(cyc, 1000)

        # Verify ELF64 wrapper header
        elf = sopt.wrap_elf64_riscv(raw, flags=5, memsz=max(0x4000, len(raw)))
        self.assertEqual(elf[:4], b"\x7fELF")
        self.assertEqual(struct.unpack_from("<H", elf, 18)[0], 243)

        # Inject subtle wc_mac_block t=2^61 mutant -> harness MUST print CEGIS_FAIL\n
        broken = dict(self.results)
        bad_mac = cegis.mut_wc_mac_zero_if_p61_words()
        broken["wc_mac_block_p61"] = cegis.CegisResult(
            **{**self.results["wc_mac_block_p61"].__dict__, "opt_words": bad_mac}
        )
        ok_bad, uart_bad, _ = cegis.emulate_crypto_qemu_harness(cegis.build_crypto_qemu_selftest_words(broken))
        self.assertTrue(ok_bad)
        self.assertEqual(uart_bad, "CEGIS_FAIL\n")

        # Inject callee-saved s0 clobber into ct_select64 -> harness MUST print CEGIS_FAIL\n
        broken2 = dict(self.results)
        bad_sel = [sopt.enc_addi(8, 8, 1)] + list(self.results["ct_select64"].opt_words)
        broken2["ct_select64"] = cegis.CegisResult(
            **{**self.results["ct_select64"].__dict__, "opt_words": bad_sel}
        )
        ok_bad2, uart_bad2, _ = cegis.emulate_crypto_qemu_harness(cegis.build_crypto_qemu_selftest_words(broken2))
        self.assertTrue(ok_bad2)
        self.assertEqual(uart_bad2, "CEGIS_FAIL\n")


if __name__ == "__main__":
    unittest.main()
