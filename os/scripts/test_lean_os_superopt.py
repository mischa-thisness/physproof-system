#!/usr/bin/env python3
"""Security, injection, env-stripping, scrubbing, verdict and QEMU-status tests for lean_os_superopt.py."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import lean_os_superopt as mod  # noqa: E402


class LeanOsSuperoptSecurityTests(unittest.TestCase):
    def test_no_false_bv_decide_labels(self) -> None:
        src = (SCRIPTS_DIR / "lean_os_superopt.py").read_text(encoding="utf-8")
        self.assertNotIn('"Lean 4 bv_decide"', src)
        self.assertNotIn("Aeneas + bv_decide", src)
        self.assertEqual(mod.VERIFICATION_MODEL_LABEL, "Lean 4 kernel (concrete ROM probe)")
        self.assertEqual(mod.VERIFICATION_SCOPE, "concrete_single_trace")

    def test_rejects_raw_lean_code_injection_and_invalid_words(self) -> None:
        with self.assertRaises(ValueError):
            mod.validate_rv64_words("#eval IO.println \"pwn\"")
        with self.assertRaises(ValueError):
            mod.validate_rv64_words([])
        with self.assertRaises(ValueError):
            mod.validate_rv64_words([True])
        with self.assertRaises(ValueError):
            mod.validate_rv64_words([-1])
        with self.assertRaises(ValueError):
            mod.validate_rv64_words([0x1_0000_0000])
        # Compressed 16-bit RV64C instruction (bits [1:0] != 0b11)
        with self.assertRaises(ValueError):
            mod.validate_rv64_words([0x00000001])
        with self.assertRaises(ValueError):
            mod.validate_candidate_name("bad; #eval 1")
        self.assertEqual(mod.validate_rv64_words([0x00000013, 0x00008067]), [0x00000013, 0x00008067])

    def test_sanitized_subprocess_env_strips_tokens_and_secrets(self) -> None:
        dirty = {
            "PATH": "/usr/bin",
            "HOME": "/tmp/home",
            "PHYSPROOF_SYNC_TOKEN": "tok_sync_1234567890",
            "PHYSPROOF_LIVE_TOKEN": "tok_live_1234567890",
            "PHYSPROOF_SYNC_URL": "https://physproof.thisness.us",
            "SYNC_TOKEN": "raw_sync",
            "GH_TOKEN": "ghp_abcdefghij123456",
            "AWS_SECRET_ACCESS_KEY": "secret",
            "OP_SERVICE_ACCOUNT_TOKEN": "ops_1234567890",
            "LEAN_PATH": "/opt/lean",
        }
        clean = mod.sanitized_subprocess_env(dirty)
        self.assertEqual(clean, {"PATH": "/usr/bin", "HOME": "/tmp/home", "LEAN_PATH": "/opt/lean"})

    def test_scrub_redacts_paths_tokens_emails_and_private_ips(self) -> None:
        sample = (
            r"C:\Users\Alice\proj /Users/alice/x /home/bob/y "
            "Authorization: Bearer abc.def_123-456 "
            "ghp_AbCdEfGhIjKlMnOpQrStUv "
            "alice@example.com 10.42.0.20 192.168.4.53 100.124.145.43"
        )
        scrubbed = mod.scrub(sample)
        self.assertNotIn("Alice", scrubbed)
        self.assertNotIn("alice", scrubbed)
        self.assertNotIn("bob", scrubbed)
        self.assertNotIn("abc.def_123-456", scrubbed)
        self.assertNotIn("ghp_AbCdEfGhIjKlMnOpQrStUv", scrubbed)
        self.assertNotIn("example.com", scrubbed)
        self.assertNotIn("10.42.0.20", scrubbed)
        self.assertNotIn("192.168.4.53", scrubbed)
        self.assertNotIn("100.124.145.43", scrubbed)

    def test_parse_print_axioms_blocks_sorry_and_of_reduce_bool(self) -> None:
        good_out = (
            "'PhysProofOS.BootProof.superopt_boots_ok' depends on axioms: [propext, Quot.sound]\n"
            "'PhysProofISA.ItsCrypto.p61_prime' does not depend on any axioms\n"
        )
        parsed, errs = mod.parse_print_axioms_output(
            good_out,
            ["PhysProofOS.BootProof.superopt_boots_ok", "PhysProofISA.ItsCrypto.p61_prime"],
        )
        self.assertEqual(errs, [])
        self.assertEqual(parsed["PhysProofOS.BootProof.superopt_boots_ok"], ["propext", "Quot.sound"])
        self.assertEqual(parsed["PhysProofISA.ItsCrypto.p61_prime"], [])

        sorry_out = "'PhysProofOS.BootProof.superopt_boots_ok' depends on axioms: [propext, sorryAx]\n"
        _, errs_sorry = mod.parse_print_axioms_output(sorry_out, ["PhysProofOS.BootProof.superopt_boots_ok"])
        self.assertTrue(any("sorryAx" in e for e in errs_sorry))

        reduce_out = "'PhysProofOS.BootProof.superopt_boots_ok' depends on axioms: [Lean.ofReduceBool, propext]\n"
        _, errs_red = mod.parse_print_axioms_output(reduce_out, ["PhysProofOS.BootProof.superopt_boots_ok"])
        self.assertTrue(any("Lean.ofReduceBool" in e for e in errs_red))

    def test_verify_candidate_lean_uses_sanitized_env(self) -> None:
        fake = mock.MagicMock(returncode=0, stdout="'cand_equiv' does not depend on any axioms\n")
        with mock.patch.dict("os.environ", {"PHYSPROOF_SYNC_TOKEN": "supersecret"}, clear=False):
            with mock.patch.object(mod.subprocess, "run", return_value=fake) as mrun:
                result = mod.verify_candidate_lean("test_ok", [0x00000013], mode="boot")
                self.assertEqual(result.verdict, mod.PROVED)
                passed_env = mrun.call_args.kwargs["env"]
                self.assertNotIn("PHYSPROOF_SYNC_TOKEN", passed_env)


# Output of Lean 4.37.0 for the Phase-1 probes (`lake env lean`, paths shortened).
LEAN_PROVED = "'cand_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
LEAN_REFUTED = "'cand_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
LEAN_DECIDED_FALSE = (
    ".lake/_cand_x.lean:7:73: error: Tactic `decide` proved that the proposition\n"
    "  observe (run candRom 20 { }) = expectedBootObs\n"
    "is false\n"
    "'cand_equiv' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]\n"
)
LEAN_UNKNOWN_IDENTIFIER = (
    ".lake/_cand_x.lean:7:61: error(lean.unknownIdentifier): Unknown identifier `noSuchContract`\n"
    "'cand_equiv' depends on axioms: [sorryAx]\n"
)
LEAN_FREE_VARIABLES = (
    ".lake/_cand_x.lean:4:74: error: Expected type must not contain free variables\n"
    "  observe (run candRomX 20 { }) = expectedBootObs\n\n"
    "Hint: Use the `+revert` option to automatically clean up and revert free variables\n"
)


class ProbeClassificationTests(unittest.TestCase):
    def test_success_establishes_the_expected_verdict(self) -> None:
        self.assertEqual(mod.classify_probe(0, LEAN_PROVED, "cand_equiv", mod.PROVED)[0], mod.PROVED)
        self.assertEqual(mod.classify_probe(0, LEAN_REFUTED, "cand_rejected", mod.REJECTED)[0], mod.REJECTED)

    def test_statement_evaluated_to_false_gives_the_opposite_verdict(self) -> None:
        self.assertEqual(mod.classify_probe(1, LEAN_DECIDED_FALSE, "cand_equiv", mod.PROVED)[0], mod.REJECTED)
        self.assertEqual(mod.classify_probe(1, LEAN_DECIDED_FALSE, "cand_rejected", mod.REJECTED)[0], mod.PROVED)

    def test_broken_probe_is_an_error_and_not_a_rejection(self) -> None:
        for out in (
            LEAN_UNKNOWN_IDENTIFIER,
            LEAN_FREE_VARIABLES,
            LEAN_UNKNOWN_IDENTIFIER + LEAN_DECIDED_FALSE,
            "error: unknown module prefix 'PhysProofOS'\n",
            "",
        ):
            for expected in (mod.PROVED, mod.REJECTED):
                with self.subTest(out=out[:60], expected=expected):
                    self.assertEqual(mod.classify_probe(1, out, "cand_equiv", expected)[0], mod.ERROR)
        self.assertEqual(mod.classify_probe(137, "Killed", "cand_equiv", mod.REJECTED)[0], mod.ERROR)

    def test_success_without_a_clean_axiom_line_is_an_error(self) -> None:
        self.assertEqual(mod.classify_probe(0, "", "cand_equiv", mod.PROVED)[0], mod.ERROR)
        sorry = "'cand_equiv' depends on axioms: [propext, sorryAx]\n"
        self.assertEqual(mod.classify_probe(0, sorry, "cand_equiv", mod.PROVED)[0], mod.ERROR)

    def test_probe_statement_is_the_contract_or_its_negation(self) -> None:
        for name, mode in (("superopt_csrrwi_warl", "boot"), ("stage3_superopt", "stage3"), ("stage3_baseline", "stage3")):
            prop = mod.candidate_statement(name, mode)
            fast, thm, _ = mod.build_probe_source(name, [0x13], mode, mod.PROVED)
            full, _, method = mod.build_probe_source(name, [0x13], mode, mod.PROVED, full=True)
            neg, neg_thm, _ = mod.build_probe_source(name, [0x13], mode, mod.REJECTED)
            self.assertIn(f"theorem {thm} : {prop} := ", fast)
            self.assertIn(f"theorem {thm} : {prop} := by decide +kernel", full)
            self.assertEqual(method, mod.METHOD_KERNEL_DECIDE)
            self.assertIn(f"theorem {neg_thm} : \u00ac ({prop}) := by decide +kernel", neg)

    def test_library_shortcut_falls_back_to_full_evaluation(self) -> None:
        words = [0x13]  # not the library ROM, so the equality is false and the contract must be evaluated
        runs = [
            mock.MagicMock(returncode=1, stdout=LEAN_DECIDED_FALSE),
            mock.MagicMock(returncode=0, stdout=LEAN_PROVED),
        ]
        with mock.patch.object(mod.subprocess, "run", side_effect=runs) as mrun:
            result = mod.verify_candidate_lean("stage3_superopt", words, "stage3")
        self.assertEqual(mrun.call_count, 2)
        self.assertEqual((result.verdict, result.method), (mod.PROVED, mod.METHOD_KERNEL_DECIDE))

    def test_timeout_is_an_error(self) -> None:
        boom = mod.subprocess.TimeoutExpired("lean", 1)
        with mock.patch.object(mod.subprocess, "run", side_effect=boom):
            result = mod.verify_candidate_lean("test_ok", [0x13], "boot", mod.REJECTED)
        self.assertEqual(result.verdict, mod.ERROR)


@unittest.skipIf(os.name == "nt", "uses a shell script as a stand-in for QEMU")
class QemuStatusTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = pathlib.Path(tmp.name)
        self.elf = self.dir / "rom.elf"
        self.elf.write_bytes(b"x")

    def boot(self, script: str | None, expected: str = "OK\n") -> dict[str, object]:
        path = None
        if script is not None:
            fake = self.dir / mod.QEMU_BINARY
            fake.write_text("#!/bin/sh\n" + script, encoding="utf-8")
            fake.chmod(0o755)
            path = str(fake)
        with mock.patch.object(mod.shutil, "which", return_value=path), \
                mock.patch.object(mod, "QEMU_TIMEOUT_S", 1.0):
            return mod.run_qemu_elf(self.elf, expected)

    def test_missing_qemu_is_not_run_without_uart(self) -> None:
        got = self.boot(None)
        self.assertEqual((got["status"], got["uart"], got["matches"]), ("not_run", None, False))

    def test_expected_text_is_observed_while_the_machine_keeps_running(self) -> None:
        got = self.boot("printf 'OK\\r\\n'; exec sleep 30")
        self.assertEqual((got["status"], got["uart"], got["matches"]), ("observed", "OK\n", True))

    def test_wrong_or_extra_text_does_not_match(self) -> None:
        for script in ("printf 'NO\\n'; exec sleep 30", "printf 'OK\\n'; printf 'PANIC\\n'; exec sleep 30"):
            with self.subTest(script=script):
                got = self.boot(script)
                self.assertEqual((got["status"], got["matches"]), ("observed", False))

    def test_silent_or_failing_qemu_is_an_error_without_uart(self) -> None:
        for script in ("exec sleep 30", "exit 1"):
            with self.subTest(script=script):
                got = self.boot(script)
                self.assertEqual((got["status"], got["uart"], got["matches"]), ("error", None, False))


class MainExitStatusTests(unittest.TestCase):
    def run_main(self, argv: list[str], verdict, qemu_status: str = "observed", token: str = "t"):
        def fake_verify(name, words, mode="boot", expected=mod.PROVED, *, full=False):
            return mod.ProbeResult(verdict(expected), "mock", 1.0, "mock")

        def fake_qemu(elf, expected_uart):
            seen = qemu_status == "observed"
            return {
                "status": qemu_status, "uart": expected_uart if seen else None,
                "expected_uart": expected_uart, "matches": seen, "detail": "" if seen else "mock",
            }

        out, err = io.StringIO(), io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.dict("os.environ", {"SYNC_TOKEN": token, "PHYSPROOF_SYNC_TOKEN": ""}), \
                mock.patch.object(mod, "verify_candidate_lean", side_effect=fake_verify), \
                mock.patch.object(mod, "verify_security_theorems_live", return_value=([], [], 0)), \
                mock.patch.object(mod, "run_qemu_elf", side_effect=fake_qemu), \
                mock.patch.object(mod.roms, "main"), \
                mock.patch.object(mod, "publish_manifest", return_value=True) as publish, \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            path = pathlib.Path(tmp) / "lean-os.json"
            rc = mod.main(["--out", str(path), *argv])
            report = json.loads(path.read_text(encoding="utf-8"))
        return rc, report, publish.called, out.getvalue() + err.getvalue()

    def test_expected_verdicts_pass_and_publish(self) -> None:
        rc, report, published, _ = self.run_main(["--publish"], lambda expected: expected)
        self.assertEqual((rc, published), (0, True))
        self.assertEqual(report["qemu_uart"], "OK\n")
        self.assertTrue(all(t["verdict"] == t["expected"] for t in report["superopt_trace"]))
        self.assertEqual(sum(t["expected"] == mod.PROVED for t in report["superopt_trace"]), 8)

    def test_all_rejected_fails_and_is_not_published(self) -> None:
        rc, _, published, text = self.run_main(["--publish"], lambda expected: mod.REJECTED)
        self.assertEqual((rc, published), (1, False))
        self.assertIn("superopt_csrrwi_warl: expected PROVED, got REJECTED", text)

    def test_accepted_mutant_or_probe_error_fails(self) -> None:
        for verdict in (mod.PROVED, mod.ERROR):
            with self.subTest(verdict=verdict):
                self.assertEqual(self.run_main([], lambda expected: verdict)[0], 1)

    def test_no_qemu_reports_null_uart_and_blocks_publish(self) -> None:
        rc, report, _, text = self.run_main([], lambda expected: expected, qemu_status="not_run")
        self.assertEqual(rc, 0)
        self.assertIn("5 NOT RUN", text)
        for field in ("qemu_uart", "qemu_isolation_uart", "qemu_microkernel_uart", "qemu_stage3_uart", "qemu_pcc_wire_gate_uart"):
            self.assertIsNone(report[field])
            self.assertEqual(report["qemu_boots"][field]["status"], "not_run")
        for flag in ("--publish", "--require-qemu"):
            with self.subTest(flag=flag):
                rc, _, published, _ = self.run_main([flag], lambda expected: expected, qemu_status="not_run")
                self.assertEqual((rc, published), (1, False))

    def test_qemu_error_fails_even_without_publish(self) -> None:
        self.assertEqual(self.run_main([], lambda expected: expected, qemu_status="error")[0], 1)


if __name__ == "__main__":
    unittest.main()
