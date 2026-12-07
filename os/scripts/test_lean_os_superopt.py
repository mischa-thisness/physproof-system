#!/usr/bin/env python3
"""Security, injection, env-stripping, scrubbing, and live-axiom-gate tests for lean_os_superopt.py."""
from __future__ import annotations

import pathlib
import sys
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
        fake = mock.MagicMock(returncode=0, stdout="")
        with mock.patch.dict("os.environ", {"PHYSPROOF_SYNC_TOKEN": "supersecret"}, clear=False):
            with mock.patch.object(mod.subprocess, "run", return_value=fake) as mrun:
                ok, _, _ = mod.verify_candidate_lean("test_ok", [0x00000013], mode="boot")
                self.assertTrue(ok)
                passed_env = mrun.call_args.kwargs["env"]
                self.assertNotIn("PHYSPROOF_SYNC_TOKEN", passed_env)


if __name__ == "__main__":
    unittest.main()
