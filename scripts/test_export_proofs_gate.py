#!/usr/bin/env python3
"""Unit tests for the CI 3-axis browser Wasm proof-size gate in scripts/export_proofs.py."""
from __future__ import annotations

import contextlib
import gzip
import hashlib
import io
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
import urllib.error
from collections.abc import Iterator
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import arithmetic_gate as ag  # noqa: E402
import export_proofs as ep  # noqa: E402


class WasmThreeAxisGateTests(unittest.TestCase):
    def test_clean_closure_passes(self) -> None:
        r = ep.evaluate_wasm_gate(
            "leanos_const_time",
            raw_bytes=18 * 1024 * 1024,
            peak_ram_bytes=64 * 1_000_000,
            verify_ms=1150.0,
        )
        self.assertEqual(r["status"], "PASS")
        self.assertEqual(r["warnings"], [])
        self.assertEqual(r["failures"], [])

    def test_warns_above_22_mib_under_25_mib(self) -> None:
        r = ep.evaluate_wasm_gate(
            "leanos_superopt_equiv",
            raw_bytes=int(23.5 * 1024 * 1024),
            peak_ram_bytes=110 * 1_000_000,
            verify_ms=2900.0,
        )
        self.assertEqual(r["status"], "WARN")
        self.assertEqual(len(r["warnings"]), 1)
        self.assertIn("22.00 MiB", r["warnings"][0])
        self.assertEqual(r["failures"], [])

    def test_fails_above_25_mib_raw(self) -> None:
        r = ep.evaluate_wasm_gate(
            "new_closure_too_big",
            raw_bytes=int(25.1 * 1024 * 1024),
            peak_ram_bytes=80 * 1_000_000,
            verify_ms=900.0,
        )
        self.assertEqual(r["status"], "FAIL")
        self.assertTrue(any("25.00 MiB" in f for f in r["failures"]))

    def test_fails_above_256_mb_peak_ram(self) -> None:
        r = ep.evaluate_wasm_gate(
            "new_closure_oom",
            raw_bytes=15 * 1024 * 1024,
            peak_ram_bytes=260 * 1_000_000,
            verify_ms=900.0,
        )
        self.assertEqual(r["status"], "FAIL")
        self.assertTrue(any("256.0 MB" in f for f in r["failures"]))

    def test_fails_above_5000_ms_latency(self) -> None:
        r = ep.evaluate_wasm_gate(
            "new_closure_slow",
            raw_bytes=15 * 1024 * 1024,
            peak_ram_bytes=80 * 1_000_000,
            verify_ms=5200.0,
        )
        self.assertEqual(r["status"], "FAIL")
        self.assertTrue(any("5000 ms" in f for f in r["failures"]))

    def test_zero_legacy_pins_remaining(self) -> None:
        self.assertEqual(
            ep.LEGACY_WASM_CEILINGS,
            {},
            "All 4 legacy browser Wasm pins must remain eliminated (LEGACY_WASM_CEILINGS == {})",
        )

    def test_former_legacy_closures_enforced_strictly(self) -> None:
        for key in (
            "leanos_stage3_sv39_opt",
            "leanos_stage3_vault_pmp",
            "leanos_microkernel_opt",
            "soc_cycle_ni",
        ):
            ok = ep.evaluate_wasm_gate(
                key,
                raw_bytes=20 * 1024 * 1024,
                peak_ram_bytes=120 * 1_000_000,
                verify_ms=1500.0,
            )
            self.assertEqual(ok["status"], "PASS", f"{key} should PASS within strict 3-axis budget")
            self.assertEqual(ok["warnings"], [])
            self.assertEqual(ok["failures"], [])

            bad_raw = ep.evaluate_wasm_gate(
                key,
                raw_bytes=int(25.5 * 1024 * 1024),
                peak_ram_bytes=120 * 1_000_000,
                verify_ms=1500.0,
            )
            self.assertEqual(bad_raw["status"], "FAIL", f"{key} must FAIL above 25 MiB raw")

            bad_ram = ep.evaluate_wasm_gate(
                key,
                raw_bytes=10 * 1024 * 1024,
                peak_ram_bytes=270 * 1_000_000,
                verify_ms=1500.0,
            )
            self.assertEqual(bad_ram["status"], "FAIL", f"{key} must FAIL above 256 MB RAM")

            bad_time = ep.evaluate_wasm_gate(
                key,
                raw_bytes=10 * 1024 * 1024,
                peak_ram_bytes=120 * 1_000_000,
                verify_ms=5200.0,
            )
            self.assertEqual(bad_time["status"], "FAIL", f"{key} must FAIL above 5000 ms latency")

    def test_legacy_pin_ceiling_enforcement_when_patched(self) -> None:
        from unittest import mock

        fake_pins = {
            "synthetic_legacy_key": {
                "max_raw_bytes": int(28.5 * 1024 * 1024),
                "max_ram_bytes": ep.WASM_RAM_MAX_BYTES,
                "max_verify_ms": ep.WASM_TIME_MAX_MS,
                "reason": "synthetic unit-test ceiling",
            }
        }
        with mock.patch.dict(ep.LEGACY_WASM_CEILINGS, fake_pins, clear=True):
            ok = ep.evaluate_wasm_gate(
                "synthetic_legacy_key",
                raw_bytes=int(27.84 * 1024 * 1024),
                peak_ram_bytes=148 * 1_000_000,
                verify_ms=1050.0,
            )
            self.assertEqual(ok["status"], "LEGACY_PIN")
            self.assertEqual(ok["failures"], [])

            bad = ep.evaluate_wasm_gate(
                "synthetic_legacy_key",
                raw_bytes=int(29.0 * 1024 * 1024),
                peak_ram_bytes=148 * 1_000_000,
                verify_ms=1050.0,
            )
            self.assertEqual(bad["status"], "FAIL")
            self.assertTrue(any("28.50 MiB" in f for f in bad["failures"]))

    def test_markdown_summary_table_formatting(self) -> None:
        row = ep.evaluate_wasm_gate(
            "leanos_const_time",
            raw_bytes=18 * 1024 * 1024,
            peak_ram_bytes=64 * 1_000_000,
            verify_ms=1150.0,
        )
        row["gz_bytes"] = 2_800_000
        md = ep.format_wasm_telemetry_markdown([row])
        self.assertIn("| `leanos_const_time` | 18.00 |", md)
        self.assertIn("**PASS**", md)
        self.assertIn("1/1 cleared", md)

    def test_publish_rejects_skip_wasm_gate_flag(self) -> None:
        import subprocess
        res = subprocess.run(
            [sys.executable, str(SCRIPTS_DIR / "export_proofs.py"), "--publish", "--skip-wasm-gate"],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("--skip-wasm-gate", res.stderr)

    def test_layer1_ndjson_signature_gate_self_test_and_pins_present(self) -> None:
        import json
        import ndjson_signature_gate as nsg  # noqa: E402

        nsg.run_self_test()
        pins_path = SCRIPTS_DIR / "headline_signature_pins.json"
        self.assertTrue(pins_path.is_file(), "Missing scripts/headline_signature_pins.json")
        doc = json.loads(pins_path.read_text(encoding="utf-8"))
        self.assertEqual(doc.get("proof_count"), len(ep.SYSTEM_PROOFS))
        self.assertEqual(set(doc.get("proofs", {}).keys()), {p["key"] for p in ep.SYSTEM_PROOFS})

    def test_publish_only_verifies_checksums_and_wasm_gate_fail_closed(self) -> None:
        import hashlib
        import json
        import tempfile

        with tempfile.TemporaryDirectory() as td:
            d = pathlib.Path(td)
            keys = ["k1", "k2"]
            sums = []
            for k in keys:
                payload = f"gz-{k}".encode("utf-8")
                (d / f"{k}.ndjson.gz").write_bytes(payload)
                sums.append(f"{hashlib.sha256(payload).hexdigest()}  {k}.ndjson.gz")
            (d / "SHA256SUMS.txt").write_text("\n".join(sums) + "\n", encoding="utf-8")
            (d / "wasm-gate-report.json").write_text(
                json.dumps(
                    {
                        "schema": "ppl-wasm-gate-v1",
                        "passed": True,
                        "failures": [],
                        "proofs": [
                            {"key": k, "status": "PASS", "arithmetic": {"gz_sha256": s.split()[0]}}
                            for k, s in zip(keys, sums)
                        ],
                    }
                ),
                encoding="utf-8",
            )
            entries = json.dumps({"proof_count": 2, "proofs": [{"key": k} for k in keys]})
            (d / "system-proofs.json").write_text(entries, encoding="utf-8")

            uploaded: list[str] = []

            def fake_put(_ep: str, _tok: str, target: str, _data: bytes, _ct: str) -> None:
                uploaded.append(target)

            rc = ep.publish_verified_dir(d, "https://example.invalid", "tok", put_fn=fake_put, expected_keys=keys)
            self.assertEqual(rc, 0)
            self.assertEqual(uploaded, ["proofs/k1.ndjson.gz", "proofs/k2.ndjson.gz", "proofs/entries.json"])

            # Entries of other proofs, a wrong count or no list at all -> must fail closed before any PUT
            uploaded.clear()
            for wrong in (entries.replace("k2", "k3"), entries.replace('"proof_count": 2', '"proof_count": 3'), None):
                (d / "system-proofs.json").unlink()
                if wrong:
                    (d / "system-proofs.json").write_text(wrong, encoding="utf-8")
                with self.subTest(wrong), self.assertRaisesRegex(RuntimeError, "exactly the 2" if wrong else "Missing .*system-proofs.json"):
                    ep.publish_verified_dir(d, "https://example.invalid", "tok", put_fn=fake_put, expected_keys=keys)
            self.assertEqual(uploaded, [])
            (d / "system-proofs.json").write_text(entries, encoding="utf-8")

            # Tamper artifact bytes -> SHA-256 mismatch must fail closed before any PUT
            (d / "k1.ndjson.gz").write_bytes(b"TAMPERED")
            with self.assertRaisesRegex(RuntimeError, "SHA-256 mismatch"):
                ep.publish_verified_dir(d, "https://example.invalid", "tok", put_fn=fake_put, expected_keys=keys)
            self.assertEqual(uploaded, [])

            # Restore artifact, mark Wasm gate failed -> must fail closed before any PUT
            (d / "k1.ndjson.gz").write_bytes(b"gz-k1")
            (d / "wasm-gate-report.json").write_text(
                json.dumps({"schema": "ppl-wasm-gate-v1", "passed": False, "failures": ["too big"], "proofs": []}),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "wasm-gate-report.json"):
                ep.publish_verified_dir(d, "https://example.invalid", "tok", put_fn=fake_put, expected_keys=keys)
            self.assertEqual(uploaded, [])

    def test_zero_axiom_tier_resolution_and_backward_compat(self) -> None:
        import ndjson_signature_gate as nsg  # noqa: E402

        # All 44 SYSTEM_PROOFS: 9 pure-CIC_0 (6 cmos0_* + 3 PP-0260 *_cic0) default to zero_axiom; 35 kernel_pure default to kernel_pure
        self.assertEqual(len(ep.SYSTEM_PROOFS), 44)
        zero_ax_specs = [s for s in ep.SYSTEM_PROOFS if s.get("audit_tier") == "zero_axiom"]
        kernel_pure_specs = [s for s in ep.SYSTEM_PROOFS if s.get("audit_tier") != "zero_axiom"]
        self.assertEqual(len(zero_ax_specs), 9)
        self.assertEqual(len(kernel_pure_specs), 35)
        for spec in zero_ax_specs:
            self.assertEqual(ep.resolve_entry_tier(spec), "zero_axiom")
            self.assertEqual(nsg.resolve_entry_tier(spec), "zero_axiom")
            self.assertTrue(spec.get("zero_axioms"))
            self.assertEqual(spec.get("wasm_profile"), "mobile_instant")
        for spec in kernel_pure_specs:
            self.assertEqual(ep.resolve_entry_tier(spec), "kernel_pure")
            self.assertEqual(nsg.resolve_entry_tier(spec), "kernel_pure")
            # CLI --tier zero_axiom overrides any entry to zero_axiom
            self.assertEqual(ep.resolve_entry_tier(spec, "zero_axiom"), "zero_axiom")
            self.assertEqual(nsg.resolve_entry_tier(spec, "zero_axiom"), "zero_axiom")

        # Per-entry tier: "zero_axiom" and audit_tier: "zero_axiom" both activate zero_axiom
        self.assertEqual(ep.resolve_entry_tier({"tier": "zero_axiom"}), "zero_axiom")
        self.assertEqual(nsg.resolve_entry_tier({"tier": "zero_axiom"}), "zero_axiom")
        self.assertEqual(ep.resolve_entry_tier({"tier": "UI Label", "audit_tier": "zero_axiom"}), "zero_axiom")
        self.assertEqual(nsg.resolve_entry_tier({"tier": "UI Label", "audit_tier": "zero_axiom"}), "zero_axiom")

        with self.assertRaises(ValueError):
            ep.resolve_entry_tier({}, "bogus_tier")
        with self.assertRaises(ValueError):
            nsg.resolve_entry_tier({}, "bogus_tier")

    def test_entries_of_axiom_free_closures_say_so(self) -> None:
        entries = [ep.build_exported_entry(s, 1000, 5000, ep.resolve_entry_tier(s)) for s in ep.SYSTEM_PROOFS]
        self.assertEqual(len({p["key"] for p in entries}), len(ep.SYSTEM_PROOFS))
        # [6 cmos0_*] + [3 PP-0260 pure-CIC_0] + [the others]
        self.assertTrue(all(p["key"].startswith("cmos0_") for p in entries[:6]))
        self.assertTrue(all(p["key"].startswith(("leanos_", "soc_", "system_")) for p in entries[6:]))
        for p in entries[:9]:
            self.assertIs(p.get("zero_axioms"), True)
            self.assertEqual(p.get("wasm_profile"), "mobile_instant")

    def test_zero_axiom_six_conjunct_report_validation(self) -> None:
        clean_rep = {
            "ok": True,
            "target_found": True,
            "target_is_proof": True,
            "standard_axioms_only": True,
            "axioms": [],
        }
        clean_sig = {"target_is_proof": True, "axioms": [], "quots": [], "opaques": []}
        self.assertEqual(ep.validate_verify_report_for_tier(clean_rep, "k", "zero_axiom", sig_res=clean_sig), [])

        # propext allowed in kernel_pure, rejected in zero_axiom
        propext_rep = {**clean_rep, "axioms": ["propext"]}
        self.assertEqual(ep.validate_verify_report_for_tier(propext_rep, "k", "kernel_pure"), [])
        errs_ax = ep.validate_verify_report_for_tier(propext_rep, "k", "zero_axiom", sig_res=clean_sig)
        self.assertTrue(any("forbids axioms" in e for e in errs_ax), errs_ax)

        # quots rejected in zero_axiom (via either verifier report or Layer 1 sig_res)
        errs_q1 = ep.validate_verify_report_for_tier({**clean_rep, "quots": 1}, "k", "zero_axiom", sig_res=clean_sig)
        self.assertTrue(any("forbids quots" in e for e in errs_q1), errs_q1)
        errs_q2 = ep.validate_verify_report_for_tier(clean_rep, "k", "zero_axiom", sig_res={**clean_sig, "quots": ["Quot"]})
        self.assertTrue(any("forbids quots" in e for e in errs_q2), errs_q2)

        # opaques rejected in zero_axiom (including String.Internal.append)
        errs_o1 = ep.validate_verify_report_for_tier({**clean_rep, "opaques": ["String.Internal.append"]}, "k", "zero_axiom", sig_res=clean_sig)
        self.assertTrue(any("forbids opaques" in e for e in errs_o1), errs_o1)
        errs_o2 = ep.validate_verify_report_for_tier(clean_rep, "k", "zero_axiom", sig_res={**clean_sig, "opaques": ["String.Internal.append"]})
        self.assertTrue(any("forbids opaques" in e for e in errs_o2), errs_o2)

        # target_is_proof=False rejected in zero_axiom
        errs_np = ep.validate_verify_report_for_tier({**clean_rep, "target_is_proof": False}, "k", "zero_axiom", sig_res=clean_sig)
        self.assertTrue(any("target_is_proof=False" in e for e in errs_np), errs_np)


class ArithmeticGateTests(unittest.TestCase):
    """The gate without a kernel. With the real one it tests itself in every export (`run_self_test`)."""

    VERIFIER = pathlib.Path("nanoda-verify")
    PROVED = {"ok": True, "target_found": True, "target_is_proof": True, "axioms": [], "error": None}
    # `Nat` without `Nat.succ`: refused before any kernel is asked
    NAT_WITHOUT_SUCC = "\n".join(
        json.dumps(record)
        for record in (
            {"meta": {"format": {"version": "3.1.0"}}},
            {"in": 1, "str": {"pre": 0, "str": "Nat"}},
            {"in": 2, "str": {"pre": 1, "str": "zero"}},
            {"il": 1, "succ": 0},
            {"ie": 0, "sort": 1},
            {"ie": 1, "const": {"name": 1, "us": []}},
            {"inductive": {"types": [{"name": 1, "type": 0}], "ctors": [{"name": 2, "type": 1}], "recs": []}},
        )
    )

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = pathlib.Path(tmp.name)
        self.audit = ag.kp.PrimitiveAudit(
            law_checked=["Nat.add"],
            deaccelerated=["Nat.gcd"],
            audit_text="equations",
            audit_targets=["law0", "law1"],
            string_text="strings",
            string_targets=["string0", "string1"],
            kernel_text="proof",
        )

    def _gz(self, name: str, text: str) -> pathlib.Path:
        path = self.dir / name
        path.write_bytes(gzip.compress(text.encode("utf-8")))
        return path

    def test_kernel_judges_every_part(self) -> None:
        with mock.patch.object(ag.kp, "prepare_primitive_audit", return_value=self.audit):
            with mock.patch.object(ag, "_judge") as judge:
                ag.check_text("closure", "headline", "kernel_pure", self.VERIFIER)
            self.assertEqual(
                [call.args for call in judge.call_args_list],
                [
                    ("equations", "law1", "zero_axiom", self.VERIFIER),
                    ("strings", "string1", "kernel_pure", self.VERIFIER),
                    ("proof", "headline", "kernel_pure", self.VERIFIER),
                ],
            )
            for part, reason in (
                ("equations", "the equations of Nat.add"),
                ("strings", "the string functions"),
                ("proof", "the proof without native Nat.gcd"),
            ):

                def refuse(text: str, *_: object, part: str = part) -> None:
                    if text == part:
                        raise ag.ArithmeticGateError("refused")

                with mock.patch.object(ag, "_judge", side_effect=refuse):
                    with self.assertRaisesRegex(ag.ArithmeticGateError, f"does not confirm {reason}: refused"):
                        ag.check_text("closure", "headline", "kernel_pure", self.VERIFIER)

    def test_only_a_complete_proof_counts(self) -> None:
        def judge(tier: str = "kernel_pure", code: int = 0, **report: object) -> None:
            answer = subprocess.CompletedProcess([], code, json.dumps({**self.PROVED, **report}), "")
            with mock.patch.object(ag.subprocess, "run", return_value=answer):
                ag._judge("closure", "headline", tier, self.VERIFIER)

        judge()
        judge(axioms=["propext"])
        judge(tier="zero_axiom")
        for bad in (
            {"code": 101},
            {"ok": False},
            {"target_found": False},
            {"target_is_proof": False},
            {"tier": "zero_axiom", "axioms": ["propext"]},
        ):
            with self.subTest(bad), self.assertRaises(ag.ArithmeticGateError):
                judge(**bad)
        with mock.patch.object(ag.subprocess, "run", side_effect=subprocess.TimeoutExpired("nanoda-verify", 1)):
            with self.assertRaisesRegex(ag.ArithmeticGateError, "no answer"):
                ag._judge("closure", "headline", "kernel_pure", self.VERIFIER)

    def test_every_refused_closure_is_named(self) -> None:
        tasks = [(key, self._gz(key, self.NAT_WITHOUT_SUCC), "headline", "kernel_pure") for key in ("k1", "k2")]
        with mock.patch.object(ag, "run_self_test") as self_test:
            with self.assertRaisesRegex(ag.ArithmeticGateError, r"(?s)k1: Nat has the constructors.*k2: Nat has"):
                ag.check_closures(tasks, self.VERIFIER)
        self_test.assert_called_once()

    def test_result_names_the_judged_bytes(self) -> None:
        path = self._gz("k1", "closure")
        with mock.patch.object(ag, "check_text", return_value=self.audit) as check:
            result = ag.check_closure(path, "headline", "zero_axiom", self.VERIFIER)
        check.assert_called_once_with("closure", "headline", "zero_axiom", self.VERIFIER)
        self.assertEqual(result["gz_sha256"], hashlib.sha256(path.read_bytes()).hexdigest())
        self.assertEqual((result["law_checked"], result["deaccelerated"]), (["Nat.add"], ["Nat.gcd"]))

    def test_self_test_raises_the_alarm(self) -> None:
        real = self._gz("real", self.NAT_WITHOUT_SUCC)
        accept, refuse = {}, {"side_effect": ag.ArithmeticGateError("refused")}
        for judge, check, alarm in (
            (refuse, accept, "the kernel alone refuses a fake Nat.add, so it tests nothing"),
            (accept, accept, "a fake Nat.add was accepted"),
            (accept, refuse, "a fake Nat.add was refused for another reason"),
        ):
            with mock.patch.object(ag, "_judge", **judge), mock.patch.object(ag, "check_text", **check):
                with self.assertRaisesRegex(ag.ArithmeticGateError, f"self-test: {alarm}"):
                    ag.run_self_test(real, self.VERIFIER)
        reasons = "the equations of Nat.add", "the proof without native Nat.gcd", "Nat.succ is declared but Nat is not"
        refusals = [ag.ArithmeticGateError(reason) for reason in reasons]
        with mock.patch.object(ag, "_judge"):
            with mock.patch.object(ag, "check_text", side_effect=refusals):
                ag.run_self_test(real, self.VERIFIER)
            with mock.patch.object(ag, "check_text", side_effect=[*refusals[:2], None]):
                with self.assertRaisesRegex(ag.ArithmeticGateError, "self-test: a fake Nat.succ was accepted"):
                    ag.run_self_test(real, self.VERIFIER)

    def test_names_of_nat_need_nat(self) -> None:
        text = ag._forge_without_nat(ag.kp._Closure(ag.kp._parse(self.NAT_WITHOUT_SUCC)))
        with mock.patch.object(ag, "_judge"):  # `run_self_test` asks the real kernel, and it believes this proof
            with self.assertRaisesRegex(ag.ArithmeticGateError, "Nat.zero is declared but Nat is not; Nat.succ is decl"):
                ag.check_text(text, "forged", "zero_axiom", self.VERIFIER)

    def test_kernels_are_built_with_overflow_checks(self) -> None:
        for crate in ("nanoda-verify", "nanoda-wasm"):
            with self.subTest(crate):
                manifest = (SCRIPTS_DIR / crate / "Cargo.toml").read_text(encoding="utf-8")
                profile = manifest.partition("\n[profile.release]\n")[2].partition("\n[")[0]
                self.assertIn("overflow-checks = true", profile.splitlines())

    def test_build_that_miscounts_is_noticed(self) -> None:
        command = ("node", "runner", "--wasm", "kernel.wasm")

        def check(honest: str = "", forged: str = "") -> None:
            """Test a stand-in that refuses the honest or the forged text for the given reason."""

            def judge(text: str, *rest: str) -> None:
                self.assertEqual(rest, ("claim", "zero_axiom", *command))
                if reason := {ag.kp.counting_probe(True)[0]: honest, ag.kp.counting_probe(False)[0]: forged}[text]:
                    raise ag.ArithmeticGateError(reason)

            with mock.patch.object(ag, "_judge", side_effect=judge):
                ag.check_build("kernel.wasm", *command)

        overflow = "thread '<unnamed>' panicked at src/util.rs: attempt to add with overflow"
        check(forged=overflow)
        check(forged="RuntimeError: unreachable")  # all that a panic says in Wasm
        for refusals, alarm in (
            ({}, "accepts a forged proof"),
            ({"honest": overflow, "forged": overflow}, "refuses an honest proof"),
            ({"forged": "no answer in 120 s"}, "gives no verdict on a forged proof"),
            ({"forged": "thread '<unnamed>' has overflowed its stack"}, "gives no verdict on a forged proof"),
        ):
            with self.subTest(refusals), self.assertRaisesRegex(ag.ArithmeticGateError, f"self-test: kernel.wasm {alarm}"):
                check(**refusals)

    KEYS = ("cmos0_vault_gate", "soc_pmp_lock")

    @contextlib.contextmanager
    def _export(self, *options: str, verify_ms: tuple[float, ...] = (1,)) -> Iterator[pathlib.Path]:
        """Run `ep.main()` without Lean and nanoda; kernel.wasm reports `verify_ms` in turn, then the last again."""
        import ndjson_signature_gate as nsg  # noqa: E402

        kernel = {"standard_axioms_only": True, "decls_checked": 1, "peak_wasm_ram_bytes": 1}
        times = iter(verify_ms)

        def run(command: list[str], **_: object) -> subprocess.CompletedProcess:
            closure = b'{"meta":{"format":{"version":"3.1.0"}}}\n'
            report = {**self.PROVED, **kernel}
            if "--wasm" in command:
                report["verify_ms"] = next(times, verify_ms[-1])
            return subprocess.CompletedProcess(command, 0, closure if "leanexport" in command else json.dumps(report), b"")

        out, wasm = self.dir / "out", self._gz("kernel.wasm", "")
        argv = ["export_proofs.py", "--skip-build", "--keys", ",".join(self.KEYS), "--out-dir", str(out), "--wasm-path", str(wasm)]
        with (
            mock.patch.object(sys, "argv", [*argv, *options]),
            mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": ""}),
            mock.patch.object(ep, "find_bin", side_effect=lambda name, *_: name),
            mock.patch.object(ep, "ensure_nanoda_verify", return_value=self.VERIFIER),
            mock.patch.object(ep, "resolve_leanexport", return_value="leanexport"),
            mock.patch.object(ep.subprocess, "run", side_effect=run),
            mock.patch.object(nsg, "run_self_test"),
            mock.patch.object(nsg, "audit_ndjson_bytes", return_value={"ok": True, "target_is_proof": True}),
            mock.patch.object(ag, "check_build") as self.kernel_tests,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            yield out

    def test_export_writes_nothing_after_a_refusal(self) -> None:
        with self._export() as out:
            miscounts = ag.ArithmeticGateError("miscounts")
            for outcomes in ([miscounts], [None, miscounts]):  # one of the two kernels fails: nothing is exported
                self.kernel_tests.side_effect = outcomes
                with self.assertRaisesRegex(ag.ArithmeticGateError, "miscounts"):
                    ep.main()
                self.assertEqual(list(out.iterdir()), [])
            self.kernel_tests.reset_mock(side_effect=True)
            with mock.patch.object(ag, "check_closures", side_effect=ag.ArithmeticGateError("refused")):
                with self.assertRaisesRegex(ag.ArithmeticGateError, "refused"):
                    ep.main()
            self.assertEqual(sorted(path.name for path in out.iterdir()), [f"{key}.ndjson.gz" for key in self.KEYS])
            results = {key: {"gz_sha256": f"digest of {key}"} for key in self.KEYS}
            with mock.patch.object(ag, "check_closures", return_value=results) as check:
                self.assertEqual(ep.main(), 0)
        runner, wasm = SCRIPTS_DIR / "wasm_verify_gate.mjs", (self.dir / "kernel.wasm").resolve()
        tested = [mock.call("nanoda-verify", self.VERIFIER), mock.call("kernel.wasm", "node", runner, "--wasm", wasm)]
        self.assertEqual(self.kernel_tests.call_args_list, tested * 2)
        tasks, verifier = check.call_args.args
        self.assertEqual(verifier, self.VERIFIER)
        self.assertEqual([task[:2] for task in tasks], [(key, out / f"{key}.ndjson.gz") for key in self.KEYS])
        self.assertEqual([task[3] for task in tasks], ["zero_axiom", "kernel_pure"])
        report = json.loads((out / "wasm-gate-report.json").read_text(encoding="utf-8"))
        self.assertEqual({row["key"]: row["arithmetic"] for row in report["proofs"]}, results)

    def test_every_closure_needs_a_signature_pin(self) -> None:
        pins = self.dir / "pins.json"
        for present in ([], self.KEYS[:1]):
            pins.write_text(json.dumps({"proofs": {key: {} for key in present}}), encoding="utf-8")
            with self.subTest(present), self._export("--signature-pins", str(pins)) as out:
                with self.assertRaisesRegex(RuntimeError, "No signature pin for .*soc_pmp_lock"):
                    ep.main()
                self.assertEqual(list(out.iterdir()), [])
        with self._export("--signature-pins", str(self.dir / "missing.json")), self.assertRaises(FileNotFoundError):
            ep.main()

    def test_pins_can_be_skipped_only_without_publishing(self) -> None:
        pins = self.dir / "pins.json"
        pins.write_text('{"proofs": {}}', encoding="utf-8")
        options = ("--signature-pins", str(pins), "--no-pin-check")
        results = {key: {} for key in self.KEYS}
        with self._export(*options), mock.patch.object(ag, "check_closures", return_value=results):
            self.assertEqual(ep.main(), 0)
        with self._export(*options, "--publish"), self.assertRaisesRegex(SystemExit, "--no-pin-check"):
            ep.main()

    @staticmethod
    def _passed(tasks: list[tuple], _: object) -> dict[str, dict]:
        """What the arithmetic gate returns if every closure passes."""
        return {key: {"gz_sha256": hashlib.sha256(path.read_bytes()).hexdigest()} for key, path, *_ in tasks}

    def test_export_without_pins_cannot_be_published_later(self) -> None:
        pins = self.dir / "pins.json"
        pins.write_text('{"proofs": {}}', encoding="utf-8")
        with mock.patch.object(ag, "check_closures", side_effect=self._passed):
            with self._export() as out:
                self.assertEqual(ep.main(), 0)
            ep.verify_export_dir(out, list(self.KEYS))

            with self._export("--signature-pins", str(pins), "--no-pin-check") as out:
                self.assertEqual(ep.main(), 0)
            with self.assertRaisesRegex(RuntimeError, "signature pins were not checked"):
                ep.verify_export_dir(out, list(self.KEYS))

    def test_time_over_the_limit_is_measured_again(self) -> None:
        results = {key: {} for key in self.KEYS}
        cases = {
            (100.0, 200.0): (0, [[100.0], [200.0]]),
            (6000.0, 5500.0, 3000.0, 100.0): (0, [[6000.0, 5500.0, 3000.0], [100.0]]),
            (100.0, 6000.0): (1, [[100.0], [6000.0] * 3]),
        }
        for times, (code, samples) in cases.items():
            with self.subTest(times), self._export(verify_ms=times) as out:
                with mock.patch.object(ag, "check_closures", return_value=results):
                    self.assertEqual(ep.main(), code)
                rows = json.loads((out / "wasm-gate-report.json").read_text(encoding="utf-8"))["proofs"]
                self.assertEqual([row["verify_ms_samples"] for row in rows], samples)
                self.assertEqual([row["verify_ms"] for row in rows], [min(s) for s in samples])

    def test_only_own_entries_are_published(self) -> None:
        """Other repositories add proofs to the same list, so from here it must neither be read nor uploaded as a whole."""
        ours = [spec for spec in ep.SYSTEM_PROOFS if spec["key"] in self.KEYS]
        with (
            mock.patch.object(ag, "check_closures", side_effect=self._passed),
            mock.patch.object(ep.urllib.request, "urlopen") as site,
            mock.patch.dict(os.environ, {"PHYSPROOF_SYNC_TOKEN": "tok"}),
        ):
            with self._export() as out:
                self.assertEqual(ep.main(), 0)
            site.assert_not_called()
            with self._export("--publish"), self.assertRaisesRegex(SystemExit, f"all {len(ep.SYSTEM_PROOFS)} "):  # not just two
                ep.main()
            site.assert_not_called()
            for option in ("--publish", "--publish-only"):  # the workflow uses the second one, on the folder of an earlier job
                site.reset_mock()
                with self.subTest(option), self._export(option), mock.patch.object(ep, "SYSTEM_PROOFS", ours):
                    self.assertEqual(ep.main(), 0)
                    self.assertEqual(ep.subprocess.run.called, option == "--publish")
                    uploads = {request.get_header("X-physproof-file"): request for (request,), _ in site.call_args_list}
                    self.assertEqual([*uploads], [*(f"proofs/{key}.ndjson.gz" for key in self.KEYS), "proofs/entries.json"])
                    self.assertEqual({request.get_method() for request in uploads.values()}, {"PUT"})
                    entries = uploads["proofs/entries.json"].data
                    self.assertEqual(entries, (out / "system-proofs.json").read_bytes())
                    self.assertEqual([entry["key"] for entry in json.loads(entries)["proofs"]], list(self.KEYS))

    def test_refused_upload_says_why(self) -> None:
        answer = urllib.error.HTTPError("https://example.invalid/", 400, "Bad Request", None, io.BytesIO(b'{"error":"invalid_file_param"}'))
        with mock.patch.object(ep.urllib.request, "urlopen", side_effect=answer):
            with self.assertRaisesRegex(RuntimeError, "refused proofs/entries.json: HTTP 400 .*invalid_file_param"):
                ep.put_r2("https://example.invalid", "tok", "proofs/entries.json", b"{}", "application/json")

    def test_publish_needs_a_result_for_the_same_bytes(self) -> None:
        digest = hashlib.sha256(self._gz("k1.ndjson.gz", "closure").read_bytes()).hexdigest()
        (self.dir / "SHA256SUMS.txt").write_text(f"{digest}  k1.ndjson.gz\n", encoding="utf-8")
        (self.dir / "system-proofs.json").write_text('{"proof_count": 1, "proofs": [{"key": "k1"}]}', encoding="utf-8")
        put = mock.Mock()

        def publish(**arithmetic: object) -> int:
            report = {"passed": True, "failures": [], "proofs": [{"key": "k1", "status": "PASS", **arithmetic}]}
            (self.dir / "wasm-gate-report.json").write_text(json.dumps(report), encoding="utf-8")
            return ep.publish_verified_dir(self.dir, "https://example.invalid", "tok", put_fn=put, expected_keys=["k1"])

        for missing in ({}, {"arithmetic": None}, {"arithmetic": {"gz_sha256": "0" * 64}}):
            with self.subTest(missing), self.assertRaisesRegex(RuntimeError, "k1 has not passed the arithmetic gate"):
                publish(**missing)
        put.assert_not_called()
        self.assertEqual(publish(arithmetic={"gz_sha256": digest}), 0)
        self.assertEqual(put.call_count, 2)

    def test_guard_is_the_copy_that_the_forge_tests(self) -> None:
        text = (SCRIPTS_DIR / "kernel_primitives.py").read_text(encoding="utf-8")
        self.assertEqual(
            hashlib.sha256(text.encode("utf-8")).hexdigest(),
            "bf11702099c8133f5a3e99d32c1e9578f6a5a61de5365b05beb30aa1c24dd9e1",
            "Change guards/kernel_primitives.py in physproof-forge, run its mutants there, then copy it here",
        )

    def test_ci_runs_when_the_gate_changes(self) -> None:
        workflow = (SCRIPTS_DIR.parent / ".github" / "workflows" / "ci-proofs.yml").read_text(encoding="utf-8")
        for script in ("arithmetic_gate.py", "kernel_primitives.py", "export_proofs.py"):
            self.assertEqual(workflow.count(f"- 'scripts/{script}'"), 2, f"{script}: push and pull_request")


if __name__ == "__main__":
    unittest.main()
