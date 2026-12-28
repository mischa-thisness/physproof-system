#!/usr/bin/env python3
"""Unit tests for the mutant check, the emitted Verilog and the EDA verdict in silicon/scripts/soc_loop.py."""
from __future__ import annotations

import contextlib
import io
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import soc_loop as sl  # noqa: E402


class KeptSignoffTests(unittest.TestCase):
    def test_section_from_the_file_or_nothing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "kept.json"
            self.assertEqual(sl.kept_signoff(path), {})
            path.write_text('{"status": "pass"}', encoding="utf-8")
            self.assertEqual(sl.kept_signoff(path), {"sky130_librelane": {"status": "pass"}})
        self.assertEqual(sl.kept_signoff(None), {})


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
            # The rest is output of Lean 4.37.0 for broken scripts, two of which also leave goals open.
            "Mutant01.lean:4:8: error(lean.unknownIdentifier): Unknown identifier `noSuchLemma`",
            "Mutant01.lean:4:8: error(lean.unknownIdentifier): Unknown identifier `noSuchLemma`\n"
            "Mutant01.lean:4:2: error: `simp` made no progress",
            "Mutant04.lean:36:38: error(lean.unknownIdentifier): Unknown constant `BitVec.add_eq_self`\n"
            "Mutant04.lean:32:63: error: unsolved goals\nmem : BitVec 64 → BitVec 8",
            "Mutant01.lean:3:3: error: unknown tactic\nMutant01.lean:2:29: error: unsolved goals\n⊢ 1 = 2",
            "Mutant01.lean:2:27: error(lean.invalidField): Invalid field `foo`: The environment does not contain `Nat.foo`",
            "Mutant10.lean:18:10: error: Application type mismatch: The argument\n  earlyExitMulStateZero",
            "Mutant10.lean:23:2: error: Tactic `decide` failed to reduce",
        ):
            with self.subTest(out=out):
                killed, st, _ = sl.classify_mutant_result(1, out)
                self.assertFalse(killed)
                self.assertEqual(st, "error_infra_or_syntax")

    def test_unrecognized_exit_code_fails_closed(self) -> None:
        killed, st, _ = sl.classify_mutant_result(137, "Killed (OOM)")
        self.assertFalse(killed)
        self.assertEqual(st, "error_unrecognized_failure")

    def test_error_outside_the_rejected_theorem_is_not_a_kill(self) -> None:
        out = "Mutant01.lean:33:64: error: unsolved goals\nMutant01.lean:44:2: error: unsolved goals"
        self.assertEqual(sl.classify_mutant_result(1, out, (33, 40))[:2], (False, "error_outside_theorem"))
        self.assertEqual(sl.classify_mutant_result(1, out, (33, 50))[:2], (True, "killed_proof_rejected"))


SAMPLE = """import PhysProofSoC.RtlIr

namespace PhysProofSoC.Mutants.Mutant99

def broken : Nat := 1 -- BUG

abbrev Spec (n : Nat) : Prop := n = 0

-- CONTROL: broken => real
/-- MUST FAIL. -/
theorem mutant99_is_zero : Spec broken := by
  simp [broken, brokenHelper]

/-- Counterexample. -/
theorem mutant99_counterexample : ¬ Spec broken := by
  decide

end PhysProofSoC.Mutants.Mutant99
"""
NS = "PhysProofSoC.Mutants.Mutant99"
KILL = "M.lean:11:44: error: unsolved goals"
CX_OK = f"'{NS}.mutant99_counterexample' does not depend on any axioms"
CONTROL_OK = f"'{NS}.mutant99_is_zero' depends on axioms: [propext,\n Quot.sound]"


class MutantFileTests(unittest.TestCase):
    def test_every_required_mutant_has_a_control_and_a_counterexample(self) -> None:
        for name in sl.REQUIRED_HW_MUTANTS:
            with self.subTest(mutant=name):
                source = (sl.ROOT / "PhysProofSoC" / "Mutants" / name).read_text(encoding="utf-8")
                mf = sl.MutantFile.parse(source)
                block = "\n".join(source.splitlines()[mf.span[0] - 1 : mf.span[1]])
                self.assertTrue(block.startswith(f"theorem {mf.rejected.rsplit('.', 1)[1]} :"))
                self.assertIn(f": Spec {mf.real} := by", mf.control_source())
                self.assertNotIn("counterexample", mf.control_source())

    def test_control_replaces_only_whole_names_and_only_in_the_theorem(self) -> None:
        mf = sl.MutantFile.parse(SAMPLE)
        self.assertEqual(mf.span, (11, 13))
        control = mf.control_source()
        self.assertIn("def broken : Nat := 1", control)
        self.assertIn("theorem mutant99_is_zero : Spec real := by\n  simp [real, brokenHelper]", control)
        self.assertNotIn("mutant99_counterexample", control)

    def test_incomplete_files_are_refused(self) -> None:
        for old, new in (
            ("-- CONTROL: broken => real\n", ""),
            ("-- CONTROL: broken => real", "-- CONTROL: broken => broken"),
            (": ¬ Spec broken", ": ¬ Spec other"),
            (": Spec broken :=", ": broken = 0 :="),
        ):
            with self.subTest(old=old), self.assertRaises(sl.MutantFormatError):
                sl.MutantFile.parse(SAMPLE.replace(old, new))

    def check(self, mutant: tuple[int, str], control: tuple[int, str]) -> dict:
        with mock.patch.object(sl, "run_lean_source", side_effect=[(*mutant, 0.1), (*control, 0.1)]):
            return sl.check_mutant("lake", "Mutant99_Sample.lean", SAMPLE)

    def test_kill_needs_rejection_counterexample_and_control(self) -> None:
        good = self.check((1, f"{KILL}\n{CX_OK}"), (0, CONTROL_OK))
        self.assertTrue(good["killed_by_lean"])
        self.assertEqual(good["status"], "killed_proof_rejected")

        cases = {
            "error_control_failed": ((1, f"{KILL}\n{CX_OK}"), (1, f"{KILL}\n{CONTROL_OK}")),
            "error_counterexample_not_proved": ((1, KILL), (0, CONTROL_OK)),
            "survived": ((0, CX_OK), (0, CONTROL_OK)),
        }
        for status, (mutant, control) in cases.items():
            with self.subTest(status=status):
                entry = self.check(mutant, control)
                self.assertFalse(entry["killed_by_lean"])
                self.assertEqual(entry["status"], status)

    def test_sorry_in_counterexample_or_control_is_refused(self) -> None:
        sorry_cx = f"'{NS}.mutant99_counterexample' depends on axioms: [sorryAx]"
        self.assertFalse(self.check((1, f"{KILL}\n{sorry_cx}"), (0, CONTROL_OK))["killed_by_lean"])
        sorry_ctl = f"'{NS}.mutant99_is_zero' depends on axioms: [propext, sorryAx]"
        self.assertFalse(self.check((1, f"{KILL}\n{CX_OK}"), (0, sorry_ctl))["killed_by_lean"])


class EmittedRtlTests(unittest.TestCase):
    """`main` with the Lean and Rust stages replaced, in a small repository of its own."""

    def setUp(self) -> None:
        repo = tempfile.TemporaryDirectory()
        self.addCleanup(repo.cleanup)
        self.root = pathlib.Path(repo.name) / "silicon"
        self.rtl = self.root / "rtl" / "physproof_soc.v"
        self.tb_vec = self.root / "rtl" / "tb_vectors.vh"
        self.rtl.parent.mkdir(parents=True)
        self.rtl.write_text("module committed;\n", encoding="utf-8")
        self.tb_vec.write_text("// vectors\n", encoding="utf-8")
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=t", "-c", "user.email=t@example.org", "-c", "commit.gpgsign=false", "commit", "-qm", "x")

    def git(self, *args: str) -> None:
        subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def run_main(self, emitted: str, *, tb_vec_out: str | None = None, tb_vec_rc: int = 0) -> tuple[int, str]:
        real_run_cmd = sl.run_cmd
        vec_msg = (
            tb_vec_out
            if tb_vec_out is not None
            else f"[emit_tb_vectors] PARITY OK: rtl/tb_vectors.vh matches Lean output ({sl.EXPECTED_LEAN_TB_VECTORS} vectors, 100 bytes)"
        )

        def run_cmd(cmd: list[str], **kwargs: object) -> tuple[int, str, float]:
            if cmd[0] == "git":
                return real_run_cmd(cmd, **kwargs)
            if "emit_soc" in cmd:
                self.rtl.write_text(emitted, encoding="utf-8")
            if "emit_tb_vectors" in cmd:
                return tb_vec_rc, vec_msg, 0.0
            return 0, "", 0.0

        stages = {
            "ROOT": self.root,
            "find_bin": lambda *_: "lake",
            "run_cmd": run_cmd,
            "stage_lean_axioms": lambda _: {"passed": True, "theorems": [], "theorem_count": 0, "elapsed_s": 0},
            "stage_mutants": lambda _: {"passed": True},
            "print_mutants": lambda _: None,
            "stage_rust_wasm": lambda: {"passed": False},  # ends the run
        }
        out = io.StringIO()
        with mock.patch.multiple(sl, **stages), contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = sl.main(["--no-eda"])
        return rc, out.getvalue()

    def test_same_verilog_goes_on_to_the_next_stage(self) -> None:
        _, out = self.run_main("module committed;\n")
        self.assertIn("equal to the committed file", out)
        self.assertIn("SOC.WASM", out)

    def test_other_verilog_fails_until_it_is_staged(self) -> None:
        rc, out = self.run_main("module changed;\n")
        self.assertEqual(rc, 1)
        self.assertNotIn("SOC.WASM", out)
        self.assertIn("lake exe emit_soc ../silicon", out)
        self.git("add", "rtl")
        _, out = self.run_main("module changed;\n")
        self.assertIn("equal to the staged file, which is not committed yet", out)
        self.assertIn("SOC.WASM", out)

    def test_a_wrong_file_staged_for_the_next_commit_fails(self) -> None:
        self.rtl.write_text("module wrong;\n", encoding="utf-8")
        self.git("add", "rtl")
        rc, out = self.run_main("module committed;\n")
        self.assertEqual(rc, 1)
        self.assertIn("DIFFERS from the version in git", out)

    def test_publish_needs_the_committed_file(self) -> None:
        self.assertIsNone(sl.emitted_rtl_error("committed", publish=True))
        for state in ("staged", "differs", None):
            self.assertIsNotNone(sl.emitted_rtl_error(state, publish=True), state)

    def test_missing_tb_vectors_fails_closed(self) -> None:
        self.tb_vec.unlink()
        rc, out = self.run_main("module committed;\n")
        self.assertEqual(rc, 1)
        self.assertNotIn("SOC.WASM", out)
        self.assertIn("missing Lean-generated testbench vector file", out)

    def test_shortened_tb_vectors_count_fails_closed(self) -> None:
        rc, out = self.run_main(
            "module committed;\n",
            tb_vec_out="[emit_tb_vectors] PARITY OK: rtl/tb_vectors.vh matches Lean output (500 vectors, 100 bytes)",
        )
        self.assertEqual(rc, 1)
        self.assertNotIn("SOC.WASM", out)
        self.assertIn(f"expected {sl.EXPECTED_LEAN_TB_VECTORS}", out)


class EdaTests(unittest.TestCase):
    def setUp(self) -> None:
        empty = tempfile.TemporaryDirectory()
        self.addCleanup(empty.cleanup)
        env = mock.patch.dict(os.environ, {"PATH": empty.name})
        env.start()
        self.addCleanup(env.stop)

    def run_eda(self, *flags: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = sl.main(["--only", "eda", *flags])
        return rc, out.getvalue()

    def test_missing_tools_are_skipped_and_named(self) -> None:
        for stage, res in sl.stage_linux_eda().items():
            self.assertEqual(res["status"], "skipped", stage)
            self.assertIn("not found in PATH", res["reason"])
        rc, out = self.run_eda()
        self.assertEqual(rc, 0)
        self.assertIn("SKIPPED: verilator (not found in PATH: verilator)", out)
        self.assertNotIn("pass", out.lower())

    def test_no_eda_cannot_be_published(self) -> None:
        for flags in (["--publish"], ["--require-eda"], ["--only", "eda"]):
            with self.subTest(flags), contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as stop:
                sl.main(["--no-eda", *flags])
            self.assertEqual(stop.exception.code, 2)
            self.assertIn("--no-eda cannot be combined", err.getvalue())

    def test_mutants_alone_cannot_require_eda(self) -> None:
        with contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as stop:
            sl.main(["--only", "mutants", "--require-eda"])
        self.assertEqual(stop.exception.code, 2)
        self.assertIn("runs no EDA", err.getvalue())

    def test_require_eda_fails_on_a_skip(self) -> None:
        rc, out = self.run_eda("--require-eda")
        self.assertEqual(rc, 1)
        self.assertIn("FAIL", out)

    def test_verdict_fails_on_every_other_status(self) -> None:
        eda = {"a": {"status": "pass"}, "b": {"status": "compile_fail"}, "c": {"status": None}, "d": {"status": "skipped"}}
        failed, skipped = sl.eda_verdict(eda, require=False)
        self.assertEqual(failed, ["b (compile_fail)", "c (None)"])
        self.assertEqual(len(skipped), 1)

    def test_publish_without_token_is_an_error(self) -> None:
        with mock.patch.dict(os.environ), contextlib.redirect_stderr(io.StringIO()) as err:
            for name in ("PHYSPROOF_SYNC_TOKEN", "SYNC_TOKEN"):
                os.environ.pop(name, None)
            self.assertEqual(sl.main(["--publish"]), 1)
        self.assertIn("PHYSPROOF_SYNC_TOKEN", err.getvalue())


class SubprocessEnvSanitizationTests(unittest.TestCase):
    def test_strips_tokens_secrets_and_physproof_vars(self) -> None:
        raw = {
            "PATH": "/usr/bin:/bin",
            "HOME": "/opt/test-home",
            "CARGO_HOME": "/opt/test-home/.cargo",
            "PHYSPROOF_SYNC_TOKEN": "sync-secret",
            "PHYSPROOF_LIVE_TOKEN": "live-secret",
            "PHYSPROOF_CUSTOM": "internal",
            "LIVE_INGEST_TOKEN": "ingest-secret",
            "SYNC_TOKEN": "sync-secret-2",
            "GITHUB_TOKEN": "gh-sentinel-value",
            "API_KEY": "key123",
            "DB_PASSWORD": "pw",
        }
        clean = sl.sanitized_subprocess_env(raw)
        self.assertEqual(clean["PATH"], "/usr/bin:/bin")
        self.assertEqual(clean["HOME"], "/opt/test-home")
        self.assertEqual(clean["CARGO_HOME"], "/opt/test-home/.cargo")
        for forbidden in (
            "PHYSPROOF_SYNC_TOKEN",
            "PHYSPROOF_LIVE_TOKEN",
            "PHYSPROOF_CUSTOM",
            "LIVE_INGEST_TOKEN",
            "SYNC_TOKEN",
            "GITHUB_TOKEN",
            "API_KEY",
            "DB_PASSWORD",
        ):
            self.assertNotIn(forbidden, clean)

    def test_run_cmd_hides_live_tokens_from_child(self) -> None:
        prev = os.environ.get("PHYSPROOF_SYNC_TOKEN")
        os.environ["PHYSPROOF_SYNC_TOKEN"] = "ci-secret-sentinel"
        try:
            rc, out, _ = sl.run_cmd(
                [sys.executable, "-c", "import os; print(os.environ.get('PHYSPROOF_SYNC_TOKEN', 'CLEAN'))"]
            )
            self.assertEqual(rc, 0)
            self.assertEqual(out.strip(), "CLEAN")
        finally:
            if prev is None:
                os.environ.pop("PHYSPROOF_SYNC_TOKEN", None)
            else:
                os.environ["PHYSPROOF_SYNC_TOKEN"] = prev


if __name__ == "__main__":
    unittest.main()
