#!/usr/bin/env python3
"""Unit tests for scripts/check.py: a check that did not run must never look like one that passed."""
from __future__ import annotations

import contextlib
import io
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check  # noqa: E402

TOOLS = {"present": check.Tool("", lambda: True), "absent": check.Tool("install absent from example.invalid", lambda: False)}


def python(code: str) -> tuple[check.Step, ...]:
    return (check.run(sys.executable, "-c", code),)


class RunTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def main(self, checks: list[check.Check], *argv: str) -> tuple[int, str]:
        out = io.StringIO()
        with (
            mock.patch.object(check, "CHECKS", checks),
            mock.patch.object(check, "TOOLS", TOOLS),
            mock.patch.object(check, "REPO", self.dir),
            mock.patch.object(check, "LOG_DIR", self.dir / "log"),
            mock.patch.dict(check.os.environ),
            contextlib.redirect_stdout(out),
        ):
            return check.main(list(argv)), out.getvalue()

    def test_success(self) -> None:
        rc, out = self.main([check.Check("a", "", python("print('fine')"), needs=("present",))])
        self.assertEqual(rc, 0)
        self.assertRegex(out, r"PASSED   a +\d+\.\d s\n")
        self.assertIn("1 passed, 0 failed", out)
        self.assertIn("fine", (self.dir / "log/a.log").read_text(encoding="utf-8"))

    def test_failure_shows_the_output_and_stops_the_check(self) -> None:
        steps = python("print('broken here'); raise SystemExit(3)") + python("open('second', 'w')")
        rc, out = self.main([check.Check("a", "", steps), check.Check("b", "", python("pass"))])
        self.assertEqual(rc, 1)
        self.assertRegex(out, r"FAILED   a .*exit code 3")
        self.assertIn("broken here", out)
        self.assertFalse((self.dir / "second").exists())
        self.assertRegex(out, r"PASSED   b")

    def test_program_that_cannot_start_is_a_failure(self) -> None:
        rc, out = self.main([check.Check("a", "", (check.run("no-such-program-here"),))])
        self.assertEqual(rc, 1)
        self.assertIn("1 failed", out)

    def test_missing_tool_is_skipped_with_a_hint(self) -> None:
        checks = [check.Check("a", "", python("open('ran', 'w')"), needs=("present", "absent")), check.Check("b", "", python("pass"))]
        rc, out = self.main(checks)
        self.assertEqual(rc, 0)
        self.assertFalse((self.dir / "ran").exists())
        self.assertRegex(out, r"SKIPPED  a .*missing absent")
        self.assertIn("1 passed, 0 failed", out)
        self.assertIn("1 SKIPPED, so not checked:\n  a: missing absent\n  to get absent: install absent from example.invalid", out)
        self.assertEqual(self.main(checks, "--require-all")[0], 1)

    def test_check_after_a_failed_or_skipped_one_does_not_run(self) -> None:
        checks = [
            check.Check("bad", "", python("raise SystemExit(1)")),
            check.Check("gone", "", python("pass"), needs=("absent",)),
            check.Check("a", "", python("open('ran', 'w')"), after=("bad", "gone")),
        ]
        rc, out = self.main(checks)
        self.assertEqual(rc, 1)
        self.assertRegex(out, r"SKIPPED  a .*bad failed, gone skipped")
        self.assertFalse((self.dir / "ran").exists())

    def test_part_that_a_script_left_out_is_reported(self) -> None:
        for text in ("OK (skipped=2)", "test result: ok. 3 passed; 0 failed; 1 ignored", "2 boots NOT RUN", "[EDA] SKIPPED: yosys"):
            with self.subTest(text):
                checks = [check.Check("a", "", python(f"print({text!r})"))]
                rc, out = self.main(checks)
                self.assertEqual(rc, 0)
                self.assertIn("not everything ran", out)
                self.assertIn(f"Passed, but left something out:\n  a: {text}", out)
                self.assertEqual(self.main(checks, "--require-all")[0], 1)
        rc, out = self.main([check.Check("a", "", python("print('test result: ok. 3 passed; 0 failed; 0 ignored')"))])
        self.assertNotIn("not everything ran", out)

    def test_names_quick_and_dependencies(self) -> None:
        checks = [
            check.Check("a", "", python("pass")),
            check.Check("b", "", python("pass"), quick=True),
            check.Check("c", "", python("pass"), after=("a",)),
        ]
        ran = lambda out: [line.split()[1] for line in out.splitlines() if line.startswith("PASSED")]  # noqa: E731
        self.assertEqual(ran(self.main(checks)[1]), ["a", "b", "c"])
        self.assertEqual(ran(self.main(checks, "--all")[1]), ["a", "b", "c"])
        self.assertEqual(ran(self.main(checks, "--quick")[1]), ["b"])
        self.assertEqual(ran(self.main(checks, "c")[1]), ["a", "c"])
        for argv in (["nonsense"], ["--quick", "--all"], ["a", "--quick"]):
            with self.subTest(argv), contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as stop:
                self.main(checks, *argv)
            self.assertEqual(stop.exception.code, 2)

    def test_list_runs_nothing(self) -> None:
        rc, out = self.main([check.Check("a", "about a", python("open('ran', 'w')"), needs=("absent",))], "--list")
        self.assertEqual(rc, 0)
        self.assertRegex(out, r"a .*about a  \[missing: absent\]")
        self.assertFalse((self.dir / "ran").exists())


@unittest.skipIf(os.name == "nt", "the fake rustc is a shell script")
class RustTargetTests(unittest.TestCase):
    def test_looking_for_a_toolchain_does_not_install_it(self) -> None:
        # rustup downloads a missing toolchain when a program of it is started, unless RUSTUP_AUTO_INSTALL is 0.
        with tempfile.TemporaryDirectory() as tmp:
            rustc = Path(tmp) / "rustc"
            rustc.write_text(f'#!/bin/sh\n[ "$RUSTUP_AUTO_INSTALL" = 0 ] || touch "{tmp}/installed"\necho "{tmp}"\n', encoding="utf-8")
            rustc.chmod(0o755)
            with mock.patch.dict(os.environ, {"PATH": f"{tmp}{os.pathsep}{os.environ['PATH']}"}):
                self.assertTrue(check.has_rust_target("some-target", "1.2.3"))
            self.assertFalse((Path(tmp) / "installed").exists())


class TableTests(unittest.TestCase):
    def test_entries_are_consistent(self) -> None:
        seen: set[str] = set()
        for entry in check.CHECKS:
            with self.subTest(entry.name):
                self.assertNotIn(entry.name, seen)
                self.assertLessEqual(set(entry.after), seen, "dependencies come first")
                self.assertLessEqual(set(entry.needs), check.TOOLS.keys())
                seen.add(entry.name)
                for step in entry.steps or check.unit_test_steps(check.REPO, check.CHECKS):
                    self.assertTrue((check.REPO / step.cwd).is_dir(), step)
                    if step.argv[0] == sys.executable:
                        self.assertTrue((check.REPO / step.cwd / step.argv[1]).is_file(), step)

    def test_every_test_file_runs_once(self) -> None:
        files = {p.resolve() for pattern in check.TEST_GLOBS for p in check.REPO.glob(pattern)}
        self.assertIn(Path(__file__).resolve(), files)
        steps = [s for c in check.CHECKS for s in c.steps or check.unit_test_steps(check.REPO, check.CHECKS)]
        used = [(check.REPO / s.cwd / a).resolve() for s in steps for a in s.argv if Path(a).name.startswith("test_")]
        self.assertEqual(sorted(used), sorted(files))

    def test_every_test_file_runs_on_github(self) -> None:
        workflows = "".join(p.read_text(encoding="utf-8") for p in (check.REPO / ".github" / "workflows").glob("*.yml"))
        files = {p.name for pattern in check.TEST_GLOBS for p in check.REPO.glob(pattern)}
        self.assertEqual([], sorted(name for name in files if not re.search(rf"python3 \S*/{re.escape(name)}\b", workflows)))

    def test_test_file_named_by_a_check_is_not_a_unit_test(self) -> None:
        own = check.Check("own", "", (check.py("scripts/test_check.py"),))
        names = [step.argv[1] for step in check.unit_test_steps(check.REPO, [own])]
        self.assertNotIn("scripts/test_check.py", names)
        self.assertIn("scripts/test_check_layout.py", names)


if __name__ == "__main__":
    unittest.main()
