#!/usr/bin/env python3
"""Unit tests for silicon/scripts/sky130_needed.py."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import sky130_needed as sn  # noqa: E402
import soc_loop as sl  # noqa: E402

SIGNOFF = {"status": "timing_missed", "magic_drc_errors": 0}


class Sky130NeededTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = pathlib.Path(tmp.name)
        self.keep = self.repo / "build" / "kept.json"
        self.git("init", "-q")
        self.first = self.commit("silicon/rtl/physproof_soc.v", "module a; endmodule\n")
        self.commit("os/other.txt", "one\n")

    def git(self, *cmd: str) -> str:
        ident = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"]
        return subprocess.run(["git", "-C", str(self.repo), *ident, *cmd], check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, name: str, text: str) -> str:
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", name)
        return self.git("rev-parse", "HEAD")

    def manifest(self, commit: str) -> dict:
        return {"head_sha": commit, "eda": {"yosys_equiv": {}, "sky130_librelane": SIGNOFF}}

    def run_main(self, event: str, manifest: object = None) -> str:
        out = io.StringIO()
        unchanged = sn.inputs_unchanged
        with (
            mock.patch.object(sn, "fetch_manifest", return_value=manifest),
            mock.patch.object(sn, "inputs_unchanged", lambda base, repo=None: unchanged(base, self.repo)),
            contextlib.redirect_stdout(out),
        ):
            self.assertEqual(sn.main(["--event", event, "--endpoint", "https://example.invalid", "--keep", str(self.keep)]), 0)
        return out.getvalue().strip()

    def test_push_without_a_change_of_the_design_keeps_the_published_section(self) -> None:
        self.assertEqual(self.run_main("push", self.manifest(self.first)), "run_sky130=false")
        self.assertEqual(json.loads(self.keep.read_text(encoding="utf-8")), SIGNOFF)

    def test_an_upload_loses_no_section_that_the_live_file_has_unless_the_job_makes_it_again(self) -> None:
        live = self.manifest(self.first)
        fresh_eda = {"yosys_equiv": {}}  # what soc_loop.py makes itself
        out = self.run_main("push", live)
        uploaded = {**fresh_eda, **sl.kept_signoff(self.keep)}
        self.assertEqual(out, "run_sky130=false")
        self.assertEqual(set(live["eda"]) - set(uploaded), set())

    def test_the_workflow_hands_the_kept_section_to_the_upload(self) -> None:
        text = (sn.REPO / ".github" / "workflows" / "ci-silicon.yml").read_text(encoding="utf-8")
        saved = re.findall(r"sky130_needed\.py .*--keep (\S+)", text)
        used = re.findall(r"--sky130-from ([^\s\"]+)", text)
        self.assertEqual(len(saved), 1)
        self.assertEqual(used, saved)

    def test_change_of_the_design_since_the_published_commit_needs_a_run(self) -> None:
        # The run for this commit was cancelled, and the push after it changes something else.
        self.commit("silicon/rtl/physproof_soc.v", "module b; endmodule\n")
        self.commit("os/other.txt", "two\n")
        self.assertEqual(self.run_main("push", self.manifest(self.first)), "run_sky130=true")
        self.assertFalse(self.keep.exists())

    def test_anything_unclear_needs_a_run(self) -> None:
        without = self.manifest(self.first)
        del without["eda"]["sky130_librelane"]
        for manifest in (None, [], {}, {"eda": None}, without, self.manifest("0" * 40), self.manifest("HEAD"), {"eda": {"sky130_librelane": SIGNOFF}}):
            with self.subTest(manifest=manifest):
                self.assertEqual(self.run_main("push", manifest), "run_sky130=true")
        self.assertFalse(self.keep.exists())

    def test_pull_request_compares_with_its_target_and_keeps_nothing(self) -> None:
        self.assertEqual(self.run_main("pull_request"), "run_sky130=false")
        self.commit("silicon/eda/sky130_guard.json", "{}\n")
        self.assertEqual(self.run_main("pull_request"), "run_sky130=true")
        self.assertFalse(self.keep.exists())

    def test_manual_run_always_hardens(self) -> None:
        self.assertEqual(self.run_main("workflow_dispatch", self.manifest(self.first)), "run_sky130=true")


if __name__ == "__main__":
    unittest.main()
