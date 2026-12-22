#!/usr/bin/env python3
"""Unit tests for scripts/publish_release.py with a stand-in for the GitHub CLI."""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import export_proofs as ep  # noqa: E402
import publish_release as pr  # noqa: E402

COMMIT = "a" * 40
SPECS = [{"key": "k1", "zero_axioms": True}, {"key": "k2"}]


class PublishReleaseTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        (root / "lean-toolchain").write_text("leanprover/lean4:v9.8.7\n", encoding="utf-8")
        self.assets = root / "assets"
        self.assets.mkdir()
        rows, sums = [], []
        for spec in SPECS:
            data = spec["key"].encode()
            digest = hashlib.sha256(data).hexdigest()
            (self.assets / f"{spec['key']}.ndjson.gz").write_bytes(data)
            sums.append(f"{digest}  {spec['key']}.ndjson.gz\n")
            rows.append({"key": spec["key"], "status": "PASS", "arithmetic": {"gz_sha256": digest}})
        (self.assets / "SHA256SUMS.txt").write_text("".join(sums), encoding="utf-8")
        self.write("wasm-gate-report.json", {"passed": True, "failures": [], "proofs": rows})
        self.write("proofs.json", {"schema": "ppl-proofs-v1", "proofs": SPECS})
        self.manifest = {"engine": "nanoda", "exporter": "lean4export 3.1.0 (Lean v9.8.7)", "proof_count": 2, "proofs": SPECS}
        self.write("system-proofs.json", self.manifest)
        for patch in (mock.patch.object(ep, "SYSTEM_PROOFS", SPECS), mock.patch.object(ep, "REPO_ROOT", root)):
            patch.start()
            self.addCleanup(patch.stop)

    def write(self, name: str, doc: object) -> None:
        (self.assets / name).write_text(json.dumps(doc), encoding="utf-8")

    def publish(self, *options: str, tag: str = "v1.2.3", tagged: str | None = None, assets: list | None = None) -> list[str] | None:
        """Run the script; returns the `gh` command that changes the release. `tagged` and `assets` describe GitHub."""
        changes: list[list[str]] = []

        def gh(command: list[str], **_: object) -> subprocess.CompletedProcess:
            self.assertEqual(command[0], "gh")
            if command[1] == "api":
                answer = (0, f"{tagged}\n", "") if tagged else (1, "", "gh: No commit found for SHA: tags/v1.2.3 (HTTP 422)")
            elif command[1:3] == ["release", "view"]:
                answer = (1, "", "release not found") if assets is None else (0, json.dumps({"assets": assets}), "")
            else:
                changes.append(command[1:])
                answer = (0, "", "")
            return subprocess.CompletedProcess(command, *answer)

        argv = ["--tag", tag, "--commit", COMMIT, "--repo", "o/r", "--assets", str(self.assets), *options]
        self.changes = changes
        with mock.patch.object(pr.subprocess, "run", side_effect=gh), contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(pr.main(argv), 0)
        self.assertLessEqual(len(changes), 1)
        return changes[0] if changes else None

    def refused(self, message: str, **kwargs: object) -> None:
        with self.assertRaisesRegex(RuntimeError, message):
            self.publish(**kwargs)
        self.assertEqual(self.changes, [])

    def test_new_release_is_created_for_the_verified_commit(self) -> None:
        command = self.publish()
        self.assertEqual(command[:3], ["release", "create", "v1.2.3"])
        self.assertEqual(command[command.index("--target") + 1], COMMIT)
        self.assertEqual({pathlib.Path(a).name for a in command if a.startswith(str(self.assets))}, {p.name for p in self.assets.iterdir()})
        notes = command[command.index("--notes") + 1]
        self.assertIn(f"2 proof closures of commit {COMMIT}, exported with lean4export 3.1.0 (Lean v9.8.7)", notes)
        self.assertIn("1 closures use no axioms", notes)

    def test_release_without_assets_is_filled(self) -> None:
        command = self.publish(tagged=COMMIT, assets=[])
        self.assertEqual(command[:3], ["release", "upload", "v1.2.3"])
        self.assertNotIn("--clobber", command)

    def test_release_with_assets_is_not_changed(self) -> None:
        self.refused("already has assets", tagged=COMMIT, assets=[{"name": "k1.ndjson.gz"}])

    def test_tag_of_another_commit_is_refused(self) -> None:
        self.refused("points to b{40}", tagged="b" * 40)

    def test_invalid_tag_is_refused(self) -> None:
        for tag in ("", "main", "v1.2", "v1.2.3 --draft", "v1.2.3\n"):
            with self.subTest(tag):
                self.refused("not a release tag", tag=tag)

    def test_dry_run_changes_nothing(self) -> None:
        self.assertIsNone(self.publish("--dry-run"))

    def test_unknown_error_of_gh_is_not_taken_for_a_missing_release(self) -> None:
        failed = subprocess.CompletedProcess([], 1, "", "error connecting to api.github.com")
        with mock.patch.object(pr.subprocess, "run", return_value=failed), self.assertRaisesRegex(RuntimeError, "error connecting"):
            pr.gh("release", "view", absent="release not found")

    def test_incomplete_or_changed_assets_are_refused(self) -> None:
        self.write("system-proofs.json", {**self.manifest, "proof_count": 1, "proofs": SPECS[:1]})
        self.refused("lists 1 closures")
        self.write("system-proofs.json", {**self.manifest, "exporter": "lean4export 3.1.0 (Lean v9.8.6)"})
        self.refused("lean-toolchain says v9.8.7")
        (self.assets / "k2.ndjson.gz").write_bytes(b"other")
        self.refused("SHA-256 mismatch")

    def test_file_that_no_gate_has_checked_is_refused(self) -> None:
        (self.assets / "k3.ndjson.gz").write_bytes(b"from an earlier export")
        self.refused("k3.ndjson.gz")

    def test_workflow_uses_this_script_and_has_no_default_tag(self) -> None:
        text = (SCRIPTS_DIR.parent / ".github" / "workflows" / "ci-proofs.yml").read_text(encoding="utf-8")
        self.assertIn("python3 scripts/publish_release.py", text)
        self.assertNotIn("--clobber", text)
        release_tag = text.split("      release_tag:\n", 1)[1].split("\n\n", 1)[0]
        self.assertNotRegex(release_tag, re.compile(r"default:\s*\"?v"))


if __name__ == "__main__":
    unittest.main()
