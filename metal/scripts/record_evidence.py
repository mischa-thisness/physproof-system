#!/usr/bin/env python3
"""Runs a command and records what it did, for `build_metal_status.py`.

    python3 scripts/record_evidence.py cargo-test -- cargo test --workspace --release

prints the output of the command, writes `build/evidence/cargo-test.json` and exits with the exit
code of the command. The record names the source state (commit and local changes under `metal/`) at the
start of the command, so a result from other source is not taken for a result of the present one. If the
source changes while the command runs, nothing is recorded.

Pure Python standard library.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time
from typing import Any

METAL_ROOT = pathlib.Path(__file__).resolve().parent.parent
EVIDENCE_DIR = METAL_ROOT / "build" / "evidence"
SCHEMA = "metal-evidence-v1"

_ANSI = re.compile(r"\x1b\[[0-9;]*m")  # CI sets CARGO_TERM_COLOR=always
_CARGO_TARGET = re.compile(r"^\s*Running .*\((?:.*[/\\])?(?P<name>\w+)-[0-9a-f]{16}(?:\.exe)?\)$")
_CARGO_RESULT = re.compile(r"^test result: \w+\. (\d+) passed; (\d+) failed; (\d+) ignored;")
_CARGO_TEST_OK = re.compile(r"^test (\S+)(?: - should panic)? \.\.\. ok$")


def _git(*args: str) -> bytes | None:
    try:
        proc = subprocess.run(["git", "-C", str(METAL_ROOT), *args], capture_output=True, stdin=subprocess.DEVNULL)
    except OSError:
        return None
    return proc.stdout if proc.returncode == 0 else None


def source_state() -> dict[str, str | None]:
    """The commit, and a hash of the uncommitted changes and new files here (None if there are none).

    Files that Git ignores do not count, such as build results.
    """
    commit = _git("rev-parse", "HEAD")
    changes = _git("diff", "HEAD", "--binary", "--", ".") or b""
    for name in (_git("ls-files", "--others", "--exclude-standard", "-z", "--", ".") or b"").split(b"\0"):
        path = METAL_ROOT / os.fsdecode(name)
        if name:
            changes += name + b"\0" + (path.read_bytes() if path.is_file() else b"")
    return {
        "commit": commit.decode().strip() if commit else None,
        "local_changes_sha256": hashlib.sha256(changes).hexdigest() if changes else None,
    }


def parse_cargo_tests(output: str) -> dict[str, dict[str, Any]]:
    """Results by test program (`smt_suite`, or the crate name for its unit tests) in `cargo test` output."""
    targets: dict[str, dict[str, Any]] = {}
    current: str | None = None
    names: list[str] = []
    for line in _ANSI.sub("", output).splitlines():
        if m := _CARGO_TARGET.match(line):
            current, names = m["name"], []
        elif line.lstrip().startswith("Doc-tests "):
            current = None
        elif m := _CARGO_TEST_OK.match(line):
            names.append(m[1])
        elif (m := _CARGO_RESULT.match(line)) and current:
            entry = targets.setdefault(current, {"passed": 0, "failed": 0, "ignored": 0, "passed_tests": []})
            for key, count in zip(("passed", "failed", "ignored"), m.groups()):
                entry[key] += int(count)
            entry["passed_tests"] += names
            current = None
    return targets


def write_evidence(
    name: str,
    record: dict[str, Any],
    directory: pathlib.Path = EVIDENCE_DIR,
    source_at_start: dict[str, str | None] | None = None,
) -> pathlib.Path | None:
    """Writes the record for the present source, or nothing if it is no longer `source_at_start`."""
    source = source_state()
    if source_at_start is not None and source != source_at_start:
        print(f"ERROR: the source changed during {name}; no result was recorded", file=sys.stderr)
        return None
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / f"{name}.json"
    doc = {"schema": SCHEMA, "name": name, "source": source, **record}
    path.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    return path


def discard_evidence(name: str, directory: pathlib.Path = EVIDENCE_DIR) -> None:
    (directory / f"{name}.json").unlink(missing_ok=True)


def run(name: str, command: list[str], directory: pathlib.Path = EVIDENCE_DIR) -> int:
    discard_evidence(name, directory)
    source = source_state()
    started = dt.datetime.now(dt.timezone.utc)
    t0 = time.monotonic()
    lines: list[str] = []
    try:
        with subprocess.Popen(
            command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace"
        ) as proc:
            assert proc.stdout is not None
            for line in proc.stdout:
                sys.stdout.write(line)
                sys.stdout.flush()
                lines.append(line)
    except OSError as exc:
        print(f"ERROR: cannot run {command[0]}: {exc.strerror}", file=sys.stderr)
        return 127
    record = {
        "command": " ".join(command),
        "exit_code": proc.returncode,
        "started_utc": started.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "elapsed_s": round(time.monotonic() - t0, 1),
        "cargo_tests": parse_cargo_tests("".join(lines)),
    }
    write_evidence(name, record, directory, source)
    return proc.returncode


def main(argv: list[str]) -> int:
    if len(argv) < 3 or argv[1] != "--" or not re.fullmatch(r"[a-z0-9-]+", argv[0]):
        print("usage: record_evidence.py NAME -- COMMAND [ARGUMENT ...]", file=sys.stderr)
        return 2
    return run(argv[0], argv[2:])


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
