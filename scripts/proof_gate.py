#!/usr/bin/env python3
"""Check every compiled proof of the `isa`, `os`, `silicon` and `integration` packages.

Every Lean file must belong to a build target, see `scripts/lean_packages.py`. Then, for each package
and for every module that its lakefile builds (not for a list of names):

  1. The build must be up to date, so that the sources and the compiled proofs agree.
  2. `scripts/audit_env.lean` reads all constants and rejects axioms other than `propext`,
     `Classical.choice` and `Quot.sound`. This finds `sorry`, `native_decide` and custom axioms.
  3. `leanchecker`, which ships with Lean, sends all declarations to the kernel again. This finds
     proofs that were added without a kernel check, for example with `debug.skipKernelTC`.

Both checks are needed: a proof the kernel never saw can report no axioms, and the kernel accepts a
proof that uses `sorry`. `scripts/test_proof_gate.py` keeps forged proofs that must be rejected.

Usage:  python3 scripts/proof_gate.py --build            # build, then check all packages
        python3 scripts/proof_gate.py --pkg isa --pkg os # check what is already built
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import lean_packages
from run_epistemic_sweep import find_lake

REPO_ROOT = Path(__file__).resolve().parent.parent
AUDIT_LEAN = Path(__file__).resolve().parent / "audit_env.lean"
MODULE_LINE_RE = re.compile(r"^module (\S+) constants=(\d+) theorems=(\d+) imports=(\S*)$", re.M)
TIMEOUT_S = 900


class GateError(Exception):
    """A package that must not pass."""


def run(cmd: list[str], cwd: Path) -> str:
    """Output of a command that has to succeed."""
    try:
        proc = subprocess.run(
            cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace",
            timeout=TIMEOUT_S,
        )
    except subprocess.TimeoutExpired:
        raise GateError(f"timeout after {TIMEOUT_S} s: {' '.join(cmd)}") from None
    if proc.returncode != 0:
        raise GateError(f"exit code {proc.returncode}: {' '.join(cmd[:5])} ...\n{proc.stdout.strip()}")
    return proc.stdout


def audit_axioms(pkg_dir: Path, modules: list[str]) -> dict[str, tuple[int, int, list[str]]]:
    """Audit `modules` and what they import. Returns {module: (constants, theorems, imports)}."""
    out = run([find_lake(), "env", "lean", "--run", str(AUDIT_LEAN), *modules], pkg_dir)
    counts = {m: (int(c), int(t), i.split(",")) for m, c, t, i in MODULE_LINE_RE.findall(out)}
    missing = set(modules) - counts.keys()
    if missing or "Axiom audit PASSED" not in out:
        raise GateError(f"the axiom audit did not report on {sorted(missing) or 'its result'}:\n{out.strip()}")
    if not sum(counts[m][1] for m in modules):
        raise GateError(f"no theorems in {', '.join(modules)}")
    return counts


def check_imports(counts: dict[str, tuple[int, int, list[str]]]) -> None:
    """Apply the import rules to the imports stored in the compiled modules, not to the source text."""
    allowed = {module for modules, _ in lean_packages.IMPORT_EXCEPTIONS.values() for module in modules}
    for module, (_, _, imports) in counts.items():
        for name in imports:
            if name.split(".")[0] not in lean_packages.PROOF_IMPORT_ROOTS and name not in allowed:
                raise GateError(f"{module} imports {name}, which a proof package may not import")


def replay_kernel(pkg_dir: Path, modules: list[str], jobs: int = 1) -> None:
    """Type-check all declarations of `modules` again. Their imports are trusted, not checked."""

    def replay(module: str) -> str | None:
        try:
            # A module name also selects the modules below it. That costs time but skips nothing.
            out = run([find_lake(), "env", "leanchecker", "--verbose", module], pkg_dir)
        except GateError as err:
            return str(err)
        return None if f"replaying {module}\n" in out else f"leanchecker did not replay {module}:\n{out.strip()}"

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        failures = [f for f in pool.map(replay, modules) if f]
    if failures:
        raise GateError("\n".join(failures))


def check_package(root: Path, pkg: str, *, build: bool, jobs: int) -> str:
    """Run all checks on one package. Returns a summary line, or raises GateError."""
    pkg_dir = root / pkg
    modules = lean_packages.built_modules(root, pkg)
    if not modules:
        raise GateError("the lakefile builds no modules")
    try:
        run([find_lake(), "build", *([] if build else ["--no-build"])], pkg_dir)
    except GateError as err:
        raise GateError(f"{err}\nThe package does not build or is out of date; try `--build`.") from None

    start = time.monotonic()
    counts = audit_axioms(pkg_dir, modules)
    known = {m for p in lean_packages.PROOF_PACKAGES for m in lean_packages.built_modules(root, p)}
    if stray := counts.keys() - known:
        raise GateError(f"modules from outside the proof packages: {', '.join(sorted(stray))}")
    check_imports(counts)
    audited = time.monotonic()
    replay_kernel(pkg_dir, [m for m in modules if counts[m][0]], jobs)
    return (
        f"{len(modules)} modules, {sum(counts[m][0] for m in modules)} constants, "
        f"{sum(counts[m][1] for m in modules)} theorems "
        f"(axiom audit {audited - start:.1f} s, kernel replay {time.monotonic() - audited:.1f} s)"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit axioms and replay the kernel for every built module")
    parser.add_argument("--pkg", action="append", choices=lean_packages.PROOF_PACKAGES, help="repeatable, default all. The kernel replay trusts the imports, so check the dependencies too")
    parser.add_argument("--build", action="store_true", help="run `lake build` first instead of requiring a fresh build")
    parser.add_argument("--jobs", type=int, default=2, help="kernel replays at a time; the largest one needs about 5 GB")
    args = parser.parse_args()

    problems = lean_packages.scan_packages(REPO_ROOT)
    for problem in problems:
        print(f"[packages] FAILED: {problem}", file=sys.stderr)
    failed = bool(problems)
    for pkg in args.pkg or lean_packages.PROOF_PACKAGES:
        try:
            print(f"[{pkg}] PASSED: {check_package(REPO_ROOT, pkg, build=args.build, jobs=args.jobs)}", flush=True)
        except GateError as err:
            failed = True
            print(f"[{pkg}] FAILED: {err}", file=sys.stderr, flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
