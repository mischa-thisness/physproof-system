#!/usr/bin/env python3
"""Checks the crate boundary of `metal/` with Cargo and rustc instead of text patterns.

- Every manifest under metal/ belongs to tcb/, synth/, integration/ or experimental/.
- Every dependency, in every table and for every target, is a path inside metal/.
- No crate in tcb/ depends on a crate outside tcb/.
- The library crates in tcb/ start with `#![forbid(unsafe_code)]`, so that rustc enforces it for every
  target and feature, and they compile here while rustc forbids unsafe code. `vm-stage0` is left out:
  it programs the hardware registers.

Not checked: Rust source that a crate in tcb/ takes from another directory with `#[path]` or `include!`.

`check_trust_surface.py` looks for the same rules in the text of the files, without Cargo.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parent.parent
GROUPS = {"tcb", "synth", "integration", "experimental"}
UNSAFE_CRATES = {"vm-stage0"}


def cargo(*args: str, cwd: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["cargo", *args], cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def read_crates(metal: Path) -> tuple[dict[Path, dict[str, Any]], list[str]]:
    """Every package under `metal` as Cargo reads it, by directory, and the problems found on the way."""
    crates: dict[Path, dict[str, Any]] = {}
    found: list[str] = []
    for manifest in sorted(metal.rglob("Cargo.toml")):
        rel = manifest.relative_to(metal)
        if "target" in rel.parts:
            continue
        if rel.parts != ("Cargo.toml",) and (len(rel.parts) != 3 or rel.parts[0] not in GROUPS):
            found.append(f"metal/{rel.as_posix()} is not a crate of {', '.join(sorted(GROUPS))}")
        res = cargo("metadata", "--no-deps", "--offline", "--format-version", "1", "--manifest-path", str(manifest), cwd=metal)
        if res.returncode != 0:
            found.append(f"cargo cannot read metal/{rel.as_posix()}: {res.stderr.strip()}")
            continue
        for package in json.loads(res.stdout)["packages"]:
            crates[Path(package["manifest_path"]).resolve().parent] = package
    return crates, found


def dependency_problems(metal: Path, crates: dict[Path, dict[str, Any]]) -> list[str]:
    found = []
    for directory, package in crates.items():
        for dep in package["dependencies"]:
            if dep["source"] is not None or not dep.get("path"):
                found.append(f"{package['name']} depends on {dep['name']} from {dep['source']}; metal/ has no external dependencies")
                continue
            path = Path(dep["path"]).resolve()
            if path not in crates:
                found.append(f"{package['name']} depends on {dep['name']}, which is outside metal/")
            elif directory.parent == metal / "tcb" and path.parent != metal / "tcb":
                found.append(f"{package['name']} is in tcb/ but depends on {path.relative_to(metal).as_posix()}")
    return found


def forbids_unsafe_code(source: str) -> bool:
    """`#![forbid(unsafe_code)]` is among the plain attributes in the first lines, where it cannot be part of a comment."""
    return re.match(r"(?:#!\[\w+(?:\(\w+\))?\]\n|\n)*#!\[forbid\(unsafe_code\)\]\n", source) is not None


def unsafe_problems(metal: Path, crates: dict[Path, dict[str, Any]]) -> list[str]:
    checked = [p for d, p in crates.items() if d.parent == metal / "tcb" and p["name"] not in UNSAFE_CRATES]
    names = [p["name"] for p in checked]
    if not names:
        return ["no library crates in metal/tcb/"]
    # The compiler below sees only the code for this machine, without e.g. `#[cfg(target_arch = "riscv64")]`.
    roots = [Path(t["src_path"]) for p in checked for t in p["targets"] if not {"test", "bench", "example", "custom-build"} & set(t["kind"])]
    found = [f"{root.relative_to(metal.parent).as_posix()} does not start with `#![forbid(unsafe_code)]`" for root in roots if not forbids_unsafe_code(root.read_text(encoding="utf-8"))]
    # `-F` cannot be undone by an `allow` in the source. Its own target directory keeps the flags
    # from rebuilding everything else.
    env = {**os.environ, "RUSTFLAGS": "-F unsafe_code", "CARGO_TARGET_DIR": str(metal / "target" / "forbid-unsafe")}
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    packages = [arg for name in names for arg in ("-p", name)]
    res = cargo("check", "--lib", "--all-features", "--offline", *packages, cwd=metal, env=env)
    if res.returncode != 0:
        found.append(f"metal/tcb/ does not compile with `-F unsafe_code`:\n{res.stderr.strip()}")
    return found


def problems(metal: Path) -> tuple[int, list[str]]:
    """Number of crates, and every violated rule as text."""
    metal = metal.resolve()
    crates, found = read_crates(metal)
    # An unexpected dependency must not be compiled, so the compiler runs only if there is none.
    found += dependency_problems(metal, crates)
    return len(crates), found or unsafe_problems(metal, crates)


def main() -> int:
    count, found = problems(REPO / "metal")
    for line in found:
        print(f"METAL ERROR: {line}", file=sys.stderr)
    if not found:
        print(f"metal/ OK: {count} crates, only path dependencies, tcb/ closed and without unsafe code except in {', '.join(sorted(UNSAFE_CRATES))}")
    return 1 if found else 0


if __name__ == "__main__":
    raise SystemExit(main())
