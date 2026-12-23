#!/usr/bin/env python3
"""Checks the layout rules of the repository that need no Lean and no build.

- every package pins the same Lean toolchain as the repository root;
- `silicon/` does not depend on the operating system, in its lakefile or in an import;
- `isa/PhysProofISA/ConstTime.lean` imports only PhysProofISA modules, and its shim
  `os/PhysProofOS/ConstTime.lean` imports only that module;
- no proof package has Mathlib in its manifest.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PROOF_PACKAGES = ("isa", "os", "silicon", "integration")
ALL_PACKAGES = (*PROOF_PACKAGES, "os-aeneas")
OS_NAMES = ("../os", "PhysProofOS", "LeanOS")

_IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.MULTILINE)


def imports(path: Path) -> list[str]:
    return _IMPORT.findall(path.read_text(encoding="utf-8"))


def problems(repo: Path) -> list[str]:
    """Every violated rule, as one line of text. A file that a rule needs must exist."""
    found: list[str] = []

    def read(rel: str) -> str:
        path = repo / rel
        if not path.is_file():
            found.append(f"missing file: {rel}")
            return ""
        return path.read_text(encoding="utf-8")

    root_toolchain = read("lean-toolchain")
    for pkg in ALL_PACKAGES:
        if (repo / pkg / "lean-toolchain").is_symlink():
            found.append(f"{pkg}/lean-toolchain is a symlink; it must be a plain file")
        elif read(f"{pkg}/lean-toolchain") != root_toolchain:
            found.append(f"{pkg}/lean-toolchain differs from the root lean-toolchain")

    lakefile = read("silicon/lakefile.toml")
    found += [f"silicon/lakefile.toml mentions {name}" for name in OS_NAMES if name in lakefile]
    for path in sorted((repo / "silicon" / "PhysProofSoC").rglob("*.lean")):
        bad = [m for m in imports(path) if m.split(".")[0] in OS_NAMES]
        found += [f"{path.relative_to(repo).as_posix()} imports {m}" for m in bad]

    if read("isa/PhysProofISA/ConstTime.lean"):
        mods = imports(repo / "isa/PhysProofISA/ConstTime.lean")
        if not mods or any(not m.startswith("PhysProofISA.") for m in mods):
            found.append(f"isa/PhysProofISA/ConstTime.lean must import only PhysProofISA modules, found {mods}")
    if read("os/PhysProofOS/ConstTime.lean"):
        mods = imports(repo / "os/PhysProofOS/ConstTime.lean")
        if mods != ["PhysProofISA.ConstTime"]:
            found.append(f"os/PhysProofOS/ConstTime.lean must import only PhysProofISA.ConstTime, found {mods}")

    for pkg in PROOF_PACKAGES:
        # Lake writes no manifest for isa/, which has no dependencies.
        if pkg == "isa" and not (repo / "isa/lake-manifest.json").is_file():
            continue
        if "mathlib" in read(f"{pkg}/lake-manifest.json").lower():
            found.append(f"{pkg}/lake-manifest.json contains Mathlib")
    return found


def main() -> int:
    found = problems(REPO)
    for line in found:
        print(f"LAYOUT ERROR: {line}", file=sys.stderr)
    if not found:
        print(f"Layout OK: toolchain parity in {len(ALL_PACKAGES)} packages, silicon/ without os/, ConstTime imports, no Mathlib")
    return 1 if found else 0


if __name__ == "__main__":
    raise SystemExit(main())
