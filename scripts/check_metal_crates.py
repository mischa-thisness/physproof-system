#!/usr/bin/env python3
"""Checks the crate boundary of `metal/` with Cargo and rustc instead of text patterns.

- Every manifest under metal/ belongs to tcb/, synth/, integration/ or experimental/.
- Every dependency, in every table and for every target, is a path inside metal/.
- No crate in tcb/ depends on a crate outside tcb/.
- The library crates in tcb/ start with `#![forbid(unsafe_code)]`, so that rustc enforces it for every
  target and feature, and they compile here while rustc forbids unsafe code. `vm-stage0` is left out:
  it programs the hardware registers.
- The Rust source of a crate in tcb/ is in the directory of that crate: no `#[path]`, no `include!`, no
  symbolic links, and rustc reads no other file for the library crates. `vm-stage0` embeds some
  `.pcbm` files from integration/ with `include_bytes!`; they are data.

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


_RUST_LITERAL_RE = re.compile(
    r"""(?:\b[bc])?"(?:\\.|[^"\\])*"      # string
    |\b[bc]?r(?P<hashes>\#*)".*?"(?P=hashes)   # raw string
    |(?:\bb)?'(?:\\[^\n][^'\n]*|[^\\'\n])'  # character, not a lifetime
    |//[^\n]*""",
    re.VERBOSE | re.DOTALL,
)


def rust_code(source: str) -> str:
    """`source` without comments, and with `""` in place of every string and character literal."""
    code: list[str] = []
    i = 0
    while i < len(source):
        if source.startswith("/*", i):  # block comments nest
            depth, i = 1, i + 2
            while depth and i < len(source):
                step = {"/*": 1, "*/": -1}.get(source[i : i + 2], 0)
                depth, i = depth + step, i + (2 if step else 1)
            code.append(" ")
        elif m := _RUST_LITERAL_RE.match(source, i):
            code.append(" " if m.group(0).startswith("//") else '""')
            i = m.end()
        else:  # a whole word at a time, so that the `r` in `for"` does not start a raw string
            word = re.compile(r"\w+|.", re.DOTALL).match(source, i)
            code.append(word.group(0))
            i = word.end()
    return "".join(code)


def foreign_source_problems(metal: Path, crates: dict[Path, dict[str, Any]]) -> list[str]:
    """Ways in which a crate in tcb/ can compile Rust source from outside its directory."""
    found = []
    for directory, package in crates.items():
        if directory.parent != metal / "tcb":
            continue
        for target in package["targets"]:
            if not Path(target["src_path"]).resolve().is_relative_to(directory):
                found.append(f"{package['name']} is in tcb/ but its target {target['name']} is {target['src_path']}")
        for path in sorted(directory.rglob("*")):
            rel = path.relative_to(metal.parent).as_posix()
            if "target" in path.relative_to(directory).parts:
                continue
            if path.is_symlink():
                found.append(f"{rel} is a symbolic link; crates in tcb/ contain their own files")
            elif path.suffix == ".rs" and path.is_file():
                code = rust_code(path.read_text(encoding="utf-8"))
                if re.search(r"\binclude\b", code):
                    found.append(f"{rel} uses `include!`; crates in tcb/ contain their own source")
                if re.search(r"#\s*!?\s*\[[^\]]*\bpath\s*=", code):
                    found.append(f"{rel} uses `#[path]`; crates in tcb/ contain their own source")
    return found


def files_read_by_rustc(metal: Path, messages: str) -> dict[str, list[Path]]:
    """For each library that `cargo check --message-format json` reports, the files in its dep-info."""
    files: dict[str, list[Path]] = {}
    for line in messages.splitlines():
        msg = json.loads(line)
        if msg.get("reason") != "compiler-artifact":
            continue
        for name in msg["filenames"]:
            artifact = Path(name)
            dep_info = artifact.with_name(artifact.stem.removeprefix("lib") + ".d")
            first_rule = dep_info.read_text(encoding="utf-8").splitlines()[0].split(": ", 1)[1]
            files[msg["manifest_path"]] = [(metal / f.replace("\\ ", " ")).resolve() for f in re.split(r"(?<!\\) ", first_rule)]
    return files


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
    options = ("--lib", "--all-features", "--offline", "--message-format", "json-render-diagnostics")
    res = cargo("check", *options, *packages, cwd=metal, env=env)
    if res.returncode != 0:
        found.append(f"metal/tcb/ does not compile with `-F unsafe_code`:\n{res.stderr.strip()}")
        return found
    # A macro can hide `include!` from the text search above, but not from the compiler.
    read = files_read_by_rustc(metal, res.stdout)
    for package in checked:
        directory = Path(package["manifest_path"]).resolve().parent
        if package["manifest_path"] not in read:
            found.append(f"rustc does not report which files it reads for {package['name']}")
        for path in read.get(package["manifest_path"], []):
            if not path.is_relative_to(directory):
                found.append(f"{package['name']} is in tcb/ but rustc reads {Path(os.path.relpath(path, metal)).as_posix()} for it")
    return found


def problems(metal: Path) -> tuple[int, list[str]]:
    """Number of crates, and every violated rule as text."""
    metal = metal.resolve()
    crates, found = read_crates(metal)
    # An unexpected dependency must not be compiled, so the compiler runs only if there is none.
    found += dependency_problems(metal, crates)
    found += foreign_source_problems(metal, crates)
    return len(crates), found or unsafe_problems(metal, crates)


def main() -> int:
    count, found = problems(REPO / "metal")
    for line in found:
        print(f"METAL ERROR: {line}", file=sys.stderr)
    if not found:
        print(f"metal/ OK: {count} crates, only path dependencies, tcb/ closed, with its own source and without unsafe code except in {', '.join(sorted(UNSAFE_CRATES))}")
    return 1 if found else 0


if __name__ == "__main__":
    raise SystemExit(main())
