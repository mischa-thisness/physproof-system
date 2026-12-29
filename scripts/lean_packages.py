#!/usr/bin/env python3
"""Which Lean modules each package builds, read from its lakefile and import headers.

`check_trust_surface.py` uses this to reject files that no build reaches, imports that a proof
package does not need, and lakefile settings that could switch off proof checking.
`proof_gate.py` uses it to know which modules it must audit and replay.
"""
from __future__ import annotations

import json
import re
import subprocess
import tempfile
import tomllib
from fnmatch import fnmatch
from pathlib import Path

# Path dependencies of the packages that hold the proofs. They must not depend on anything else.
PROOF_PACKAGE_REQUIRES: dict[str, dict[str, str]] = {
    "isa": {},
    "os": {"PhysProofISA": "../isa"},
    "silicon": {"PhysProofISA": "../isa"},
    "integration": {"PhysProofISA": "../isa", "PhysProofOS": "../os", "PhysProofSoC": "../silicon"},
}
PROOF_PACKAGES = tuple(PROOF_PACKAGE_REQUIRES)
# The Aeneas bridge needs Mathlib and is built by its own CI job.
AENEAS_PACKAGE = "os-aeneas"
AENEAS_REQUIRES = {"mathlib", "PhysProofISA", "aeneas"}
LEAN_PACKAGES = (*PROOF_PACKAGES, AENEAS_PACKAGE)

# Every key a lakefile may contain, by table. Lake has many more, and several of them can switch off
# proof checking (`leanOptions`, `moreLeanArgs`, `weakLeanArgs`, `plugins`) or move the sources
# somewhere else (`srcDir`, `globs`), so an unknown key is an error rather than a warning.
LAKEFILE_KEYS: dict[str, set[str]] = {
    "": {"name", "version", "defaultTargets", "require", "lean_lib", "lean_exe"},
    "lean_lib": {"name", "roots"},
    "lean_exe": {"name", "root"},
}
AENEAS_REQUIRE_KEYS = {"name", "path", "git", "scope", "rev", "subDir"}

# First component of the modules a file may import. `Lean` and `Lake` are left out on purpose:
# they give a proof file access to the elaborator and the environment, for example to add a
# declaration while `debug.skipKernelTC` is set.
PROOF_IMPORT_ROOTS = {"Init", "Std", "PhysProofISA", "PhysProofOS", "PhysProofSoC", "PhysProofSystem"}
IMPORT_ROOTS: dict[str, set[str]] = {
    **{pkg: PROOF_IMPORT_ROOTS for pkg in PROOF_PACKAGES},
    AENEAS_PACKAGE: {"Init", "Std", "Aeneas", "PhysProofISA", "PhysProofOS"},
}
# Further imports of single files: {repository path: ({module, ...}, reason)}.
IMPORT_EXCEPTIONS: dict[str, tuple[set[str], str]] = {}

# Lean files that no package builds. Each pattern must match at least one file.
UNBUILT_LEAN_FILES: list[tuple[str, str]] = [
    (
        r"silicon/PhysProofSoC/Mutants/Mutant\d\d_\w+\.lean",
        "RTL mutants: they must not compile, and silicon/scripts/soc_loop.py checks that",
    ),
    (r"scripts/epistemic_gate_core\.lean", "elaborated by scripts/run_epistemic_sweep.py"),
    (r"scripts/audit_env\.lean", "run by scripts/proof_gate.py"),
    (r"os/scripts/stage3_nop_sweep\.lean", "test program without theorems, run by ci-os.yml"),
    (r"silicon/PhysProofSoC/LockstepTrace\.lean", "test program without theorems, built and run by scripts/lockstep/lockstep.py"),
    (r"silicon/PhysProofSoC/EmitCore64\.lean", "prints the Verilog of Core64, built and run by silicon/scripts/core_lockstep.py"),
    (r"silicon/PhysProofSoC/EmitCore64Irq\.lean", "prints the Verilog of Core64Irq, built and run by silicon/scripts/core_irq_lockstep.py"),
    (r"silicon/PhysProofSoC/EmitCore64Clint\.lean", "prints the Verilog of Core64Clint, built and run by silicon/scripts/core_clint_lockstep.py"),
    (r"integration/PhysProofSystem/EmitKernelRoms\.lean", "exports verified Stage-3 kernel ROMs as JSON, built and run by silicon/scripts/core_kernel_verilog.py"),
    (r"silicon/PhysProofSoC/ClintTrace\.lean", "test program without theorems, built and run by ci-silicon.yml"),
]

_TRIVIA_RE = re.compile(r"\s+|--[^\n]*")
_IDENT_PART = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
_TOKEN_RE = re.compile(rf"{_IDENT_PART}(?:\.{_IDENT_PART})*")


def _skip_trivia(src: str, i: int) -> int:
    """Index of the first character at or after `i` that is not white space or a comment."""
    while i < len(src):
        if m := _TRIVIA_RE.match(src, i):
            i = m.end()
        elif src.startswith("/-", i):
            depth, i = 1, i + 3  # Lean skips the character after the first `/-` as well
            while depth and i < len(src):
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            break
    return i


def header_imports(src: str) -> list[str]:
    """Modules named in the import header of a Lean file, which ends at the first other token."""
    imports: list[str] = []
    after_import = False
    i = 0
    src = src.removeprefix("\ufeff")
    while m := _TOKEN_RE.match(src, _skip_trivia(src, i)):
        token, i = m.group(0), m.end()
        if after_import:
            if token != "all":
                imports.append(re.sub("[«»]", "", token))
                after_import = False
        elif token == "import":
            after_import = True
        elif token not in ("module", "prelude", "public", "private", "meta"):
            break
    return imports


def repo_files(root: Path, name_pattern: str) -> list[str]:
    """Paths, relative to `root`, of the files that are tracked or that git would offer to add."""
    git = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
        capture_output=True,
        text=True,
    )
    if git.returncode == 0:
        paths = [Path(p) for p in git.stdout.split("\0") if p and (root / p).is_file()]
    else:  # not a git checkout
        paths = [p.relative_to(root) for p in root.rglob("*") if p.is_file()]
    return sorted(p.as_posix() for p in paths if fnmatch(p.name, name_pattern) and ".lake" not in p.parts)


def load_lakefile(root: Path, pkg: str) -> dict:
    return tomllib.loads((root / pkg / "lakefile.toml").read_text(encoding="utf-8"))


def _module_path(pkg: str, module: str) -> str:
    return f"{pkg}/{module.replace('.', '/')}.lean"


def built_modules(root: Path, pkg: str) -> list[str]:
    """Modules of `pkg` that a plain `lake build` compiles: its default targets and what they import."""
    lake = load_lakefile(root, pkg)
    roots_of = {lib["name"]: lib.get("roots", [lib["name"]]) for lib in lake.get("lean_lib", [])}
    roots_of |= {exe["name"]: [exe.get("root", exe["name"])] for exe in lake.get("lean_exe", [])}
    # Lake builds an imported module only if a root is a prefix of its name.
    prefixes = tuple(f"{root_module}." for roots in roots_of.values() for root_module in roots)
    todo = [m for target in lake.get("defaultTargets", []) for m in roots_of.get(target, [target])]
    found: set[str] = set()
    while todo:
        module = todo.pop()
        path = root / _module_path(pkg, module)
        if module in found or not f"{module}.".startswith(prefixes) or not path.is_file():
            continue
        found.add(module)
        todo += header_imports(path.read_text(encoding="utf-8"))
    return sorted(found)


def scan_lakefiles(root: Path) -> list[str]:
    """Reject lakefile content outside the allow-lists above, and lakefiles outside the packages."""
    findings: list[str] = []
    for rel in set(repo_files(root, "lakefile.*")) - {f"{pkg}/lakefile.toml" for pkg in LEAN_PACKAGES}:
        findings.append(f"{rel}: only {', '.join(LEAN_PACKAGES)} may have a lakefile, and only in TOML")
    for pkg in LEAN_PACKAGES:
        rel_lake = f"{pkg}/lakefile.toml"
        if not (root / rel_lake).is_file():
            findings.append(f"{rel_lake}: missing")
            continue
        lake = load_lakefile(root, pkg)
        for table, allowed in LAKEFILE_KEYS.items():
            for entry in lake.get(table, []) if table else [lake]:
                for key in sorted(entry.keys() - allowed):
                    where = f"[[{table}]] " if table else ""
                    findings.append(f"{rel_lake}: lakefile setting `{where}{key}` is not on the allow-list")
        requires = lake.get("require", [])
        if pkg == AENEAS_PACKAGE:
            for req in requires:
                if req.get("name") not in AENEAS_REQUIRES or req.keys() - AENEAS_REQUIRE_KEYS:
                    findings.append(f"{rel_lake}: dependency {req} is not on the allow-list")
            continue
        allowed_deps = PROOF_PACKAGE_REQUIRES[pkg]
        for req in requires:
            if req != {"name": req.get("name"), "path": allowed_deps.get(req.get("name"))}:
                findings.append(f"{rel_lake}: dependency {req} is not on the allow-list")
        # Lake follows the manifest, so it must point at the same directories as the lakefile, and it
        # must not name another configuration file for them.
        manifest = root / pkg / "lake-manifest.json"
        if manifest.is_file():
            for dep in json.loads(manifest.read_text(encoding="utf-8")).get("packages", []):
                name = dep.get("name")
                source = (dep.get("type"), dep.get("dir"), dep.get("configFile", "lakefile.toml"))
                if name not in allowed_deps or source != ("path", allowed_deps[name], "lakefile.toml"):
                    findings.append(f"{pkg}/lake-manifest.json: dependency `{name}` is not on the allow-list")
    return findings


def scan_imports(root: Path) -> list[str]:
    """Reject imports that the package of the file does not need."""
    findings: list[str] = []
    for rel in repo_files(root, "*.lean"):
        allowed = IMPORT_ROOTS.get(rel.split("/")[0])
        if allowed is None:
            continue  # scripts/, or a file that scan_unbuilt_files rejects
        extra = IMPORT_EXCEPTIONS.get(rel, (set(), ""))[0]
        for module in header_imports((root / rel).read_text(encoding="utf-8")):
            if module.split(".")[0] not in allowed and module not in extra:
                findings.append(f"{rel}: `import {module}` is not allowed in this package")
    for rel in IMPORT_EXCEPTIONS:
        if not (root / rel).is_file():
            findings.append(f"{rel}: listed in IMPORT_EXCEPTIONS but does not exist")
    return findings


def scan_unbuilt_files(root: Path) -> list[str]:
    """Reject Lean files that no default target reaches, because nothing would check their proofs."""
    built = {_module_path(pkg, m) for pkg in LEAN_PACKAGES if (root / pkg / "lakefile.toml").is_file()
             for m in built_modules(root, pkg)}
    findings: list[str] = []
    unused = {pattern for pattern, _ in UNBUILT_LEAN_FILES}
    for rel in repo_files(root, "*.lean"):
        if rel in built:
            continue
        matches = {pattern for pattern, _ in UNBUILT_LEAN_FILES if re.fullmatch(pattern, rel)}
        unused -= matches
        if not matches:
            findings.append(
                f"{rel}: no default target of a lakefile reaches this file, so nothing checks it. Add it to "
                "the lakefile, or to UNBUILT_LEAN_FILES in scripts/lean_packages.py with a reason"
            )
    findings += [f"UNBUILT_LEAN_FILES: no unbuilt file matches `{pattern}`" for pattern in sorted(unused)]
    return findings


def scan_build_outputs(root: Path) -> list[str]:
    """Reject committed Lake build outputs. Lake would use them instead of compiling the sources."""
    git = subprocess.run(["git", "-C", str(root), "ls-files", "-z", "--cached"], capture_output=True, text=True)
    tracked = git.stdout.split("\0") if git.returncode == 0 else []  # else: not a git checkout
    return [f"{rel}: build output of Lake must not be committed" for rel in tracked if ".lake" in Path(rel).parts]


def scan_packages(root: Path) -> list[str]:
    return scan_lakefiles(root) + scan_imports(root) + scan_unbuilt_files(root) + scan_build_outputs(root)


def run_self_test() -> None:
    """Check the rules above against a minimal repository, one change at a time."""
    header = """\ufeffmodule -- import A
/- import B /- import C -/ -/ prelude
public import D.«E» import all F--import G
meta import H'
open Lean import I"""
    assert header_imports(header) == ["D.E", "F", "H'"], header_imports(header)
    # In `/-/` the last character does not start or end anything. Lean skips it.
    for comment in ("/-/", "/-/-/", "/-/- x -/", "/-\n-/", "/-- -/"):
        closed = comment if comment != "/-/" else "/-/ -/"
        assert header_imports(f"{closed} import Lean") == ["Lean"], closed

    libs = {
        "isa": "PhysProofISA",
        "os": "PhysProofOS",
        "silicon": "PhysProofSoC",
        "integration": "PhysProofSystem",
        "os-aeneas": "PhysProofOS",
    }

    def write(root: Path, rel: str, text: str) -> None:
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text(text, encoding="utf-8")

    def append(root: Path, rel: str, text: str) -> None:
        write(root, rel, (root / rel).read_text(encoding="utf-8") + text)

    def commit(root: Path, rel: str, text: str) -> None:
        write(root, rel, text)
        for args in (["init", "-q"], ["add", "-f", rel]):
            subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True)

    def narrow_roots(root: Path, rel: str, text: str) -> None:
        append(root, "os/lakefile.toml", 'roots = ["PhysProofOS.Basic"]\n')
        write(root, "os/PhysProofOS/Basic.lean", "import PhysProofOS.New\n")
        write(root, rel, text)

    def findings_after(rel: str | None = None, text: str = "", edit=write) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for pkg, lib in libs.items():
                write(root, f"{pkg}/lakefile.toml", f'name = "{lib}"\ndefaultTargets = ["{lib}"]\n[[lean_lib]]\nname = "{lib}"\n')
                write(root, f"{pkg}/{lib}.lean", f"import {lib}.Basic\n")
                write(root, f"{pkg}/{lib}/Basic.lean", "import Init\n")
            write(root, "silicon/PhysProofSoC/Mutants/Mutant01_X.lean", "import PhysProofSoC.Basic\n")
            write(root, "silicon/PhysProofSoC/LockstepTrace.lean", "import PhysProofSoC.Basic\n")
            write(root, "silicon/PhysProofSoC/EmitCore64.lean", "import PhysProofSoC.Basic\n")
            write(root, "silicon/PhysProofSoC/EmitCore64Irq.lean", "import PhysProofSoC.Basic\n")
            write(root, "silicon/PhysProofSoC/EmitCore64Clint.lean", "import PhysProofSoC.Basic\n")
            write(root, "integration/PhysProofSystem/EmitKernelRoms.lean", "import PhysProofSystem.Basic\n")
            write(root, "silicon/PhysProofSoC/ClintTrace.lean", "import PhysProofSoC.Basic\n")
            write(root, "os/scripts/stage3_nop_sweep.lean", "import PhysProofOS.Basic\n")
            for script in ("epistemic_gate_core", "audit_env"):
                write(root, f"scripts/{script}.lean", "import Lean\n")
            write(root, ".lake/packages/x/lakefile.lean", "")
            if rel is not None:
                edit(root, rel, text)
            return scan_packages(root)

    assert findings_after() == [], findings_after()
    lakefile_header = 'name = "PhysProofOS"\n[leanOptions]\ndebug.skipKernelTC = true\n'
    manifest = '{"packages": [{"name": "PhysProofISA", "type": "path", "dir": "../elsewhere"}]}'
    other_lakefile = '{"packages": [{"name": "PhysProofISA", "type": "path", "dir": "../isa", "configFile": "x.toml"}]}'
    for expected, args in [
        ("nothing checks it", ("os/PhysProofOS/New.lean", "import Init\n")),
        ("nothing checks it", ("os/PhysProofOS.lean", "import Init\n")),  # drops the import of Basic
        ("nothing checks it", ("crypto/Crypto/Basic.lean", "")),
        ("nothing checks it", ("docs/X.lean", "")),
        ("nothing checks it", ("silicon/PhysProofSoC/Mutants/Helper.lean", "")),
        ("`import Lean` is not allowed", ("os/PhysProofOS/Basic.lean", "import Init import Lean\n")),
        ("`import Lean.Elab.Command` is not allowed", ("isa/PhysProofISA/Basic.lean", "public meta import Lean.Elab.Command\n")),
        ("`import Mathlib.Tactic` is not allowed", ("os/PhysProofOS/Basic.lean", "import Mathlib.Tactic\n")),
        ("may have a lakefile", ("os/lakefile.lean", "")),
        ("may have a lakefile", ("crypto/lakefile.toml", "")),
        ("setting `leanOptions`", ("os/lakefile.toml", lakefile_header)),
        ("setting `[[lean_lib]] moreLeanArgs`", ("os/lakefile.toml", 'moreLeanArgs = ["-Ddebug.skipKernelTC=true"]\n', append)),
        ("setting `[[lean_lib]] leanOptions`", ("os/lakefile.toml", "leanOptions.debug.skipKernelTC = true\n", append)),
        ("setting `[[lean_lib]] plugins`", ("silicon/lakefile.toml", 'plugins = ["x"]\n', append)),
        ("dependency", ("os/lakefile.toml", '[[require]]\nname = "mathlib"\nscope = "leanprover-community"\n', append)),
        ("dependency", ("os/lakefile.toml", '[[require]]\nname = "PhysProofISA"\npath = "../elsewhere"\n', append)),
        ("dependency", ("silicon/lakefile.toml", '[[require]]\nname = "PhysProofOS"\npath = "../os"\n', append)),
        ("dependency `PhysProofISA`", ("os/lake-manifest.json", manifest)),
        ("dependency `PhysProofISA`", ("os/lake-manifest.json", other_lakefile)),
        ("dependency `Other`", ("os/lake-manifest.json", '{"packages": [{"name": "Other", "type": "path", "dir": ""}]}')),
        ("os/PhysProofOS/New.lean: no default target", ("os/PhysProofOS/New.lean", "", narrow_roots)),
        ("build output", ("isa/.lake/build/lib/lean/PhysProofISA/Basic.olean", "", commit)),
    ]:
        hits = findings_after(*args)
        assert any(expected in hit for hit in hits), f"Missed `{expected}` for {args[:2]}: {hits}"
