#!/usr/bin/env python3
"""Nesting-aware Lean 4 trust-surface escape-hatch ratchet for physproof-system.

Enforces strictly ZERO compiler/kernel escape hatches across all 5 packages
(`isa/`, `os/`, `os-aeneas/`, `silicon/`, `integration/`) and `scripts/*.lean`:
  - `implemented_by`
  - `csimp`
  - `@[extern]` / `attribute [...] extern`
  - Lean `unsafe` declarations/modifiers (ignoring `@[aesop ... unsafe ...]`)
  - `debug.skipKernelTC` / `skipKernelTC`
  - `trustedArith`
  - `native_decide`
  - `enableInitializersExecution`
  - `prelude` header directives (bare, post-comment, `module prelude`, UTF-8 BOM — `lean4#17202`)
  - `mkEmptyEnvironment` / `Kernel.Environment` / `toKernelEnv` (`lean4#17202`)
  - `Lean.ofReduceBool` / `Lean.ofReduceNat` / `Lean.trustCompiler`
  - `addDeclCore` / `doCheck := false` / `setEnv` / `sorryAx`
  - `sorry` / `admit` / `axiom` declarations
  - `decide +native` / `(native := true)` / `bv_decide` / `bv_check`
  - `debug.byAsSorry` / `debug.proofAsSorry` / `debug.terminalTacticsAsSorry`
  - `#eval` / `initialize` / `@[init]` (they run code while the package is built)

Also checks the packages themselves (`scripts/lean_packages.py`): lakefile settings and dependencies
outside an allow-list, imports such as `import Lean` in a proof package, and `.lean` files that no
build target reaches.

These are text checks. They give an early, readable error, but a determined author can get around
them. `scripts/proof_gate.py` checks the compiled proofs.

Uses a nesting-aware Lean 4 lexer that strips `/- ... -/` (incl. nested),
`--` line comments, `"..."` / `r#"..."#` string bodies, Char literals, and
backtick `Name` literals before scanning code. Option names are also searched for in `Name` literals,
because ``withOptions (·.setBool `debug.skipKernelTC true)`` sets an option without `set_option`.
"""
from __future__ import annotations

import argparse
import re
import sys
import tomllib
from pathlib import Path

import lean_packages

PACKAGES = ("isa", "os", "os-aeneas", "silicon", "integration", "metal")

AESOP_ATTR_RE = re.compile(
    r"(?:@\[|\battribute\s*\[)\s*aesop\b(?:[^\[\]\n;]|\[[^\[\]\n;]*\])*\]"
    r"|\badd_aesop_rules\b(?:\s*\([^)\n;]*\)|\s+(?:safe|unsafe|norm|\d+%?|apply|forward|constructors|cases|tactic|simp|destruct|unfold|erule))+"
)
BACKTICK_NAME_LIT_RE = re.compile(
    r"(?<![A-Za-z0-9_'])`+[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
)
PRELUDE_HEADER_RE = re.compile(
    r"\A\ufeff?\s*(?:module\s+)?(?P<kw>prelude)(?![A-Za-z0-9_'₀-₉ₐ-ₓ])"
)
FORBIDDEN_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("implemented_by", re.compile(r"(?<!`)\bimplemented_by\b")),
    ("csimp", re.compile(r"(?<!`)\bcsimp\b")),
    ("@[extern]", re.compile(r"(?:@\[|\battribute\s*\[)(?:[^\[\]\n]|\[[^\[\]\n]*\])*\bextern\b")),
    ("trustedArith", re.compile(r"(?<!`)\btrustedArith\b")),
    ("native_decide", re.compile(r"(?<!`)\bnative_decide\b")),
    ("unsafe", re.compile(r"(?<!`)\bunsafe\b")),
    ("enableInitializersExecution", re.compile(r"(?<!`)\benableInitializersExecution\b")),
    ("prelude", PRELUDE_HEADER_RE),
    ("mkEmptyEnvironment", re.compile(r"(?<!`)\bmkEmptyEnvironment\b")),
    (
        "Kernel.Environment/toKernelEnv",
        re.compile(r"(?<!`)\b(?:Kernel\.Environment|toKernelEnv)\b"),
    ),
    (
        "ofReduceBool/ofReduceNat/trustCompiler",
        re.compile(r"(?<!`)\b(?:_root_\.)?(?:Lean\.)?(?:ofReduceBool|ofReduceNat|trustCompiler)\b"),
    ),
    ("addDeclCore", re.compile(r"(?<!`)\baddDeclCore\b")),
    ("doCheck := false", re.compile(r"\bdoCheck\s*:=\s*false\b")),
    ("setEnv", re.compile(r"(?<!`)\bsetEnv\b")),
    ("sorryAx", re.compile(r"(?<!`)\bsorryAx\b")),
    ("sorry", re.compile(r"(?<!`)\b(?:sorry|admit)\b")),
    ("axiom", re.compile(r"(?<!`)\baxiom\b")),
    ("decide +native", re.compile(r"\+\s*native\b|\bnative\s*:=(?!\s*false\b)")),
    ("bv_decide", re.compile(r"(?<!`)\bbv_(?:decide|check)\b")),
    # These need no `import Lean`. They can overwrite compiled modules or scripts before a gate runs.
    (
        "code run by the build",
        re.compile(r"#eval\b|(?<![`.])\b(?:builtin_)?initialize\b|(?:@\[|\battribute\s*\[)[^\]\n]*\b(?:builtin_)?init\b"),
    ),
]
# Options that skip or fake proofs. These are matched inside `Name` literals too.
FORBIDDEN_OPTIONS: list[tuple[str, re.Pattern[str]]] = [
    ("debug.skipKernelTC", re.compile(r"\b(?:debug\.)?skipKernelTC\b")),
    ("debug.*AsSorry", re.compile(r"\b(?:debug\.)?(?:by|proof|terminalTactics)AsSorry\b")),
]

# CNL-20261209-F1FD Supply-Chain & Copyleft Boundary Firewall (zero waivers):
# Blocks any dependency, submodule, manifest, or code reference to NoCompiler,
# live LGPL SpecFloat.lean, nightly rustc_private, LGPL, or GPL across core repos.
SUPPLY_CHAIN_DENYLIST: list[tuple[str, re.Pattern[str]]] = [
    ("NoCompiler", re.compile(r"\b(?:nullg[-_])?nocompiler\b|h5i-dev/NoCompiler", re.IGNORECASE)),
    ("SpecFloat.lean", re.compile(r"\bSpecFloat\.lean\b", re.IGNORECASE)),
    ("rustc_private", re.compile(r"\brustc_private\b")),
    ("LGPL", re.compile(r"\bLGPL\b", re.IGNORECASE)),
    ("GPL", re.compile(r"\b(?:A?GPL(?:v[23]|-[23](?:\.\d)?)?)\b", re.IGNORECASE)),
]

MANIFEST_FILENAMES = frozenset(
    {
        ".gitmodules",
        "lakefile.toml",
        "lakefile.lean",
        "lake-manifest.json",
        "Cargo.toml",
        "Cargo.lock",
        "rust-toolchain.toml",
    }
)


_CHAR_LIT_RE = re.compile(r"^'(?:\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4}|\\.|[^'\\\n])'")


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ" or (ord(ch) > 127 and not ch.isspace())


def _raw_str_hashes(src: str, pos: int) -> int:
    """Number of `#` in the raw string opener at `pos` (0 for `r"`), or -1 if there is none."""
    n = len(src)
    if pos >= n or src[pos] != "r":
        return -1
    if pos > 0 and (src[pos - 1] == "." or _is_lean_ident_char(src[pos - 1])):
        return -1
    j = pos + 1
    while j < n and src[j] == "#":
        j += 1
    k = j - (pos + 1)
    return k if (j < n and src[j] == '"') else -1


def lex_code_only(src: str) -> str:
    """Return code-only view handling Char literals, raw strings, `{...}` interpolations, and nested comments."""
    n = len(src)
    out: list[str] = []

    def lex_span(i: int, stop_on_rbrace: bool) -> int:
        depth = 0
        brace_depth = 1 if stop_on_rbrace else 0
        while i < n:
            ch = src[i]
            nxt = src[i + 1] if i + 1 < n else ""
            if depth > 0:
                if ch == "/" and nxt == "-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif ch == "-" and nxt == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if ch == "\n" else " ")
                    i += 1
                continue

            if stop_on_rbrace:
                if ch == "{":
                    brace_depth += 1
                    out.append("{")
                    i += 1
                    continue
                if ch == "}":
                    brace_depth -= 1
                    out.append("}")
                    i += 1
                    if brace_depth == 0:
                        return i
                    continue

            if ch == "/" and nxt == "-":
                # Lean skips the character after the first `/-` too, so `/-/- x -/` ends here.
                # In `/--` and `/-!` that character belongs to the opening token.
                depth = 1
                out.append("".join("\n" if c == "\n" else " " for c in src[i : i + 3]))
                i += 3
                continue
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
                continue

            raw_k = _raw_str_hashes(src, i)
            if raw_k >= 0:
                end_tok = '"' + ("#" * raw_k)
                open_len = 2 + raw_k
                out.append('"' + (" " * (open_len - 1)))
                i += open_len
                while i < n:
                    if src.startswith(end_tok, i):
                        out.append((" " * (len(end_tok) - 1)) + '"')
                        i += len(end_tok)
                        break
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
                continue

            if ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
                m_ch = _CHAR_LIT_RE.match(src[i:])
                if m_ch:
                    out.append(" " * len(m_ch.group(0)))
                    i += len(m_ch.group(0))
                    continue

            if ch == '"':
                is_interp = i >= 2 and src[i - 1] == "!" and _is_lean_ident_char(src[i - 2])
                out.append('"')
                i += 1
                while i < n:
                    c2 = src[i]
                    if c2 == "\\" and i + 1 < n:
                        out.append(" \n" if src[i + 1] == "\n" else "  ")
                        i += 2
                    elif c2 == '"':
                        out.append('"')
                        i += 1
                        break
                    elif is_interp and c2 == "{":
                        out.append("{")
                        i = lex_span(i + 1, stop_on_rbrace=True)
                    else:
                        out.append("\n" if c2 == "\n" else " ")
                        i += 1
                continue

            if ch == "«":
                out.append(" ")
                i += 1
                while i < n and src[i] != "»":
                    out.append(src[i])
                    i += 1
                if i < n:
                    out.append(" ")
                    i += 1
                continue

            out.append(ch)
            i += 1
        return i

    lex_span(0, stop_on_rbrace=False)
    return "".join(out)


def mask_backtick_names(code_only: str) -> str:
    """Mask pure Lean `Name` literals (e.g. `` `Lean.ofReduceBool ``) while keeping syntax quotations `` `(...) ``."""
    return BACKTICK_NAME_LIT_RE.sub(lambda m: " " * len(m.group(0)), code_only)


def scan_source(rel: str, src: str) -> list[str]:
    code_with_names = lex_code_only(src)
    code = mask_backtick_names(code_with_names)
    code_no_aesop = AESOP_ATTR_RE.sub(
        lambda m: re.sub(r"\bunsafe\b", "      ", m.group(0)),
        code,
    )
    findings: list[str] = []
    targets = [(label, rx, code_no_aesop if label == "unsafe" else code) for label, rx in FORBIDDEN_PATTERNS]
    targets += [(label, rx, code_with_names) for label, rx in FORBIDDEN_OPTIONS]
    for label, rx, target in targets:
        for m in rx.finditer(target):
            pos = m.start("kw") if "kw" in rx.groupindex else m.start()
            tok = (m.group("kw") if "kw" in rx.groupindex else m.group(0)).strip()
            ln = target.count("\n", 0, pos) + 1
            findings.append(f"{rel}:{ln}: forbidden escape hatch `{label}` (`{tok}`)")
    return findings


def scan_supply_chain_text(rel: str, txt: str) -> list[str]:
    findings: list[str] = []
    for label, rx in SUPPLY_CHAIN_DENYLIST:
        for m in rx.finditer(txt):
            ln = txt.count("\n", 0, m.start()) + 1
            findings.append(f"{rel}:{ln}: forbidden supply-chain/copyleft token `{label}` (`{m.group(0).strip()}`)")
    return findings


def scan_supply_chain(root: Path) -> tuple[int, list[str]]:
    """Fail-closed scan of manifests, submodules, Rust crates, and Lean packages."""
    findings: list[str] = []
    files_scanned = 0
    skip_dirs = {".git", ".lake", ".claude", "target", "build", "docs", "__pycache__", "node_modules"}

    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel_parts = p.relative_to(root).parts
        if any(part in skip_dirs for part in rel_parts):
            continue
        rel = p.relative_to(root).as_posix()
        is_manifest = p.name in MANIFEST_FILENAMES
        is_pkg_code = (len(rel_parts) >= 2 and rel_parts[0] in PACKAGES and p.suffix in (".lean", ".rs"))
        is_script_lean = (len(rel_parts) >= 2 and rel_parts[0] == "scripts" and p.suffix == ".lean")
        if not (is_manifest or is_pkg_code or is_script_lean):
            continue
        files_scanned += 1
        txt = p.read_text(encoding="utf-8", errors="replace")
        findings.extend(scan_supply_chain_text(rel, txt))
    return files_scanned, findings


STAGE0_TCB_VERIFIER_CRATES = (
    "vm-pcbm-format",
    "vm-pcbm-auth",
    "stage0-lrat-check",
    "vm-isa-rv64",
    "vm-stage0",
)
STAGE0_TCB_SLOC_CEILING = 2500
NOETHERON_TCB_CRATES = ("noetheron-core-bdag", "noetheron-ext-edag")
NOETHERON_TCB_RAW_LOC_CEILING = 2200


def count_rust_sloc(src: str) -> int:
    """Count non-blank, non-comment compiled Rust source lines (nested `/* */` & string aware)."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "*":
                depth += 1
                i += 2
            elif ch == "*" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == "/" and nxt == "*":
            depth = 1
            i += 2
        elif ch == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1
    return sum(1 for ln in "".join(out).splitlines() if ln.strip())


def scan_metal_dependencies(rel: str, txt: str, *, tcb: bool) -> list[str]:
    """Problems with the dependencies of one `metal/` manifest, in every table and for every target."""
    try:
        doc = tomllib.loads(txt)
    except tomllib.TOMLDecodeError as exc:
        return [f"{rel}: not valid TOML ({exc})"]
    findings: list[str] = []
    for where in (doc, *doc.get("target", {}).values()):
        for kind in ("dependencies", "dev-dependencies", "dev_dependencies", "build-dependencies", "build_dependencies"):
            for name, spec in where.get(kind, {}).items():
                path = spec.get("path") if isinstance(spec, dict) else None
                if path is None:
                    findings.append(f"{rel}: external dependency forbidden in metal/ ({name})")
                elif tcb and re.search(r"(experimental|synth|integration)/", path):
                    findings.append(f"{rel}: forbidden metal/tcb/ edge outside tcb/ ({name} = {path})")
    return findings


def scan_metal_tcb_boundary(root: Path) -> tuple[int, int, list[str]]:
    """Enforce CNL-20261220-BC75 & PP-0260 mechanical TCB isolation + <2,500-SLOC ratchets across `metal/`.

    Guarantees:
      1. Zero external (crates.io / git) dependencies in any `metal/**/Cargo.toml`.
      2. Zero dependency edges from `metal/tcb/` into `metal/{experimental,synth,integration}/`.
      3. `#![no_std]` on every `metal/tcb/` crate root (`src/lib.rs` or `src/main.rs`).
      4. `#![forbid(unsafe_code)]` on every non-MMIO library crate in `metal/tcb/`.
      5. Zero `std` feature or `extern crate std` inside `metal/tcb/vm-isa-rv64/` (`std` host
         emulator/verifier live in `metal/synth/vm-rv64-emu/`).
      6. Compiled Stage-0 PCC verifier core (`vm-pcbm-format`, `vm-pcbm-auth`, `stage0-lrat-check`,
         `vm-isa-rv64`, `vm-stage0`) strictly `< 2,500` SLOC; Noetheron pair `<= 2,200` raw LOC;
         zero uncategorized crates in `metal/tcb/`.
    """
    metal_dir = root / "metal"
    if not metal_dir.is_dir():
        return 0, 0, []

    findings: list[str] = []
    crates_checked = 0
    stage0_sloc = 0
    noetheron_raw_loc = 0
    allowed_tcb = set(STAGE0_TCB_VERIFIER_CRATES) | set(NOETHERON_TCB_CRATES)

    for group in ("tcb", "experimental", "synth", "integration"):
        grp_dir = metal_dir / group
        if not grp_dir.is_dir():
            continue
        for crate_dir in sorted(grp_dir.iterdir()):
            manifest = crate_dir / "Cargo.toml"
            if not crate_dir.is_dir() or not manifest.is_file():
                continue
            crates_checked += 1
            rel_m = manifest.relative_to(root).as_posix()
            txt = manifest.read_text(encoding="utf-8", errors="replace")
            findings += scan_metal_dependencies(rel_m, txt, tcb=group == "tcb")

            if group == "tcb":
                if crate_dir.name not in allowed_tcb:
                    findings.append(f"{crate_dir.relative_to(root).as_posix()}: uncategorized crate in metal/tcb/ outside SLOC ratchet")
                entry = crate_dir / "src" / "lib.rs"
                if not entry.is_file():
                    entry = crate_dir / "src" / "main.rs"
                if not entry.is_file():
                    findings.append(f"{crate_dir.relative_to(root).as_posix()}: missing src/lib.rs or src/main.rs")
                else:
                    src = entry.read_text(encoding="utf-8", errors="replace")
                    rel_e = entry.relative_to(root).as_posix()
                    if "#![no_std]" not in src and '#![cfg_attr(not(feature = "std"), no_std)]' not in src:
                        findings.append(f"{rel_e}: metal/tcb/ crate must declare #![no_std]")
                    if crate_dir.name != "vm-stage0" and "#![forbid(unsafe_code)]" not in src:
                        findings.append(f"{rel_e}: non-MMIO metal/tcb/ crate must enforce #![forbid(unsafe_code)]")
                if crate_dir.name == "vm-isa-rv64" and re.search(r'^\s*std\s*=', txt, re.MULTILINE):
                    findings.append(f"{rel_m}: vm-isa-rv64 must remain pure #![no_std] (host std belongs in metal/synth/vm-rv64-emu)")
                src_dir = crate_dir / "src"
                if src_dir.is_dir():
                    for rs in sorted(src_dir.rglob("*.rs")):
                        rs_txt = rs.read_text(encoding="utf-8", errors="replace")
                        if crate_dir.name == "vm-isa-rv64" and "extern crate std" in rs_txt:
                            findings.append(f"{rs.relative_to(root).as_posix()}: forbidden `extern crate std` in metal/tcb/vm-isa-rv64")
                        if crate_dir.name in STAGE0_TCB_VERIFIER_CRATES:
                            stage0_sloc += count_rust_sloc(rs_txt)
                        if crate_dir.name in NOETHERON_TCB_CRATES:
                            noetheron_raw_loc += len(rs_txt.splitlines())

    if stage0_sloc >= STAGE0_TCB_SLOC_CEILING:
        findings.append(
            f"metal/tcb/ Stage-0 PCC verifier core SLOC ratchet FAILED: {stage0_sloc} SLOC >= {STAGE0_TCB_SLOC_CEILING} ceiling"
        )
    if noetheron_raw_loc > NOETHERON_TCB_RAW_LOC_CEILING:
        findings.append(
            f"metal/tcb/ Noetheron Path C-Zero LOC ratchet FAILED: {noetheron_raw_loc} LOC > {NOETHERON_TCB_RAW_LOC_CEILING} ceiling"
        )

    return crates_checked, stage0_sloc, findings


def run_self_test() -> None:
    clean = """import Init
-- unsafe implemented_by csimp @[extern "x"] native_decide prelude mkEmptyEnvironment Kernel.Environment toKernelEnv
/- outer /- unsafe csimp prelude -/ implemented_by -/
/-- 0 `sorry`, 0 custom axioms, no axiom at all, no bv_decide, no decide +native, debug.skipKernelTC off -/
def axiomFree (hasSorry native : Bool) := decide (native := false) hasSorry
def prelude := 0
def prelude' := prelude
def s := "unsafeHelper native_decide debug.skipKernelTC trustedArith prelude mkEmptyEnvironment Kernel.Environment"
def n := (`native_decide, `Lean.ofReduceBool, `mkEmptyEnvironment, `Kernel.Environment.addDecl, `sorryAx)
@[aesop norm unsafe apply] theorem ok : True := trivial
"""
    assert scan_source("Clean.lean", clean) == [], f"False positive on clean sample: {scan_source('Clean.lean', clean)}"
    for label, snippet in [
        ("implemented_by", "@[implemented_by foo] def f : Nat := 0"),
        ("csimp", "@[csimp] theorem t : 0 = 0 := rfl"),
        ("@[extern]", '@[extern "c_impl"] opaque g : Nat -> Nat'),
        ("debug.skipKernelTC", "set_option debug.skipKernelTC true"),
        ("trustedArith", "theorem a : True := by exact trustedArith"),
        ("native_decide", "theorem b : true = true := by native_decide"),
        ("unsafe", "unsafe def u : Nat := 0"),
        ("enableInitializersExecution", "def f := Lean.enableInitializersExecution"),
        ("prelude", "prelude\ninductive Bool.true.{u} : Type (u + 1)"),
        ("prelude", "/-! doc -/\nprelude\ninductive Bool.true.{u} : Type (u + 1)"),
        ("prelude", "module prelude\ninductive Bool.true.{u} : Type (u + 1)"),
        ("prelude", "\ufeffprelude\ninductive Bool.true.{u} : Type (u + 1)"),
        ("mkEmptyEnvironment", "def e := Lean.mkEmptyEnvironment"),
        ("Kernel.Environment/toKernelEnv", "def k := Kernel.Environment.addDecl e {} d"),
        ("Kernel.Environment/toKernelEnv", "def k2 := env.toKernelEnv"),
        ("ofReduceBool/ofReduceNat/trustCompiler", "def o := Lean.ofReduceBool"),
        ("addDeclCore", "def z := env.addDeclCore 0 d none false"),
        ("doCheck := false", "def z := f (doCheck := false)"),
        ("setEnv", "def s := MonadEnv.setEnv env"),
        ("sorryAx", "def a := sorryAx Prop false"),
        ("sorry", "theorem s : (1:Nat) = 2 := by sorry"),
        ("sorry", "theorem s : (1:Nat) = 2 := by admit"),
        ("axiom", "axiom cheat : False"),
        ("axiom", "/-- doc -/ private axiom cheat : False"),
        ("decide +native", "theorem n : 2 + 2 = 4 := by decide +native"),
        ("decide +native", "theorem n : 2 + 2 = 4 := by decide (native := true)"),
        ("decide +native", "theorem n : 2 + 2 = 4 := by decide (config := { native := true })"),
        ("bv_decide", "theorem v (x y : BitVec 8) : x + y = y + x := by bv_decide"),
        ("bv_decide", 'theorem v (x y : BitVec 8) : x + y = y + x := by bv_check "v.lrat"'),
        ("debug.*AsSorry", "set_option debug.byAsSorry true"),
        ("debug.*AsSorry", "run_cmd withOptions (·.setBool `debug.proofAsSorry true) f"),
        ("debug.skipKernelTC", "run_cmd withOptions (·.setBool `debug.skipKernelTC true) f"),
        ("debug.skipKernelTC", "run_cmd withOptions (·.setBool ``debug.skipKernelTC true) f"),
        ("code run by the build", '#eval IO.FS.writeFile "x" "y"'),
        ("code run by the build", '#eval! IO.FS.writeFile "x" "y"'),
        ("code run by the build", 'initialize IO.FS.writeFile "x" "y"'),
        ("code run by the build", "@[noinline, init] def x : IO Unit := f"),
        ("code run by the build", "attribute [init] x"),
        # Lean compiles these. The first characters of a comment or a raw string decide where it ends.
        ("sorry", "/-/- x -/ theorem s : (1:Nat) = 2 := by sorry"),
        ("sorry", "/-/-/ theorem s : (1:Nat) = 2 := by sorry"),
        ("sorry", '/--/ " -/ theorem s : (1:Nat) = 2 := by sorry --"'),
        ("sorry", '/-!/ " -/ theorem s : (1:Nat) = 2 := by sorry --"'),
        ("sorry", 'def s := r"\\" theorem t : (1:Nat) = 2 := by sorry --"'),
    ]:
        hits = scan_source("Bad.lean", snippet)
        assert len(hits) == 1 and label in hits[0], f"Missed {label} in {snippet!r}: {hits}"

    # Combined adversarial lexer tricks (nested attr + aesop split + Char/raw-string desync)
    for snippet in [
        'add_aesop_rules unsafe ; unsafe def pwn := 0',
        '@[aesop safe [apply], extern "system"] opaque badExt : Nat',
        "def q : Char := '\"' -- \" /-\nunsafe def hiddenAfterChar : Nat := 0\n-- -/",
        'def rs := r#"\\"#\nunsafe def hiddenAfterRaw : Nat := 0',
    ]:
        hits = scan_source("Tricky.lean", snippet)
        assert hits, f"Missed adversarial lexer trick: {snippet!r}"

    assert scan_supply_chain_text("lakefile.toml", 'name = "physproof"\nlicense = "MIT"\n') == []
    for label, snippet in [
        ("NoCompiler", 'git = "https://github.com/h5i-dev/NoCompiler"'),
        ("SpecFloat.lean", "import SpecFloat.lean"),
        ("rustc_private", "#![feature(rustc_private)]"),
        ("LGPL", 'license = "LGPL-2.1"'),
        ("GPL", 'license = "GPL-3.0"'),
    ]:
        hits = scan_supply_chain_text("Manifest.toml", snippet)
        assert any(label in h for h in hits), f"Supply-chain self-test missed {label}: {hits}"

    lean_packages.run_self_test()
    rust_sample = '//! doc\n/* nested /* block */ comment */\nlet s = "// not a comment";\n\nfn ok() -> u32 { 1 } // trailing\n'
    assert count_rust_sloc(rust_sample) == 2, f"Expected 2 Rust SLOC, got {count_rust_sloc(rust_sample)}"


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-escape-hatch trust-surface ratchet for physproof-system")
    parser.add_argument(
        "--root",
        default=str(Path(__file__).resolve().parent.parent),
        help="Path to physproof-system repository root",
    )
    parser.add_argument("--self-test", action="store_true", help="Run built-in positive/negative lexer tests")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()

    root = Path(args.root).resolve()
    files: list[Path] = []
    for pkg in PACKAGES:
        pkg_dir = root / pkg
        if not pkg_dir.is_dir():
            continue
        for p in sorted(pkg_dir.rglob("*.lean")):
            if ".lake" in p.parts or ".claude" in p.parts:
                continue
            files.append(p)
    scripts_dir = root / "scripts"
    if scripts_dir.is_dir():
        for p in sorted(scripts_dir.rglob("*.lean")):
            files.append(p)

    all_findings: list[str] = []
    for p in files:
        rel = p.relative_to(root).as_posix()
        all_findings.extend(scan_source(rel, p.read_text(encoding="utf-8", errors="replace")))

    all_findings.extend(lean_packages.scan_packages(root))

    sc_count, sc_findings = scan_supply_chain(root)
    all_findings.extend(sc_findings)

    metal_count, stage0_sloc, metal_findings = scan_metal_tcb_boundary(root)
    all_findings.extend(metal_findings)

    if all_findings:
        print(f"Trust-surface gate FAILED: {len(all_findings)} finding(s):", file=sys.stderr)
        for f in all_findings:
            print(f"  - {f}", file=sys.stderr)
        return 1

    print(
        f"Trust-surface & supply-chain gate PASSED ({len(files)} .lean files + {sc_count} manifests/pkg sources "
        f"+ {metal_count} metal/ crates across {len(PACKAGES)} packages; Stage-0 PCC verifier TCB={stage0_sloc}/<{STAGE0_TCB_SLOC_CEILING} SLOC: "
        f"0 escape hatches incl. prelude/mkEmptyEnvironment/Kernel.Environment, 0 NoCompiler/SpecFloat.lean/rustc_private/LGPL/GPL, "
        f"0 metal/ external deps, 0 tcb->experimental/synth edges, 0 unbuilt .lean files)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
