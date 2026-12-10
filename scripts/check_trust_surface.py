#!/usr/bin/env python3
"""Nesting-aware Lean 4 trust-surface escape-hatch ratchet for physproof-system.

Enforces strictly ZERO compiler/kernel escape hatches across all 5 packages
(`isa/`, `os/`, `os-aeneas/`, `silicon/`, `integration/`):
  - `implemented_by`
  - `csimp`
  - `@[extern]` / `attribute [...] extern`
  - Lean `unsafe` declarations/modifiers (ignoring `@[aesop ... unsafe ...]`)
  - `debug.skipKernelTC` / `skipKernelTC`
  - `trustedArith`
  - `native_decide`

Uses a nesting-aware Lean 4 lexer that strips `/- ... -/` (incl. nested),
`--` line comments, and `"..."` string literal bodies before scanning code.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

PACKAGES = ("isa", "os", "os-aeneas", "silicon", "integration")

AESOP_ATTR_RE = re.compile(r"@\[\s*aesop\b[^\]]*\]")
FORBIDDEN_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("implemented_by", re.compile(r"(?<!`)\bimplemented_by\b")),
    ("csimp", re.compile(r"(?<!`)\bcsimp\b")),
    ("@[extern]", re.compile(r"(?:@\[|\battribute\s*\[)(?:[^\[\]\n]|\[[^\[\]\n]*\])*\bextern\b")),
    ("debug.skipKernelTC", re.compile(r"(?<!`)\b(?:debug\.)?skipKernelTC\b")),
    ("trustedArith", re.compile(r"(?<!`)\btrustedArith\b")),
    ("native_decide", re.compile(r"(?<!`)\bnative_decide\b")),
    ("unsafe", re.compile(r"(?<!`)\bunsafe\b")),
    ("enableInitializersExecution", re.compile(r"(?<!`)\benableInitializersExecution\b")),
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
    n = len(src)
    if pos >= n or src[pos] != "r":
        return 0
    if pos > 0 and _is_lean_ident_char(src[pos - 1]):
        return 0
    j = pos + 1
    while j < n and src[j] == "#":
        j += 1
    k = j - (pos + 1)
    return k if (k >= 1 and j < n and src[j] == '"') else 0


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
                depth = 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
                continue

            raw_k = _raw_str_hashes(src, i)
            if raw_k > 0:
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


def scan_source(rel: str, src: str) -> list[str]:
    code = lex_code_only(src)
    code_no_aesop = AESOP_ATTR_RE.sub(
        lambda m: "".join("\n" if c == "\n" else " " for c in m.group(0)),
        code,
    )
    findings: list[str] = []
    for label, rx in FORBIDDEN_PATTERNS:
        target = code_no_aesop if label == "unsafe" else code
        for m in rx.finditer(target):
            ln = target.count("\n", 0, m.start()) + 1
            findings.append(f"{rel}:{ln}: forbidden escape hatch `{label}` (`{m.group(0).strip()}`)")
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
    skip_dirs = {".git", ".lake", "target", "build", "docs", "__pycache__", "node_modules"}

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


def run_self_test() -> None:
    clean = """-- unsafe implemented_by csimp @[extern "x"] native_decide
/- outer /- unsafe csimp -/ implemented_by -/
def s := "unsafeHelper native_decide debug.skipKernelTC trustedArith"
def n := `native_decide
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
    ]:
        hits = scan_source("Bad.lean", snippet)
        assert len(hits) == 1 and label in hits[0], f"Missed {label}: {hits}"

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
            if ".lake" in p.parts:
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

    sc_count, sc_findings = scan_supply_chain(root)
    all_findings.extend(sc_findings)

    if all_findings:
        print(f"Trust-surface gate FAILED: {len(all_findings)} finding(s):", file=sys.stderr)
        for f in all_findings:
            print(f"  - {f}", file=sys.stderr)
        return 1

    print(
        f"Trust-surface & supply-chain gate PASSED ({len(files)} .lean files + {sc_count} manifests/pkg sources "
        f"across {len(PACKAGES)} packages: 0 escape hatches, 0 enableInitializersExecution, "
        f"0 NoCompiler/SpecFloat.lean/rustc_private/LGPL/GPL)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
