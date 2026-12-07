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
    ("@[extern]", re.compile(r"(?:@\[[^\]]*\bextern\b|\battribute\s*\[[^\]]*\bextern\b)")),
    ("debug.skipKernelTC", re.compile(r"(?<!`)\b(?:debug\.)?skipKernelTC\b")),
    ("trustedArith", re.compile(r"(?<!`)\btrustedArith\b")),
    ("native_decide", re.compile(r"(?<!`)\bnative_decide\b")),
    ("unsafe", re.compile(r"(?<!`)\bunsafe\b")),
]


def lex_code_only(src: str) -> str:
    """Return code-only view with nested block comments, line comments, and string bodies masked."""
    n = len(src)
    i = 0
    depth = 0
    out: list[str] = []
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

        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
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
                else:
                    out.append("\n" if c2 == "\n" else " ")
                    i += 1
        elif ch == "«":
            out.append(ch)
            i += 1
            while i < n and src[i] != "»":
                out.append(src[i])
                i += 1
            if i < n:
                out.append(src[i])
                i += 1
        else:
            out.append(ch)
            i += 1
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
    ]:
        hits = scan_source("Bad.lean", snippet)
        assert len(hits) == 1 and label in hits[0], f"Missed {label}: {hits}"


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

    all_findings: list[str] = []
    for p in files:
        rel = p.relative_to(root).as_posix()
        all_findings.extend(scan_source(rel, p.read_text(encoding="utf-8", errors="replace")))

    if all_findings:
        print(f"Trust-surface gate FAILED: {len(all_findings)} escape-hatch finding(s):", file=sys.stderr)
        for f in all_findings:
            print(f"  - {f}", file=sys.stderr)
        return 1

    print(
        f"Trust-surface escape-hatch gate PASSED ({len(files)} .lean files across {len(PACKAGES)} packages: "
        f"0 implemented_by, 0 csimp, 0 @[extern], 0 unsafe, 0 skipKernelTC, 0 trustedArith, 0 native_decide)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
