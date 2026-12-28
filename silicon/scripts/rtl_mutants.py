#!/usr/bin/env python3
"""Deterministic stdlib-only single-mutation sweeper for PhysProof-SoC Verilog-2005.

Generates single-site syntactic mutations across `silicon/rtl/physproof_soc.v`
(operators, relational comparisons, shifts, ternary conditions, and sized constants),
compiles and simulates each mutant against `silicon/rtl/tb_physproof_soc.v` using
Icarus Verilog (`iverilog -g2005` + `vvp`), and reports exact per-module and total
kill rates.

Honest scope:
- This tool measures syntactic single-mutation kill rates of the testbench; it does
  not filter out semantically equivalent mutations (such as mutating an unused output
  bit or swapping `&`/`^` on mutually exclusive bits), so surviving mutants include
  both genuine testbench gaps and equivalent mutants.
- It is an independent stdlib generator and is NOT the same tool as the 2026-12-22
  audit's 224/528 behavioral-change mutation measurement.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import asdict, dataclass
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_RTL = ROOT / "rtl" / "physproof_soc.v"
DEFAULT_TB = ROOT / "rtl" / "tb_physproof_soc.v"

_MODULE_START_RE = re.compile(r"^\s*module\s+([A-Za-z_][A-Za-z0-9_]*)\b")
_MODULE_END_RE = re.compile(r"^\s*endmodule\b")
_DECL_SKIP_RE = re.compile(
    r"^\s*(?:module|endmodule|input|output|inout|reg|wire|integer|localparam|parameter)\b"
)
_NONBLOCKING_LHS_RE = re.compile(r"^(\s*[A-Za-z_][A-Za-z0-9_\[\]:]*\s*<=)(.*)$")
_ALWAYS_HDR_RE = re.compile(r"^\s*always\s*@")
_INST_PORT_RE = re.compile(r"^\s*\.[A-Za-z_][A-Za-z0-9_]*\s*\(")
_SIZED_CONST_RE = re.compile(r"(?<!\{)(?<!\w)(\d+)'([hbd])([0-9A-Fa-f_]+)\b")
_SHIFT_RE = re.compile(r"(<<|>>)\s*(\d+)\b")


@dataclass(frozen=True)
class Mutant:
    id: int
    module: str
    line: int
    kind: str
    description: str
    original_line: str
    mutated_line: str


def _strip_line_comment(line: str) -> tuple[str, str]:
    idx = line.find("//")
    if idx < 0:
        return line, ""
    return line[:idx], line[idx:]


def _is_concat_pad(code: str, start: int) -> bool:
    """Return True if a sized literal at `start` is a zero-extension pad like `{16'd0, x}`."""
    prefix = code[:start].rstrip()
    return prefix.endswith("{")


def _parse_verilog_const(base: str, digits: str) -> int:
    clean = digits.replace("_", "")
    radix = {"h": 16, "d": 10, "b": 2}[base.lower()]
    return int(clean, radix)


def _format_verilog_const(width: int, base: str, value: int) -> str:
    mask = (1 << width) - 1
    v = value & mask
    b = base.lower()
    if b == "h":
        return f"{width}'h{v:X}"
    if b == "b":
        return f"{width}'b{v:0{width}b}"
    return f"{width}'d{v}"


def _mutate_expr_segment(
    code: str,
    expr_start: int,
    *,
    module: str,
    line_no: int,
    full_line: str,
    comment: str,
    out: list[Mutant],
    next_id: list[int],
) -> None:
    """Emit single-site mutations within `code[expr_start:]`."""
    seg = code[expr_start:]
    prefix = code[:expr_start]

    def emit(kind: str, desc: str, rel_start: int, rel_end: int, repl: str) -> None:
        mutated_code = prefix + seg[:rel_start] + repl + seg[rel_end:]
        mutated_line = mutated_code + comment
        if mutated_line == full_line:
            return
        mid = next_id[0]
        next_id[0] += 1
        out.append(
            Mutant(
                id=mid,
                module=module,
                line=line_no,
                kind=kind,
                description=desc,
                original_line=full_line.strip(),
                mutated_line=mutated_line.strip(),
            )
        )

    # 1. Multi-character operators (relational, logical, shift)
    op_swaps: list[tuple[str, list[tuple[str, str]]]] = [
        ("==", [("rel_eq", "!=")]),
        ("!=", [("rel_neq", "==")]),
        ("<=", [("rel_le_lt", "<"), ("rel_le_ge", ">=")]),
        (">=", [("rel_ge_gt", ">"), ("rel_ge_le", "<=")]),
        ("&&", [("log_and", "||")]),
        ("||", [("log_or", "&&")]),
        ("<<", [("shift_dir", ">>")]),
        (">>", [("shift_dir", "<<")]),
    ]
    i = 0
    n = len(seg)
    bracket_depth = 0
    while i < n:
        ch = seg[i]
        if ch == "[":
            bracket_depth += 1
            i += 1
            continue
        if ch == "]":
            bracket_depth = max(0, bracket_depth - 1)
            i += 1
            continue
        if bracket_depth > 0:
            i += 1
            continue

        two = seg[i : i + 2]
        matched_two = False
        for op, replacements in op_swaps:
            if two == op:
                for kind, repl in replacements:
                    emit(kind, f"{op} -> {repl}", i, i + 2, repl)
                i += 2
                matched_two = True
                break
        if matched_two:
            continue

        # Single-char operators (carefully excluding two-char tokens already handled)
        prev_c = seg[i - 1] if i > 0 else " "
        next_c = seg[i + 1] if i + 1 < n else " "
        if ch == "<" and next_c not in ("=", "<") and prev_c != "<":
            emit("rel_lt_le", "< -> <=", i, i + 1, "<=")
        elif ch == ">" and next_c not in ("=", ">") and prev_c != ">":
            emit("rel_gt_ge", "> -> >=", i, i + 1, ">=")
        elif ch == "&" and next_c != "&" and prev_c != "&":
            emit("bit_and_or", "& -> |", i, i + 1, "|")
            emit("bit_and_xor", "& -> ^", i, i + 1, "^")
        elif ch == "|" and next_c != "|" and prev_c != "|":
            emit("bit_or_and", "| -> &", i, i + 1, "&")
            emit("bit_or_xor", "| -> ^", i, i + 1, "^")
        elif ch == "^":
            emit("bit_xor_or", "^ -> |", i, i + 1, "|")
            emit("bit_xor_and", "^ -> &", i, i + 1, "&")
        elif ch == "~":
            emit("bit_not_drop", "drop ~", i, i + 1, "")
        elif ch == "+" and prev_c == " " and next_c == " ":
            emit("arith_add_sub", "+ -> -", i, i + 1, "-")
        elif ch == "-" and prev_c == " " and next_c == " ":
            emit("arith_sub_add", "- -> +", i, i + 1, "+")
        elif ch == "?" and prev_c == " " and next_c == " ":
            # Invert ternary condition by wrapping RHS-up-to-`?` or inserting `== 0 ?`
            # In Verilog-2005 `(cond ? a : b)` -> `((cond) == 0 ? a : b)` fails if preceded by `assign x = c ?`.
            # Safer universally valid mutation: replace ` ? ` with ` == 0 ? ` ONLY when balanced inside the condition,
            # or even cleaner: swap `a : b` for simple single-line `(c ? a : b)`!
            pass
        i += 1

    # 2. Ternary branch swap on single-line `(cond ? t : f)` expressions
    # Find balanced `? ... : ...` inside parentheses or assignment RHS
    q_idx = seg.find(" ? ")
    if q_idx >= 0:
        colon_idx = seg.find(" : ", q_idx + 3)
        if colon_idx > q_idx and seg.find(" ? ", q_idx + 3) < 0:
            # Find closing `)` or `;` bounding f_expr
            f_start = colon_idx + 3
            depth = 0
            f_end = f_start
            while f_end < len(seg):
                c = seg[f_end]
                if c == "(":
                    depth += 1
                elif c == ")":
                    if depth == 0:
                        break
                    depth -= 1
                elif c == ";" and depth == 0:
                    break
                f_end += 1
            t_expr = seg[q_idx + 3 : colon_idx]
            f_expr = seg[f_start:f_end]
            if t_expr.strip() and f_expr.strip() and t_expr.strip() != f_expr.strip():
                emit("mux_swap", "swap ternary branches", q_idx + 3, f_end, f"{f_expr} : {t_expr}")

    # 3. Shift amount +/- 1
    for m in _SHIFT_RE.finditer(seg):
        op, amt_s = m.group(1), m.group(2)
        amt = int(amt_s)
        if amt > 0:
            emit("shift_amt_dec", f"{op} {amt} -> {op} {amt - 1}", m.start(), m.end(), f"{op} {amt - 1}")
        emit("shift_amt_inc", f"{op} {amt} -> {op} {amt + 1}", m.start(), m.end(), f"{op} {amt + 1}")

    # 4. Sized literal bit-flip (skipping `{pad'd0, ...}` concat width padding)
    for m in _SIZED_CONST_RE.finditer(seg):
        abs_start = expr_start + m.start()
        if _is_concat_pad(code, abs_start):
            continue
        width = int(m.group(1))
        base = m.group(2)
        digits = m.group(3)
        if width < 1 or width > 128:
            continue
        val = _parse_verilog_const(base, digits)
        flipped_lsb = _format_verilog_const(width, base, val ^ 1)
        emit("const_flip_lsb", f"{m.group(0)} -> {flipped_lsb}", m.start(), m.end(), flipped_lsb)
        if width >= 4 and val != 0:
            # Also flip top active bit for multi-bit non-zero masks/thresholds
            top_bit = 1 << (val.bit_length() - 1)
            if top_bit != 1:
                flipped_msb = _format_verilog_const(width, base, val ^ top_bit)
                emit("const_flip_msb", f"{m.group(0)} -> {flipped_msb}", m.start(), m.end(), flipped_msb)


def generate_mutants(rtl_text: str, *, modules_filter: set[str] | None = None) -> list[Mutant]:
    """Generate deterministic single-line syntactic mutations for all modules in `rtl_text`."""
    mutants: list[Mutant] = []
    next_id = [1]
    current_mod: str | None = None
    in_block_comment = False

    for line_no, raw_line in enumerate(rtl_text.splitlines(), start=1):
        stripped = raw_line.strip()
        if in_block_comment:
            if "*/" in stripped:
                in_block_comment = False
            continue
        if stripped.startswith("/*"):
            if "*/" not in stripped:
                in_block_comment = True
            continue
        if not stripped or stripped.startswith("//"):
            continue

        m_start = _MODULE_START_RE.match(raw_line)
        if m_start:
            current_mod = m_start.group(1)
            continue
        if _MODULE_END_RE.match(raw_line):
            current_mod = None
            continue
        if current_mod is None:
            continue
        if modules_filter is not None and current_mod not in modules_filter:
            continue

        code, comment = _strip_line_comment(raw_line)
        code_stripped = code.strip()
        if not code_stripped or _ALWAYS_HDR_RE.match(code) or _INST_PORT_RE.match(code):
            continue

        # Handle `wire [w:0] name = rhs;` declarations by mutating only the RHS after `=`
        if _DECL_SKIP_RE.match(code):
            if code_stripped.startswith("wire ") and "=" in code:
                eq_idx = code.find("=")
                _mutate_expr_segment(
                    code,
                    eq_idx + 1,
                    module=current_mod,
                    line_no=line_no,
                    full_line=raw_line,
                    comment=comment,
                    out=mutants,
                    next_id=next_id,
                )
            continue

        # Handle nonblocking assignments `reg <= rhs;` by mutating strictly after `<=`
        m_nb = _NONBLOCKING_LHS_RE.match(code)
        if m_nb:
            _mutate_expr_segment(
                code,
                len(m_nb.group(1)),
                module=current_mod,
                line_no=line_no,
                full_line=raw_line,
                comment=comment,
                out=mutants,
                next_id=next_id,
            )
            continue

        # Handle `assign lhs = rhs;` by mutating strictly after `=`
        if code_stripped.startswith("assign ") and "=" in code:
            eq_idx = code.find("=")
            _mutate_expr_segment(
                code,
                eq_idx + 1,
                module=current_mod,
                line_no=line_no,
                full_line=raw_line,
                comment=comment,
                out=mutants,
                next_id=next_id,
            )
            continue

        # Handle `if (...)`, `else if (...)`, or continuation expression lines
        _mutate_expr_segment(
            code,
            0,
            module=current_mod,
            line_no=line_no,
            full_line=raw_line,
            comment=comment,
            out=mutants,
            next_id=next_id,
        )

    return mutants


def apply_mutant(rtl_lines: list[str], mutant: Mutant) -> str:
    """Return full RTL text with `mutant` applied on its 1-indexed line."""
    lines = list(rtl_lines)
    orig = lines[mutant.line - 1]
    indent = orig[: len(orig) - len(orig.lstrip())]
    lines[mutant.line - 1] = indent + mutant.mutated_line
    return "\n".join(lines) + "\n"


def evaluate_mutant(
    rtl_lines: list[str],
    mutant: Mutant,
    tb_path: pathlib.Path,
    include_dir: pathlib.Path,
    iverilog: str,
    vvp: str,
    timeout_s: int = 15,
) -> dict[str, Any]:
    """Compile and simulate one mutant with Icarus Verilog."""
    with tempfile.TemporaryDirectory(prefix="pp_mut_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        mut_rtl = tmp_dir / "physproof_soc.v"
        sim_bin = tmp_dir / "sim.vvp"
        mut_rtl.write_text(apply_mutant(rtl_lines, mutant), encoding="utf-8")

        c_proc = subprocess.run(
            [iverilog, "-g2005", "-I", str(include_dir), "-o", str(sim_bin), str(mut_rtl), str(tb_path)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
        if c_proc.returncode != 0:
            return {
                "mutant": asdict(mutant),
                "status": "compile_error",
                "detail": c_proc.stdout.strip()[:200],
            }

        try:
            r_proc = subprocess.run(
                [vvp, str(sim_bin)],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_s,
            )
        except subprocess.TimeoutExpired:
            return {
                "mutant": asdict(mutant),
                "status": "killed",
                "detail": "simulation timeout",
            }

        out = r_proc.stdout
        passed_tb = r_proc.returncode == 0 and "RTL_TB_OK" in out and "FAIL" not in out
        return {
            "mutant": asdict(mutant),
            "status": "survived" if passed_tb else "killed",
            "detail": "" if passed_tb else (out.splitlines()[0].strip()[:200] if out.splitlines() else f"rc={r_proc.returncode}"),
        }


def run_sweep(
    rtl_path: pathlib.Path,
    tb_path: pathlib.Path,
    *,
    workers: int = 4,
    modules_filter: set[str] | None = None,
    timeout_s: int = 15,
) -> dict[str, Any]:
    """Verify baseline TB passes, then sweep all generated single-site mutants."""
    iverilog = shutil.which("iverilog")
    vvp = shutil.which("vvp")
    if not iverilog or not vvp:
        raise RuntimeError("iverilog and vvp must be in PATH")

    rtl_text = rtl_path.read_text(encoding="utf-8")
    rtl_lines = rtl_text.splitlines()
    include_dir = tb_path.resolve().parent

    # Baseline sanity check: unmutated RTL MUST pass TB first!
    with tempfile.TemporaryDirectory(prefix="pp_base_") as tmp:
        sim_bin = pathlib.Path(tmp) / "base.vvp"
        c0 = subprocess.run(
            [iverilog, "-g2005", "-I", str(include_dir), "-o", str(sim_bin), str(rtl_path), str(tb_path)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
        if c0.returncode != 0:
            raise RuntimeError(f"Baseline RTL/TB compile failed:\n{c0.stdout}")
        r0 = subprocess.run(
            [vvp, str(sim_bin)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
        if r0.returncode != 0 or "RTL_TB_OK" not in r0.stdout or "FAIL" in r0.stdout:
            raise RuntimeError(f"Baseline RTL/TB failed:\n{r0.stdout}")

    t0 = time.monotonic()
    mutants = generate_mutants(rtl_text, modules_filter=modules_filter)
    results: list[dict[str, Any]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        futs = [
            pool.submit(evaluate_mutant, rtl_lines, m, tb_path, include_dir, iverilog, vvp, timeout_s)
            for m in mutants
        ]
        for fut in futs:
            results.append(fut.result())

    elapsed = round(time.monotonic() - t0, 2)
    by_module: dict[str, dict[str, int]] = {}
    survivors: list[dict[str, Any]] = []
    killed = 0
    survived = 0
    compile_errors = 0

    for res in results:
        m = res["mutant"]
        mod = m["module"]
        st = res["status"]
        bucket = by_module.setdefault(mod, {"valid": 0, "killed": 0, "survived": 0, "compile_errors": 0})
        if st == "compile_error":
            compile_errors += 1
            bucket["compile_errors"] += 1
        elif st == "killed":
            killed += 1
            bucket["valid"] += 1
            bucket["killed"] += 1
        else:
            survived += 1
            bucket["valid"] += 1
            bucket["survived"] += 1
            survivors.append(m)

    valid = killed + survived
    kill_rate = round(100.0 * killed / valid, 2) if valid else 0.0
    per_mod_summary: dict[str, Any] = {}
    for mod, b in sorted(by_module.items()):
        rate = round(100.0 * b["killed"] / b["valid"], 2) if b["valid"] else 0.0
        per_mod_summary[mod] = {**b, "kill_rate_pct": rate}

    return {
        "schema": "physproof-rtl-mutants/v1",
        "note": "Syntactic single-mutation sweep (includes semantically equivalent survivors); distinct from the 2026-12-22 audit's 224/528 behavioral-change tool.",
        "rtl_file": rtl_path.name,
        "tb_file": tb_path.name,
        "elapsed_s": elapsed,
        "total_generated": len(mutants),
        "compile_errors": compile_errors,
        "valid_mutants": valid,
        "killed": killed,
        "survived": survived,
        "kill_rate_pct": kill_rate,
        "by_module": per_mod_summary,
        "survivors": survivors,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rtl", type=pathlib.Path, default=DEFAULT_RTL)
    ap.add_argument("--tb", type=pathlib.Path, default=DEFAULT_TB)
    ap.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4))
    ap.add_argument("--module", action="append", help="Restrict sweep to specific module(s)")
    ap.add_argument("--list-only", action="store_true", help="Print generated mutant counts without simulating")
    ap.add_argument("--out", type=pathlib.Path, help="Write JSON report to path")
    ap.add_argument("--show-survivors", type=int, default=20, help="Show up to N surviving mutants")
    args = ap.parse_args(argv)

    mod_filter = set(args.module) if args.module else None
    if args.list_only:
        mutants = generate_mutants(args.rtl.read_text(encoding="utf-8"), modules_filter=mod_filter)
        counts: dict[str, int] = {}
        for m in mutants:
            counts[m.module] = counts.get(m.module, 0) + 1
        print(f"Generated {len(mutants)} syntactic single-site mutants across {len(counts)} modules:")
        for mod, c in sorted(counts.items()):
            print(f"  {mod}: {c}")
        return 0

    report = run_sweep(args.rtl, args.tb, workers=args.workers, modules_filter=mod_filter)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"[RTL MUTANTS] {report['killed']}/{report['valid_mutants']} killed "
        f"({report['kill_rate_pct']:.2f}%, {report['survived']} survived, "
        f"{report['compile_errors']} compile errors) in {report['elapsed_s']}s"
    )
    for mod, stats in report["by_module"].items():
        print(
            f"  {mod:<24} {stats['killed']:>4}/{stats['valid']:<4} killed "
            f"({stats['kill_rate_pct']:>6.2f}%, {stats['survived']} survived)"
        )
    if args.show_survivors and report["survivors"]:
        print(f"\nFirst {min(args.show_survivors, len(report['survivors']))} surviving mutants:")
        for m in report["survivors"][: args.show_survivors]:
            print(f"  L{m['line']} [{m['module']}] ({m['kind']}): {m['description']} | {m['original_line']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
