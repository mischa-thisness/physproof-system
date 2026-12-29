#!/usr/bin/env python3
"""
PhysProof-SoC — Post-PnR SKY130A Gate-Level Netlist vs RTL Formal Equivalence (Roadmap §7.4).

Uses Yosys formal sequential equivalence (`equiv_make` + `async2sync` + `equiv_struct` +
`equiv_simple -undef` + `equiv_induct -undef` + `equiv_status -assert`) to prove that a
placed-and-routed SKY130A gate-level netlist (`runs/sky130_guard/final/nl/<design>.nl.v`)
is functionally equivalent to the Lean-emitted RTL (`silicon/rtl/physproof_soc.v`), using
the official SkyWater `sky130_fd_sc_hd` Liberty cell definitions (`read_liberty`).

Fail-closed guarantees:
  - Missing RTL, netlist, Liberty file, or `yosys` binary exits non-zero.
  - Every non-physical cell instantiated in the post-PnR netlist must be defined in the
    Liberty file; only verified zero-output physical-only cells (`tap*`, `fill*`, `decap*`,
    `diode*`, `endcap*`, `probec*`) may be stubbed/stripped.
  - Passing requires `rc == 0`, `equiv_cells_proven > 0`, `equiv_cells_unproven == 0`, and
    Yosys's `Equivalence successfully proven!` confirmation.
  - With `--mutant-test`, mutates copies of the real post-PnR netlist (combinational gate
    swap and flip-flop async-reset polarity flip) and verifies Yosys rejects EVERY mutant
    with >= 1 unproven `$equiv` cell (`mutant_control == "killed"`).
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent

_SCRUB_PATTERNS = (
    (re.compile(r"[A-Za-z]:\\Users\\[^\\\s\"'`]+", re.IGNORECASE), "<home>"),
    (re.compile(r"/Users/[A-Za-z0-9._-]+"), "<home>"),
    (re.compile(r"/home/[A-Za-z0-9._-]+"), "<home>"),
)

_SENSITIVE_ENV_SUBSTRINGS = (
    "TOKEN",
    "SECRET",
    "KEY",
    "PASSWORD",
    "PASSWD",
    "AUTH",
    "CREDENTIAL",
    "COOKIE",
)

# Physical-only SKY130 standard cells that carry no logic output.
_PHYSICAL_ONLY_RE = re.compile(
    r"^sky130_fd_sc_hd__(?:tap\w*|fill\w*|decap\w*|diode\w*|endcap\w*|probec\w*|lpflow_decap\w*)$"
)
_CELL_INST_RE = re.compile(
    r"^\s*(sky130_fd_sc_hd__\w+)\s+(\S+)\s*\((.*?)\);\s*$",
    re.MULTILINE | re.DOTALL,
)
_PORT_CONN_RE = re.compile(r"\.(\w+)\s*\(")
_LIB_CELL_RE = re.compile(r'^\s*cell\s*\(\s*"?([A-Za-z0-9_]+)"?\s*\)\s*\{', re.MULTILINE)
_EQUIV_FOUND_RE = re.compile(r"Found\s+(\d+)\s+\$equiv\s+cells\s+in\s+equiv:")
_EQUIV_SUMMARY_RE = re.compile(
    r"Of\s+those\s+cells\s+(\d+)\s+are\s+proven\s+and\s+(\d+)\s+are\s+unproven\."
)
_EQUIV_UNPROVEN_ERR_RE = re.compile(r"Found\s+(?:a\s+total\s+of\s+)?(\d+)\s+unproven\s+\$equiv\s+cells")

# Pin-compatible 2-input combinational swaps for negative-control netlist mutation.
_COMB_MUTATION_PAIRS: tuple[tuple[str, str], ...] = (
    ("sky130_fd_sc_hd__and2_2", "sky130_fd_sc_hd__or2_2"),
    ("sky130_fd_sc_hd__or2_2", "sky130_fd_sc_hd__and2_2"),
    ("sky130_fd_sc_hd__nand2_2", "sky130_fd_sc_hd__nor2_2"),
    ("sky130_fd_sc_hd__nor2_2", "sky130_fd_sc_hd__nand2_2"),
    ("sky130_fd_sc_hd__and2_1", "sky130_fd_sc_hd__or2_1"),
    ("sky130_fd_sc_hd__and2_4", "sky130_fd_sc_hd__or2_4"),
    ("sky130_fd_sc_hd__nand2_1", "sky130_fd_sc_hd__nor2_1"),
    ("sky130_fd_sc_hd__nand2_4", "sky130_fd_sc_hd__nor2_4"),
)


def scrub(text: str) -> str:
    out = text
    for pat, repl in _SCRUB_PATTERNS:
        out = pat.sub(repl, out)
    return out


def sanitized_subprocess_env(base_env: dict[str, str] | None = None) -> dict[str, str]:
    src = os.environ if base_env is None else base_env
    clean: dict[str, str] = {}
    for k, v in src.items():
        ku = k.upper()
        if ku.startswith("PHYSPROOF_") or any(tok in ku for tok in _SENSITIVE_ENV_SUBSTRINGS):
            continue
        clean[k] = v
    return clean


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def discover_liberty_path(run_dir: pathlib.Path, explicit_lib: str = "") -> pathlib.Path:
    """Resolve the SKY130A Liberty cell model file; raises SystemExit if absent."""
    if explicit_lib:
        p = pathlib.Path(explicit_lib)
        if not p.is_file():
            raise SystemExit(f"Liberty file not found: {p}")
        return p

    resolved_path = run_dir / "resolved.json"
    if resolved_path.is_file():
        try:
            cfg = json.loads(resolved_path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            raise SystemExit(f"Cannot read {resolved_path}: {exc}")
        if isinstance(cfg, dict):
            lib_map = cfg.get("LIB")
            if isinstance(lib_map, dict):
                for corner in ("nom_tt_025C_1v80", "max_tt_025C_1v80", "min_tt_025C_1v80"):
                    vals = lib_map.get(corner) or []
                    if isinstance(vals, str):
                        vals = [vals]
                    for v in vals:
                        vp = pathlib.Path(str(v))
                        if vp.is_file():
                            return vp
                for vals in lib_map.values():
                    if isinstance(vals, str):
                        vals = [vals]
                    if isinstance(vals, list):
                        for v in vals:
                            vp = pathlib.Path(str(v))
                            if vp.is_file():
                                return vp
            pdk_root = cfg.get("PDK_ROOT")
            if pdk_root:
                pdk = str(cfg.get("PDK") or "sky130A")
                scl = str(cfg.get("STD_CELL_LIBRARY") or "sky130_fd_sc_hd")
                cand = (
                    pathlib.Path(str(pdk_root))
                    / pdk
                    / "libs.ref"
                    / scl
                    / "lib"
                    / f"{scl}__tt_025C_1v80.lib"
                )
                if cand.is_file():
                    return cand

    search_roots: list[pathlib.Path] = []
    if os.environ.get("PDK_ROOT"):
        search_roots.append(pathlib.Path(os.environ["PDK_ROOT"]))
    search_roots.append(pathlib.Path.home() / ".ciel")
    for sr in search_roots:
        if not sr.is_dir():
            continue
        direct = sr / "sky130A" / "libs.ref" / "sky130_fd_sc_hd" / "lib" / "sky130_fd_sc_hd__tt_025C_1v80.lib"
        if direct.is_file():
            return direct
        for cand in sorted(sr.rglob("sky130_fd_sc_hd__tt_025C_1v80.lib")):
            if cand.is_file():
                return cand

    raise SystemExit(
        "SKY130A Liberty file (sky130_fd_sc_hd__tt_025C_1v80.lib) not found; pass --liberty or set PDK_ROOT"
    )


def parse_liberty_cell_names(liberty_path: pathlib.Path) -> set[str]:
    text = liberty_path.read_text(encoding="utf-8", errors="replace")
    return set(_LIB_CELL_RE.findall(text))


def inspect_netlist_cells(netlist_text: str) -> tuple[int, dict[str, set[str]]]:
    """Return (total_instances, {cell_type: set_of_connected_port_names}) from a structural netlist."""
    total = 0
    ports_by_type: dict[str, set[str]] = {}
    for m in _CELL_INST_RE.finditer(netlist_text):
        total += 1
        ctype = m.group(1)
        ports = set(_PORT_CONN_RE.findall(m.group(3)))
        ports_by_type.setdefault(ctype, set()).update(ports)
    return total, ports_by_type


def build_physical_stubs(
    ports_by_type: dict[str, set[str]],
    liberty_cells: set[str],
) -> tuple[str, list[str]]:
    """
    Validate all instantiated cells against `liberty_cells` and emit minimal empty Verilog
    stubs strictly for physical-only zero-output cells absent from the Liberty file.

    Raises RuntimeError (fail-closed) if any non-physical cell is missing from the Liberty
    file or if a physical-only cell connects to any unexpected port (anything other than
    zero ports or the input-only `DIODE` pin).
    """
    stubs: list[str] = []
    physical_present: list[str] = []
    missing_logic: list[str] = []

    for ctype in sorted(ports_by_type):
        ports = ports_by_type[ctype]
        if _PHYSICAL_ONLY_RE.match(ctype):
            disallowed = ports - {"DIODE"}
            if disallowed:
                raise RuntimeError(
                    f"Physical-only cell {ctype} has unexpected port(s): {sorted(disallowed)}"
                )
            physical_present.append(ctype)
            if ctype not in liberty_cells:
                if "DIODE" in ports:
                    stubs.append(f"module {ctype} (input DIODE); endmodule")
                else:
                    stubs.append(f"module {ctype} (); endmodule")
        elif ctype not in liberty_cells:
            missing_logic.append(ctype)

    if missing_logic:
        raise RuntimeError(
            f"Netlist instantiates {len(missing_logic)} non-physical cell type(s) missing from Liberty: "
            + ", ".join(missing_logic[:8])
        )

    return ("\n".join(stubs) + ("\n" if stubs else "")), physical_present


def make_yosys_script(
    rtl_path: pathlib.Path,
    netlist_path: pathlib.Path,
    liberty_path: pathlib.Path,
    stub_path: pathlib.Path | None,
    design: str,
    physical_types: list[str],
    equiv_induct_seq: int = 4,
) -> str:
    delete_clause = ""
    if physical_types:
        targets = " ".join(f"t:{ct}" for ct in physical_types)
        delete_clause = f"delete {targets};\n"
    stub_clause = f"read_verilog {stub_path.as_posix()};\n" if stub_path is not None else ""
    return (
        f"read_verilog {rtl_path.as_posix()};\n"
        f"hierarchy -check -top {design};\n"
        "proc; flatten; opt; splitnets;\n"
        "design -stash gold;\n"
        f"read_liberty -ignore_miss_func -ignore_miss_dir -ignore_miss_data_latch {liberty_path.as_posix()};\n"
        f"{stub_clause}"
        f"read_verilog {netlist_path.as_posix()};\n"
        f"hierarchy -check -top {design};\n"
        f"{delete_clause}"
        "proc; flatten; opt; splitnets;\n"
        "design -stash gate;\n"
        f"design -copy-from gold -as gold {design};\n"
        f"design -copy-from gate -as gate {design};\n"
        "equiv_make gold gate equiv;\n"
        "hierarchy -top equiv;\n"
        "async2sync;\n"
        "equiv_struct;\n"
        "equiv_simple -undef;\n"
        f"equiv_induct -undef -seq {equiv_induct_seq};\n"
        "equiv_status;\n"
        "equiv_status -assert;\n"
    )


def parse_yosys_equiv_output(rc: int, out: str) -> dict[str, Any]:
    """Parse `equiv_status -assert` summary fail-closed."""
    found_m = None
    for m in _EQUIV_FOUND_RE.finditer(out):
        found_m = m
    summary_m = None
    for m in _EQUIV_SUMMARY_RE.finditer(out):
        summary_m = m
    err_unproven_m = None
    for m in _EQUIV_UNPROVEN_ERR_RE.finditer(out):
        err_unproven_m = m

    total = int(found_m.group(1)) if found_m else 0
    proven = int(summary_m.group(1)) if summary_m else 0
    unproven = int(summary_m.group(2)) if summary_m else (int(err_unproven_m.group(1)) if err_unproven_m else 0)
    success_banner = "Equivalence successfully proven!" in out

    proved = rc == 0 and success_banner and total > 0 and proven == total and unproven == 0
    return {
        "proved": proved,
        "rc": rc,
        "equiv_cells_total": total,
        "equiv_cells_proven": proven,
        "equiv_cells_unproven": unproven,
        "success_banner": success_banner,
    }


def generate_negative_control_mutants(netlist_text: str) -> list[tuple[str, str, str]]:
    """
    Generate deterministic negative-control mutants of a real post-PnR SKY130A netlist.
    Returns list of (mutant_id, description, mutated_netlist_text).
    """
    mutants: list[tuple[str, str, str]] = []

    # 1. Single combinational 2-input gate swap (prefer MAC/vault datapath instance, fallback to any)
    comb_done = False
    for src_cell, dst_cell in _COMB_MUTATION_PAIRS:
        for pref_name, pref_pat in (
            ("datapath", rf"({re.escape(src_cell)})(\s+\\?(?:mac_|u_mac61|u_vgate|u_lock)\S*)"),
            ("any", rf"({re.escape(src_cell)})(\s+\S+)"),
        ):
            m = re.search(pref_pat, netlist_text)
            if m:
                mutated = netlist_text[: m.start(1)] + dst_cell + netlist_text[m.end(1) :]
                inst = m.group(2).strip()
                mutants.append(
                    (
                        "comb_gate_swap",
                        f"Swapped {src_cell} -> {dst_cell} on {pref_name} instance {inst}",
                        mutated,
                    )
                )
                comb_done = True
                break
        if comb_done:
            break

    # 2. Single flip-flop async reset -> async set mutation (verifies reset-state check)
    ff_re = re.compile(
        r"(sky130_fd_sc_hd__dfrtp_([124]))(\s+\S+\s*\([^;]*?)\.RESET_B\(",
        re.DOTALL,
    )
    fm = ff_re.search(netlist_text)
    if fm:
        drive = fm.group(2)
        inst_tok = fm.group(3).strip().split()[0]
        dst_ff = f"sky130_fd_sc_hd__dfstp_{drive}"
        mutated = (
            netlist_text[: fm.start(1)]
            + dst_ff
            + fm.group(3)
            + ".SET_B("
            + netlist_text[fm.end() :]
        )
        mutants.append(
            (
                "ff_reset_to_set",
                f"Flipped async reset -> set ({fm.group(1)} -> {dst_ff}) on {inst_tok}",
                mutated,
            )
        )

    return mutants


def run_yosys(yosys_bin: str, script_text: str, timeout: int) -> tuple[int, str, float]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [yosys_bin, "-p", script_text],
            env=sanitized_subprocess_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, round(time.monotonic() - t0, 3)
    except subprocess.TimeoutExpired as exc:
        return 124, f"TIMEOUT after {timeout}s\n{exc.stdout or ''}", round(time.monotonic() - t0, 3)


def get_yosys_version(yosys_bin: str) -> str:
    try:
        proc = subprocess.run(
            [yosys_bin, "-V"],
            env=sanitized_subprocess_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=15,
        )
        first = proc.stdout.strip().splitlines()[0] if proc.stdout.strip() else ""
        return scrub(first)[:160]
    except Exception:
        return ""


def run_lec(
    *,
    rtl_path: pathlib.Path,
    netlist_path: pathlib.Path,
    liberty_path: pathlib.Path,
    design: str,
    yosys_bin: str,
    mutant_test: bool = False,
    timeout: int = 180,
    equiv_induct_seq: int = 4,
    work_dir: pathlib.Path | None = None,
) -> tuple[int, dict[str, Any]]:
    netlist_text = netlist_path.read_text(encoding="utf-8")
    total_insts, ports_by_type = inspect_netlist_cells(netlist_text)
    if total_insts == 0:
        raise RuntimeError(f"Post-PnR netlist {netlist_path.name} contains 0 SKY130 standard cell instances")

    liberty_cells = parse_liberty_cell_names(liberty_path)
    if not liberty_cells:
        raise RuntimeError(f"No Liberty cell definitions parsed from {liberty_path.name}")

    stub_text, physical_types = build_physical_stubs(ports_by_type, liberty_cells)
    yosys_ver = get_yosys_version(yosys_bin)

    tmp_kwargs: dict[str, Any] = {"prefix": "sky130_lec_"}
    if work_dir is not None:
        work_dir.mkdir(parents=True, exist_ok=True)
        tmp_kwargs["dir"] = str(work_dir)
    with tempfile.TemporaryDirectory(**tmp_kwargs) as tmp_dir:
        tmp = pathlib.Path(tmp_dir)
        stub_path: pathlib.Path | None = None
        if stub_text:
            stub_path = tmp / "sky130_phys_stubs.v"
            stub_path.write_text(stub_text, encoding="utf-8")

        ys = make_yosys_script(
            rtl_path=rtl_path,
            netlist_path=netlist_path,
            liberty_path=liberty_path,
            stub_path=stub_path,
            design=design,
            physical_types=physical_types,
            equiv_induct_seq=equiv_induct_seq,
        )
        rc, out, dt_s = run_yosys(yosys_bin, ys, timeout)
        parsed = parse_yosys_equiv_output(rc, out)

        result: dict[str, Any] = {
            "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "status": "proved_equiv" if parsed["proved"] else "fail",
            "mutant_control": "skipped" if not mutant_test else "not_run",
            "design_name": design,
            "method": "yosys_liberty_equiv_induct",
            "yosys_version": yosys_ver,
            "rtl_file": rtl_path.name,
            "rtl_sha256": sha256_file(rtl_path),
            "netlist_file": netlist_path.name,
            "netlist_sha256": sha256_file(netlist_path),
            "liberty_file": liberty_path.name,
            "liberty_sha256": sha256_file(liberty_path),
            "netlist_cell_instances": total_insts,
            "netlist_unique_cell_types": len(ports_by_type),
            "physical_only_stripped_types": physical_types,
            "equiv_cells_total": parsed["equiv_cells_total"],
            "equiv_cells_proven": parsed["equiv_cells_proven"],
            "equiv_cells_unproven": parsed["equiv_cells_unproven"],
            "elapsed_s": dt_s,
            "mutants": [],
        }
        if not parsed["proved"]:
            err_lines = [ln.strip() for ln in out.splitlines() if "ERROR:" in ln or "unproven" in ln]
            result["diagnostic"] = scrub("; ".join(err_lines[-4:]) or out.strip()[-300:])[:400]
            return 1, result

        if mutant_test:
            mutants = generate_negative_control_mutants(netlist_text)
            if not mutants:
                result["mutant_control"] = "failed"
                result["diagnostic"] = "No negative-control mutation site found in netlist"
                return 1, result

            all_killed = True
            mutant_records: list[dict[str, Any]] = []
            for mid, desc, mut_text in mutants:
                mut_path = tmp / f"mutant_{mid}.nl.v"
                mut_path.write_text(mut_text, encoding="utf-8")
                # Validate that mutant cell types are all present in Liberty (no fake kill from missing cell!)
                _, mut_ports = inspect_netlist_cells(mut_text)
                mut_stub_text, mut_phys = build_physical_stubs(mut_ports, liberty_cells)
                mut_stub_path: pathlib.Path | None = None
                if mut_stub_text:
                    mut_stub_path = tmp / f"stubs_{mid}.v"
                    mut_stub_path.write_text(mut_stub_text, encoding="utf-8")

                ys_m = make_yosys_script(
                    rtl_path=rtl_path,
                    netlist_path=mut_path,
                    liberty_path=liberty_path,
                    stub_path=mut_stub_path,
                    design=design,
                    physical_types=mut_phys,
                    equiv_induct_seq=equiv_induct_seq,
                )
                rc_m, out_m, dt_m = run_yosys(yosys_bin, ys_m, timeout)
                parsed_m = parse_yosys_equiv_output(rc_m, out_m)
                # Genuine kill: non-zero exit (not timeout), unproven >= 1, and no syntax/missing-module error.
                killed = (
                    rc_m != 0
                    and rc_m != 124
                    and not parsed_m["proved"]
                    and parsed_m["equiv_cells_unproven"] >= 1
                )
                if not killed:
                    all_killed = False
                rec: dict[str, Any] = {
                    "id": mid,
                    "killed": killed,
                    "equiv_cells_total": parsed_m["equiv_cells_total"],
                    "equiv_cells_proven": parsed_m["equiv_cells_proven"],
                    "equiv_cells_unproven": parsed_m["equiv_cells_unproven"],
                    "elapsed_s": dt_m,
                    "description": desc,
                }
                if not killed:
                    rec["diagnostic"] = scrub(out_m.strip()[-300:])
                mutant_records.append(rec)

            result["mutants"] = mutant_records
            result["mutant_control"] = "killed" if all_killed else "failed"
            if not all_killed:
                return 1, result

        return 0, result


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="SKY130A Post-PnR Gate-Level Netlist vs RTL Formal Equivalence (Yosys)"
    )
    ap.add_argument("--rtl", default="rtl/physproof_soc.v", help="Gold RTL Verilog path")
    ap.add_argument("--run-dir", default="runs/sky130_guard", help="LibreLane run directory")
    ap.add_argument("--design", default="tt_um_physproof_guard", help="Top module name")
    ap.add_argument("--netlist", default="", help="Explicit post-PnR gate-level netlist (.nl.v) path")
    ap.add_argument("--liberty", default="", help="Explicit SKY130A Liberty (.lib) file path")
    ap.add_argument("--yosys", default="", help="Explicit yosys binary path")
    ap.add_argument("--out", default="build/sky130_lec.json", help="Output JSON report path")
    ap.add_argument(
        "--mutant-test",
        action="store_true",
        help="Also run automated negative-control netlist mutants and require every mutant to be killed",
    )
    ap.add_argument("--seq", type=int, default=4, help="Max induction depth for equiv_induct (default: 4)")
    ap.add_argument("--timeout", type=int, default=180, help="Per-run Yosys timeout in seconds")
    args = ap.parse_args(argv)

    rtl_path = pathlib.Path(args.rtl)
    if not rtl_path.is_absolute() and not rtl_path.is_file():
        rtl_path = ROOT / rtl_path
    if not rtl_path.is_file():
        print(f"ERROR: Gold RTL file not found: {rtl_path}", file=sys.stderr)
        return 2

    run_dir = pathlib.Path(args.run_dir)
    if not run_dir.is_absolute() and not run_dir.is_dir():
        run_dir = ROOT / run_dir

    if args.netlist:
        netlist_path = pathlib.Path(args.netlist)
        if not netlist_path.is_absolute() and not netlist_path.is_file():
            netlist_path = ROOT / netlist_path
    else:
        netlist_path = run_dir / "final" / "nl" / f"{args.design}.nl.v"
    if not netlist_path.is_file():
        print(f"ERROR: Post-PnR gate-level netlist not found: {netlist_path}", file=sys.stderr)
        return 2

    try:
        liberty_path = discover_liberty_path(run_dir, args.liberty)
    except SystemExit as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    yosys_bin = args.yosys or shutil.which("yosys") or ""
    if not yosys_bin or not pathlib.Path(yosys_bin).is_file():
        print("ERROR: `yosys` binary not found in PATH (pass --yosys)", file=sys.stderr)
        return 2

    out_path = pathlib.Path(args.out)
    if not out_path.is_absolute():
        out_path = ROOT / out_path

    try:
        rc, report = run_lec(
            rtl_path=rtl_path,
            netlist_path=netlist_path,
            liberty_path=liberty_path,
            design=args.design,
            yosys_bin=yosys_bin,
            mutant_test=args.mutant_test,
            timeout=args.timeout,
            equiv_induct_seq=args.seq,
            work_dir=out_path.parent,
        )
    except Exception as exc:
        print(f"ERROR: SKY130A netlist LEC aborted: {scrub(str(exc))}", file=sys.stderr)
        return 2

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    mut_summary = (
        f" · mutants={sum(1 for m in report['mutants'] if m['killed'])}/{len(report['mutants'])} ({report['mutant_control']})"
        if args.mutant_test
        else ""
    )
    print(
        f"[sky130-lec] {report['status'].upper()}: {report['design_name']} "
        f"({report['equiv_cells_proven']}/{report['equiv_cells_total']} $equiv proven, "
        f"{report['netlist_cell_instances']} SKY130 cells, {report['elapsed_s']}s){mut_summary}"
    )
    if rc != 0:
        print(json.dumps(report, indent=2), file=sys.stderr)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
