#!/usr/bin/env python3
"""
PhysProof-SoC — Real SKY130 LibreLane DEF/LEF/Metrics -> PPLS Binary Extractor.

Parses genuine OpenROAD/LibreLane placed & routed DEF geometry, exact SKY130
standard-cell LEF macro dimensions, and real OpenSTA/Magic/Netgen signoff
metrics into:
  1. `build/soc-die.bin` (compact `PPLS` v1 binary for 240Hz WebGPU/Canvas2D DIE zoom)
  2. `build/sky130_metrics.json` (zero-PII real SKY130 PPA & DRC/LVS signoff metrics)

Zero fake/synthetic cell geometry: stops with an error, and writes no die, if the DEF is absent, a `--lef` file does
not exist, `resolved.json` cannot be read, or a placed cell has no size in the LEF files.

The signoff status is computed from the metrics and settings of the run (see `signoff_status`). `pass` and
`timing_missed` exit with 0; `fail` and `incomplete` write the metrics, exit with 3 and publish nothing.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import math
import os
import pathlib
import re
import struct
import sys
import urllib.parse
import urllib.request
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_ENDPOINT = "https://physproof.thisness.us/"
USER_AGENT = "physproof-soc-sky130/0.1"

PPLS_MAGIC = b"PPLS"
PPLS_VERSION = 1

_SCRUB_PATTERNS = (
    (re.compile(r"[A-Za-z]:\\Users\\[^\\\s\"'`]+", re.IGNORECASE), "<home>"),
    (re.compile(r"/Users/[A-Za-z0-9._-]+"), "<home>"),
    (re.compile(r"/home/[A-Za-z0-9._-]+"), "<home>"),
)


def scrub(text: str) -> str:
    out = text
    for pat, repl in _SCRUB_PATTERNS:
        out = pat.sub(repl, out)
    return out


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_lef_sizes(lef_paths: list[pathlib.Path]) -> dict[str, tuple[float, float]]:
    """Extract exact MACRO <name> -> (width_um, height_um) from SKY130 LEF files."""
    sizes: dict[str, tuple[float, float]] = {}
    re_macro = re.compile(r"^\s*MACRO\s+(\S+)")
    re_size = re.compile(r"^\s*SIZE\s+([0-9.eE+-]+)\s+BY\s+([0-9.eE+-]+)\s*;")
    for lp in lef_paths:
        if not lp.is_file():
            continue
        cur_macro: str | None = None
        with lp.open("r", encoding="utf-8", errors="replace") as f:
            for line in f:
                m = re_macro.match(line)
                if m:
                    cur_macro = m.group(1)
                    continue
                if cur_macro is not None:
                    ms = re_size.match(line)
                    if ms:
                        sizes[cur_macro] = (float(ms.group(1)), float(ms.group(2)))
                        cur_macro = None
                    elif line.strip().startswith("END "):
                        cur_macro = None
    return sizes


def read_resolved(run_dir: pathlib.Path) -> dict[str, Any]:
    """The settings that LibreLane used, or {} if the run has no resolved.json."""
    path = run_dir / "resolved.json"
    if not path.is_file():
        return {}
    try:
        cfg = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise SystemExit(f"Cannot read {path}: {exc}")
    if not isinstance(cfg, dict):
        raise SystemExit(f"Cannot read {path}: not a JSON object")
    return cfg


def discover_lef_paths(run_dir: pathlib.Path, explicit_lefs: list[str]) -> list[pathlib.Path]:
    found: list[pathlib.Path] = []
    for p in explicit_lefs:
        pp = pathlib.Path(p)
        if not pp.is_file():
            raise SystemExit(f"LEF file not found: {pp}")
        found.append(pp)

    cfg = read_resolved(run_dir)
    for key in ("CELL_LEFS", "EXTRA_LEFS"):
        vals = cfg.get(key) or []
        if isinstance(vals, str):
            vals = [vals]
        for v in vals:
            vp = pathlib.Path(str(v))
            if vp.is_file() and vp not in found:
                found.append(vp)
    pdk_root = cfg.get("PDK_ROOT")
    if pdk_root:
        pdk = str(cfg.get("PDK") or "sky130A")
        scl = str(cfg.get("STD_CELL_LIBRARY") or "sky130_fd_sc_hd")
        cand = pathlib.Path(str(pdk_root)) / pdk / "libs.ref" / scl / "lef" / f"{scl}.lef"
        if cand.is_file() and cand not in found:
            found.append(cand)

    # Fallback search in standard Ciel/PDK_ROOT locations
    search_roots = []
    if os.environ.get("PDK_ROOT"):
        search_roots.append(pathlib.Path(os.environ["PDK_ROOT"]))
    search_roots.append(pathlib.Path.home() / ".ciel")
    for sr in search_roots:
        if not sr.is_dir():
            continue
        for cand in sr.rglob("sky130_fd_sc_hd.lef"):
            if cand.is_file() and cand not in found:
                found.append(cand)
                break
    return found


def classify_cell(inst_name: str, macro_name: str) -> tuple[int, int, float, str, bool]:
    """
    Classify a real SKY130 placed cell into:
      (module_id, trust_flags, toggle_heat, bucket_name, is_filler)

    module_id:
      1 = pp_vault_gate (LeanKernelProved + yosys equiv)
      2 = pp_pmp_lock_byte (LeanKernelProved + yosys equiv)
      3 = pp_mac61_seq (Lean IR proved; not compared by yosys equiv)
      4 = tt_um_physproof_guard: hand-written wrapper, and every cell whose name matches no module
      5 = OpenROAD CTS / clock buffers / IO buffers / tie cells
      6 = Physical taps / decaps / antenna diodes (foundational PhysicalTCB)

    trust_flags:
      1 = LeanKernelProved + yosys equiv
      2 = OpenROAD CTS / buffer / tie
      3 = Physical foundry tap / decap / diode
      4 = Logic of a module that yosys equiv does not compare
    """
    mlow = macro_name.lower()
    ilow = inst_name.lower().replace("\\", "")

    # Pure empty spacer fill cells: count in metrics, omit from PPLS active geometry
    if "__fill_" in mlow or mlow.endswith("_fill") or "__filldiode_" in mlow:
        return (6, 3, 0.0, "filler", True)

    # Physical well taps, decaps, antenna diodes, endcaps
    if any(k in mlow for k in ("__tap", "__decap", "__diode", "__endcap")):
        return (6, 3, 0.12, "physical_taps_decaps", False)

    # Tie-high / tie-low constant cells & OpenROAD CTS / timing buffers
    is_ff = any(k in mlow for k in ("__df", "__sdf", "__edf", "__dlx"))
    is_clk_or_buf = (
        any(k in mlow for k in ("__clkbuf", "__clkinv", "__conb"))
        or ilow.startswith(("clkbuf_", "clkload_", "input", "output", "wire", "fanout", "hold", "setup", "max_cap", "max_slew", "repeater"))
    )

    if any(k in ilow for k in ("u_vgate", "vault_ce", "vault_we", "in_vault", "vault_rdata", "vault_zeroize", "is_mmode")):
        return (1, 1, 0.95 if is_ff else 0.78, "pp_vault_gate", False)

    if any(k in ilow for k in ("u_lock", "pmp_cfg", "pmp_lock", "pmp_next")):
        return (2, 1, 0.96 if is_ff else 0.80, "pp_pmp_lock_byte", False)

    if any(
        k in ilow
        for k in (
            "u_mac61",
            "mac_tag",
            "mac_ok",
            "mac_done",
            "mac_busy",
            "msg_reg",
            "k1_reg",
            "k2_reg",
            "step_acc",
            "s5_fold",
            "s5_ge_p61",
            "final_acc",
            "fold_lo",
            "fold_hi",
            "next_step",
            "next_acc",
            "next_done",
            "prod",
            "ge_p61",
            "lo1",
            "hi1",
            "lo2",
            "hi2",
        )
    ):
        return (3, 4, 0.92 if is_ff else 0.62, "pp_mac61_seq", False)

    if is_clk_or_buf and not is_ff:
        return (5, 2, 0.38, "cts_and_io", False)

    return (4, 4, 0.90 if is_ff else 0.50, "wrapper_logic", False)


def parse_def(
    def_path: pathlib.Path, lef_sizes: dict[str, tuple[float, float]]
) -> dict[str, Any]:
    """Parse real OpenROAD DEF DIEAREA, UNITS, COMPONENTS, and NETS count."""
    dbu_per_um = 1000.0
    die_x0 = die_y0 = die_x1 = die_y1 = 0.0
    die_found = False
    nets_count = 0
    specialnets_count = 0

    raw_components: list[tuple[str, str, float, float, str]] = []
    in_components = False
    cur_stmt: list[str] = []

    re_units = re.compile(r"^\s*UNITS\s+DISTANCE\s+MICRONS\s+([0-9.]+)")
    re_die = re.compile(
        r"DIEAREA\s+\(\s*([0-9.-]+)\s+([0-9.-]+)\s*\)\s+\(\s*([0-9.-]+)\s+([0-9.-]+)\s*\)"
    )
    re_comp_start = re.compile(r"^\s*COMPONENTS\s+(\d+)\s*;")
    re_nets_start = re.compile(r"^\s*NETS\s+(\d+)\s*;")
    re_snets_start = re.compile(r"^\s*SPECIALNETS\s+(\d+)\s*;")
    re_placed = re.compile(
        r"^\s*-\s+(\S+)\s+(\S+)\b.*?\+\s*(?:PLACED|FIXED)\s*\(\s*([0-9.-]+)\s+([0-9.-]+)\s*\)\s*(\S+)",
        re.DOTALL,
    )

    with def_path.open("r", encoding="utf-8", errors="replace") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue

            if not in_components:
                mu = re_units.match(line)
                if mu:
                    dbu_per_um = float(mu.group(1))
                    continue
                md = re_die.search(line)
                if md:
                    die_x0 = float(md.group(1))
                    die_y0 = float(md.group(2))
                    die_x1 = float(md.group(3))
                    die_y1 = float(md.group(4))
                    die_found = True
                    continue
                mc = re_comp_start.match(line)
                if mc:
                    in_components = True
                    cur_stmt = []
                    continue
                mn = re_nets_start.match(line)
                if mn:
                    nets_count = int(mn.group(1))
                    continue
                ms = re_snets_start.match(line)
                if ms:
                    specialnets_count = int(ms.group(1))
                    continue
            else:
                if s.startswith("END COMPONENTS"):
                    in_components = False
                    cur_stmt = []
                    continue
                cur_stmt.append(s)
                if ";" in s:
                    joined = " ".join(cur_stmt)
                    cur_stmt = []
                    mp = re_placed.match(joined)
                    if mp:
                        raw_components.append(
                            (
                                mp.group(1),
                                mp.group(2),
                                float(mp.group(3)),
                                float(mp.group(4)),
                                mp.group(5),
                            )
                        )

    if not die_found or die_x1 <= die_x0 or die_y1 <= die_y0:
        raise RuntimeError(f"Failed to parse valid DIEAREA from {def_path}")

    die_w_um = (die_x1 - die_x0) / dbu_per_um
    die_h_um = (die_y1 - die_y0) / dbu_per_um
    die_w_nm = int(round(die_w_um * 1000.0))
    die_h_nm = int(round(die_h_um * 1000.0))

    lef_hits = 0
    lef_misses: set[str] = set()

    ppls_cells: list[tuple[float, float, float, float, int, int, float]] = []
    breakdown = {
        "pp_vault_gate": 0,
        "pp_pmp_lock_byte": 0,
        "pp_mac61_seq": 0,
        "wrapper_logic": 0,
        "cts_and_io": 0,
        "physical_taps_decaps": 0,
        "filler": 0,
    }
    seq_count = 0
    comb_count = 0

    for inst_name, macro_name, x_dbu, y_dbu, orient in raw_components:
        mod_id, trust, heat, bucket, is_filler = classify_cell(inst_name, macro_name)
        breakdown[bucket] = breakdown.get(bucket, 0) + 1
        if is_filler:
            continue

        mlow = macro_name.lower()
        if any(k in mlow for k in ("__df", "__sdf", "__edf", "__dlx")):
            seq_count += 1
        elif mod_id in (1, 2, 3, 4):
            comb_count += 1

        if macro_name not in lef_sizes:
            lef_misses.add(macro_name)
            continue
        cw_um, ch_um = lef_sizes[macro_name]
        lef_hits += 1

        # Handle 90-degree rotations if ever present
        if orient in ("E", "W", "FE", "FW"):
            cw_um, ch_um = ch_um, cw_um

        x_um = (x_dbu - die_x0) / dbu_per_um
        y_um = (y_dbu - die_y0) / dbu_per_um
        nx = max(0.0, min(1.0, x_um / die_w_um))
        # Flip Y so top of silicon die is y=0 in canvas coordinates
        ny = max(0.0, min(1.0, 1.0 - (y_um + ch_um) / die_h_um))
        nw = max(0.0005, min(1.0 - nx, cw_um / die_w_um))
        nh = max(0.0005, min(1.0 - ny, ch_um / die_h_um))
        ppls_cells.append((nx, ny, nw, nh, mod_id, trust, heat))

    if lef_misses:
        raise SystemExit(f"No LEF size for {len(lef_misses)} placed cell types: {', '.join(sorted(lef_misses)[:8])}")

    # Draw static physical taps/decaps first, then buffers, so the logic cells sit cleanly on top
    ppls_cells.sort(key=lambda c: ({3: 0, 2: 1}.get(c[5], 2), c[4]))

    return {
        "dbu_per_um": dbu_per_um,
        "die_w_um": round(die_w_um, 3),
        "die_h_um": round(die_h_um, 3),
        "die_w_nm": die_w_nm,
        "die_h_nm": die_h_nm,
        "die_area_um2": round(die_w_um * die_h_um, 2),
        "total_placed_cells": len(raw_components),
        "ppls_cells": ppls_cells,
        "routed_nets": nets_count,
        "special_nets": specialnets_count,
        "sequential_ff_count": seq_count,
        "combinational_count": comb_count,
        "module_breakdown": breakdown,
        "lef_hits": lef_hits,
    }


def write_ppls(
    out_path: pathlib.Path,
    cells: list[tuple[float, float, float, float, int, int, float]],
    wire_count: int,
    die_w_nm: int,
    die_h_nm: int,
) -> bytes:
    buf = bytearray()
    buf.extend(PPLS_MAGIC)
    buf.extend(
        struct.pack(
            "<IIIII",
            PPLS_VERSION,
            len(cells),
            wire_count,
            die_w_nm,
            die_h_nm,
        )
    )
    for nx, ny, nw, nh, mod_id, trust, heat in cells:
        buf.extend(struct.pack("<ffffIIf", nx, ny, nw, nh, mod_id, trust, heat))
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(bytes(buf))
    return bytes(buf)


def pick_metric(m: dict[str, Any], *keys: str, default: Any = None) -> Any:
    for k in keys:
        if k in m and m[k] is not None:
            return m[k]
    # Also scan corner-suffixed OpenSTA keys (e.g. timing__setup__ws__corner:nom_tt_025C_1v80)
    for prefix in keys:
        if prefix.endswith("*"):
            p = prefix[:-1]
            vals = [v for kk, v in m.items() if kk.startswith(p) and isinstance(v, (int, float))]
            if vals:
                return min(vals)
    return default


def finite(value: Any) -> float | None:
    """`value` as a number, or None: an infinite slack means that no path was timed."""
    return float(value) if isinstance(value, (int, float)) and math.isfinite(value) else None


SIGNOFF_ERROR_COUNTS = ("magic_drc_errors", "netgen_lvs_errors", "antenna_violations")
SIGNOFF_SLACKS = ("setup_wns_ns", "hold_wns_ns")
# From resolved.json. Without them nobody knows which tool, process and clock the numbers are for.
SIGNOFF_SETTINGS = ("flow", "pdk", "std_cell_library", "design_name", "clock_period_ns")


def signoff_status(metrics: dict[str, Any]) -> tuple[str, list[str]]:
    """Signoff status and the reasons for anything other than `pass`.

    fail           a DRC, LVS or antenna error was counted
    incomplete     no error was counted, but a needed metric or setting is missing from the run
    timing_missed  the layout is clean, but the worst setup or hold slack is negative
    pass           all error counts are 0 and both slacks are at least 0
    """
    errors = [f"{k}={metrics[k]}" for k in SIGNOFF_ERROR_COUNTS if metrics.get(k)]
    lec = metrics.get("netlist_lec")
    if isinstance(lec, dict):
        if lec.get("status") != "proved_equiv":
            errors.append(f"netlist_lec={lec.get('status')}")
        if "mutant_control" in lec and lec.get("mutant_control") not in ("killed", "skipped"):
            errors.append(f"netlist_lec_mutant={lec.get('mutant_control')}")
        if "base_case_status" in lec and lec.get("base_case_status") != "proved":
            errors.append(f"netlist_lec_base_case={lec.get('base_case_status')}")
        if "base_case_mutant_control" in lec and lec.get("base_case_mutant_control") not in ("killed", "skipped"):
            errors.append(f"netlist_lec_base_case_mutant={lec.get('base_case_mutant_control')}")
        if "bmc_status" in lec and lec.get("bmc_status") != "proved":
            errors.append(f"netlist_lec_bmc={lec.get('bmc_status')}")
        if "bmc_mutant_control" in lec and lec.get("bmc_mutant_control") not in ("killed", "skipped"):
            errors.append(f"netlist_lec_bmc_mutant={lec.get('bmc_mutant_control')}")
    if errors:
        return "fail", errors
    missing = [f"{k} missing" for k in SIGNOFF_ERROR_COUNTS + SIGNOFF_SLACKS + SIGNOFF_SETTINGS if metrics.get(k) is None]
    if missing:
        return "incomplete", missing
    late = [f"{k}={metrics[k]}" for k in SIGNOFF_SLACKS if metrics[k] < 0]
    return ("timing_missed", late) if late else ("pass", [])


def extract_signoff_metrics(
    run_dir: pathlib.Path,
    def_info: dict[str, Any],
    gds_path: pathlib.Path | None,
    ppls_path: pathlib.Path,
    ppls_bytes: bytes,
    lec_report: dict[str, Any] | None = None,
) -> dict[str, Any]:
    metrics_path = run_dir / "final" / "metrics.json"
    raw_m: dict[str, Any] = {}
    if metrics_path.is_file():
        raw_m = json.loads(metrics_path.read_text(encoding="utf-8"))

    resolved = read_resolved(run_dir)
    clk_raw = resolved.get("CLOCK_PERIOD")
    clk_ns = finite(float(clk_raw)) if clk_raw is not None else None
    # "ws" is the worst slack over all corners
    wns = finite(pick_metric(raw_m, "timing__setup__ws", "timing__setup__ws__corner:*"))
    tns = pick_metric(
        raw_m,
        "timing__setup__tns",
        "timing__setup__tns__corner:nom_tt_025C_1v80",
        "timing__setup__tns__corner:*",
    )
    hold_wns = finite(pick_metric(raw_m, "timing__hold__ws", "timing__hold__ws__corner:*"))
    fmax_mhz: float | None = None
    if wns is not None and clk_ns is not None:
        eff_period = clk_ns - wns
        if eff_period > 0.01:
            fmax_mhz = round(1000.0 / eff_period, 2)

    core_area = pick_metric(raw_m, "design__core__area")
    inst_area = pick_metric(raw_m, "design__instance__area__stdcell", "design__instance__area")
    util = pick_metric(raw_m, "design__instance__utilization__stdcell", "design__instance__utilization")
    util_pct = round(float(util) * 100.0, 2) if isinstance(util, (int, float)) and float(util) <= 1.0 else (round(float(util), 2) if isinstance(util, (int, float)) else None)
    wirelen = pick_metric(raw_m, "route__wirelength", "route__wirelength__estimated")
    power_w = pick_metric(
        raw_m,
        "power__total",
        "power__total__corner:nom_tt_025C_1v80",
        "power__total__corner:*",
    )
    power_mw = round(float(power_w) * 1000.0, 4) if isinstance(power_w, (int, float)) else None
    drc_err = pick_metric(raw_m, "magic__drc_error__count")
    lvs_err = pick_metric(raw_m, "design__lvs_error__count")
    ant_err = pick_metric(raw_m, "route__antenna_violation__count", "antenna__violating__nets")
    slew_vio = pick_metric(raw_m, "design__max_slew_violation__count")
    fanout_vio = pick_metric(raw_m, "design__max_fanout_violation__count")
    cap_vio = pick_metric(raw_m, "design__max_cap_violation__count")
    unann_nets = pick_metric(raw_m, "timing__unannotated_net__count")
    unann_nets_filtered = pick_metric(raw_m, "timing__unannotated_net_filtered__count")
    stdcell_count = pick_metric(raw_m, "design__instance__count__stdcell")

    # CI sets LIBRELANE_VERSION to the version that it installs.
    ll_ver = (resolved.get("meta") or {}).get("librelane_version") or os.environ.get("LIBRELANE_VERSION")
    pdk = resolved.get("PDK")
    scl = resolved.get("STD_CELL_LIBRARY")
    design_name = resolved.get("DESIGN_NAME")

    bd = def_info["module_breakdown"]
    active_logic_cells = bd["pp_vault_gate"] + bd["pp_pmp_lock_byte"] + bd["pp_mac61_seq"] + bd["wrapper_logic"]

    metrics: dict[str, Any] = {
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "flow": f"LibreLane {ll_ver}" if ll_ver else None,
        "pdk": pdk,
        "std_cell_library": scl,
        "design_name": design_name,
        "clock_period_ns": clk_ns,
        "die_w_um": def_info["die_w_um"],
        "die_h_um": def_info["die_h_um"],
        "die_area_um2": def_info["die_area_um2"],
        "core_area_um2": round(float(core_area), 2) if isinstance(core_area, (int, float)) else None,
        "stdcell_area_um2": round(float(inst_area), 2) if isinstance(inst_area, (int, float)) else None,
        "utilization_pct": util_pct,
        "active_logic_cells": active_logic_cells,
        "ppls_cell_count": len(def_info["ppls_cells"]),
        "stdcell_count_metric": int(stdcell_count) if isinstance(stdcell_count, (int, float)) else len(def_info["ppls_cells"]),
        "total_placed_cells": def_info["total_placed_cells"],
        "filler_cells": bd["filler"],
        "tap_decap_cells": bd["physical_taps_decaps"],
        "cts_io_cells": bd["cts_and_io"],
        "sequential_ff_count": def_info["sequential_ff_count"],
        "combinational_count": def_info["combinational_count"],
        "routed_nets": def_info["routed_nets"],
        "wirelength_um": round(float(wirelen), 1) if isinstance(wirelen, (int, float)) else None,
        "setup_wns_ns": round(wns, 4) if wns is not None else None,
        "setup_tns_ns": round(float(tns), 4) if isinstance(tns, (int, float)) else None,
        "hold_wns_ns": round(hold_wns, 4) if hold_wns is not None else None,
        "fmax_mhz": fmax_mhz,
        "total_power_mw": power_mw,
        "magic_drc_errors": int(drc_err) if isinstance(drc_err, (int, float)) else None,
        "netgen_lvs_errors": int(lvs_err) if isinstance(lvs_err, (int, float)) else None,
        "antenna_violations": int(ant_err) if isinstance(ant_err, (int, float)) else None,
        "max_slew_violations": int(slew_vio) if isinstance(slew_vio, (int, float)) else None,
        "max_fanout_violations": int(fanout_vio) if isinstance(fanout_vio, (int, float)) else None,
        "max_cap_violations": int(cap_vio) if isinstance(cap_vio, (int, float)) else None,
        "unannotated_nets": int(unann_nets) if isinstance(unann_nets, (int, float)) else None,
        "unannotated_nets_filtered": int(unann_nets_filtered) if isinstance(unann_nets_filtered, (int, float)) else None,
        "module_breakdown": bd,
        "lef_exact_matches": def_info["lef_hits"],
        "lef_fallbacks": 0,  # a cell without a LEF size stops the script
        "gds_size_bytes": gds_path.stat().st_size if (gds_path and gds_path.is_file()) else 0,
        "gds_sha256": sha256_file(gds_path) if (gds_path and gds_path.is_file()) else "",
        "ppls_size_bytes": len(ppls_bytes),
        "ppls_sha256": sha256_file(ppls_path),
    }
    if lec_report is not None:
        metrics["netlist_lec"] = lec_report
    # The unrounded slacks decide: -0.00004 is a miss.
    status, reasons = signoff_status({**metrics, "setup_wns_ns": wns, "hold_wns_ns": hold_wns})
    return {"status": status, "status_reasons": reasons, **metrics}


def stream_live(endpoint: str, token: str, kind: str, module: str, text: str, active: bool = True) -> None:
    if not token:
        return
    parsed = urllib.parse.urlsplit(endpoint)
    q = [(k, v) for k, v in urllib.parse.parse_qsl(parsed.query, keep_blank_values=True) if k != "room"]
    q.append(("room", "soc"))
    url = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, parsed.path or "/", urllib.parse.urlencode(q), ""))
    payload = {
        "session_id": "physproof-soc-sky130",
        "active": active,
        "active_module": module,
        "model": "LibreLane SKY130A",
        "events": [
            {
                "kind": kind if kind in ("thinking", "tool", "lean", "status") else "status",
                "module": module,
                "model": "LibreLane SKY130A",
                "text": scrub(text)[:4096],
            }
        ],
    }
    req = urllib.request.Request(
        url,
        data=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
        method="POST",
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json; charset=utf-8",
            "X-PhysProof-Op": "ingest",
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            resp.read()
    except Exception as exc:
        print(f"[stream warn] {exc}", file=sys.stderr)


def publish_r2_file(endpoint: str, token: str, target_file: str, data: bytes, content_type: str) -> bool:
    if not token:
        return False
    req = urllib.request.Request(
        endpoint,
        data=data,
        method="PUT",
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": content_type,
            "X-PhysProof-File": target_file,
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=45) as resp:
            body = resp.read().decode("utf-8", errors="replace")
            print(f"[publish ok] {target_file}: {body}")
        return True
    except Exception as exc:
        print(f"[publish warn] {target_file}: {exc}", file=sys.stderr)
        return False


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Extract real SKY130 LibreLane DEF/LEF/metrics into PPLS soc-die.bin")
    ap.add_argument("--run-dir", default="runs/sky130_guard", help="LibreLane run directory")
    ap.add_argument("--design", default="tt_um_physproof_guard", help="Top module name")
    ap.add_argument("--lef", action="append", default=[], help="Optional explicit LEF file path(s)")
    ap.add_argument("--out-ppls", default="build/soc-die.bin", help="Output PPLS binary path")
    ap.add_argument("--out-metrics", default="build/sky130_metrics.json", help="Output SKY130 metrics JSON path")
    ap.add_argument("--lec-json", default="", help="Optional sky130_netlist_lec.py JSON report to merge into netlist_lec")
    ap.add_argument("--merge-manifest", default="", help="Optional existing soc.json path to merge eda.sky130_librelane into")
    ap.add_argument("--publish", action="store_true", help="Publish soc/soc-die.bin (and merged soc/manifest.json) to R2")
    ap.add_argument("--stream", action="store_true", help="Stream SKY130 signoff summary to room=soc")
    ap.add_argument("--endpoint", default=os.environ.get("PHYSPROOF_ENDPOINT", DEFAULT_ENDPOINT))
    args = ap.parse_args(argv)

    run_dir = pathlib.Path(args.run_dir)
    if not run_dir.is_absolute():
        run_dir = ROOT / run_dir

    def_path = run_dir / "final" / "def" / f"{args.design}.def"
    if not def_path.is_file():
        cands = sorted(run_dir.rglob(f"{args.design}.def"))
        if not cands:
            raise SystemExit(f"Real SKY130 DEF not found under {run_dir}")
        def_path = cands[-1]

    gds_path = run_dir / "final" / "gds" / f"{args.design}.gds"
    if not gds_path.is_file():
        gds_cands = sorted(run_dir.rglob(f"{args.design}.gds"))
        gds_path = gds_cands[-1] if gds_cands else None

    lef_paths = discover_lef_paths(run_dir, args.lef)
    lef_sizes = parse_lef_sizes(lef_paths)
    print(f"[sky130] DEF: {def_path.name} | LEFs loaded: {len(lef_paths)} ({len(lef_sizes)} macros)")

    def_info = parse_def(def_path, lef_sizes)
    out_ppls = pathlib.Path(args.out_ppls)
    if not out_ppls.is_absolute():
        out_ppls = ROOT / out_ppls
    ppls_bytes = write_ppls(
        out_ppls,
        def_info["ppls_cells"],
        def_info["routed_nets"],
        def_info["die_w_nm"],
        def_info["die_h_nm"],
    )

    lec_report: dict[str, Any] | None = None
    if args.lec_json:
        lpath = pathlib.Path(args.lec_json)
        if not lpath.is_absolute():
            lpath = ROOT / lpath
        if not lpath.is_file():
            raise SystemExit(f"SKY130 netlist LEC report not found: {lpath}")
        try:
            parsed_lec = json.loads(lpath.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            raise SystemExit(f"Cannot read {lpath}: {exc}")
        if not isinstance(parsed_lec, dict):
            raise SystemExit(f"Cannot read {lpath}: not a JSON object")
        lec_report = parsed_lec

    metrics = extract_signoff_metrics(run_dir, def_info, gds_path, out_ppls, ppls_bytes, lec_report=lec_report)
    out_metrics = pathlib.Path(args.out_metrics)
    if not out_metrics.is_absolute():
        out_metrics = ROOT / out_metrics
    out_metrics.parent.mkdir(parents=True, exist_ok=True)
    out_metrics.write_text(json.dumps(metrics, indent=2) + "\n", encoding="utf-8")

    status = metrics["status"]
    verdict = status.upper().replace("_", " ") + (f" ({', '.join(metrics['status_reasons'])})" if metrics["status_reasons"] else "")
    summary = (
        f"SKY130A LibreLane signoff {verdict}: {metrics['design_name']} "
        f"{metrics['die_w_um']}x{metrics['die_h_um']} um ({metrics['die_area_um2']} um^2) · "
        f"{metrics['ppls_cell_count']} placed cells ({metrics['active_logic_cells']} logic, {metrics['sequential_ff_count']} FF) · "
        f"{metrics['routed_nets']} nets · Fmax={metrics['fmax_mhz']} MHz · "
        f"DRC={metrics['magic_drc_errors']} LVS={metrics['netgen_lvs_errors']} · "
        f"soc-die.bin {metrics['ppls_size_bytes']} B"
    )
    print(summary)

    merged_bytes: bytes | None = None
    if args.merge_manifest:
        mpath = pathlib.Path(args.merge_manifest)
        if not mpath.is_absolute():
            mpath = ROOT / mpath
        if mpath.is_file():
            manifest = json.loads(mpath.read_text(encoding="utf-8"))
            manifest.setdefault("eda", {})["sky130_librelane"] = metrics
            merged_text = json.dumps(manifest, indent=2) + "\n"
            mpath.write_text(merged_text, encoding="utf-8")
            merged_bytes = merged_text.encode("utf-8")
            print(f"[sky130] Merged eda.sky130_librelane into {mpath.name}")

    if status in ("fail", "incomplete"):
        print(f"ERROR: SKY130 signoff {verdict}; nothing published", file=sys.stderr)
        return 3

    sync_token = os.environ.get("PHYSPROOF_SYNC_TOKEN", "")
    live_token = os.environ.get("PHYSPROOF_LIVE_TOKEN", "")

    if args.publish and not sync_token:
        print("ERROR: --publish needs PHYSPROOF_SYNC_TOKEN", file=sys.stderr)
        return 2
    if args.publish:
        ok_die = publish_r2_file(
            args.endpoint, sync_token, "soc/soc-die.bin", ppls_bytes, "application/octet-stream"
        )
        if not ok_die:
            return 2
        if merged_bytes is not None:
            ok_man = publish_r2_file(
                args.endpoint, sync_token, "soc/manifest.json", merged_bytes, "application/json; charset=utf-8"
            )
            if not ok_man:
                return 2

    if args.stream and live_token:
        stream_live(args.endpoint, live_token, "tool", "PhysProofSoC.SKY130", summary, active=False)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
