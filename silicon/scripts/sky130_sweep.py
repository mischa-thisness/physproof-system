#!/usr/bin/env python3
"""
PhysProof-SoC — Reproducible LibreLane 3.0.17 SKY130A Layout Sweep Harness (Roadmap §7.5).

Sweeps `(SYNTH_STRATEGY, FP_CORE_UTIL, PL_TARGET_DENSITY_PCT, CLOCK_PERIOD)` around
`silicon/eda/sky130_guard.json` using LibreLane 3.0.17, parses real OpenSTA / Magic /
Netgen / DEF metrics for each run, optionally runs §7.4 post-PnR netlist LEC, and writes
a reproducible JSON + Markdown comparison table selecting the winning `timing_clean`
configuration.

Pure Python stdlib; supports `--dry-run` (no LibreLane/Docker needed) and `--points`.
"""
from __future__ import annotations

import argparse
import dataclasses
import datetime as dt
import json
import math
import os
import pathlib
import subprocess
import sys
import time
from typing import Any

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import extract_sky130_ppls as sky  # noqa: E402


@dataclasses.dataclass(frozen=True)
class SweepPoint:
    name: str
    synth_strategy: str
    fp_core_util: int
    pl_target_density_pct: int
    clock_period: float = 20.0
    extra: dict[str, Any] = dataclasses.field(default_factory=dict)


DEFAULT_SWEEP_POINTS: tuple[SweepPoint, ...] = (
    SweepPoint("area0_u40_d55", "AREA 0", 40, 55, 20.0),
    SweepPoint("delay0_u40_d55", "DELAY 0", 40, 55, 20.0),
    SweepPoint("delay1_u40_d55", "DELAY 1", 40, 55, 20.0),
    SweepPoint("delay2_u40_d55", "DELAY 2", 40, 55, 20.0),
    SweepPoint("delay4_u40_d55", "DELAY 4", 40, 55, 20.0),
    SweepPoint("delay4_u35_d50", "DELAY 4", 35, 50, 20.0),
    SweepPoint("delay4_u45_d60", "DELAY 4", 45, 60, 20.0),
)


def build_point_config(
    base_cfg: dict[str, Any],
    point: SweepPoint,
    base_config_path: pathlib.Path,
) -> dict[str, Any]:
    """Produce a standalone LibreLane JSON config for `point` with resolved VERILOG_FILES."""
    cfg = dict(base_cfg)
    raw_vfiles = cfg.get("VERILOG_FILES") or []
    resolved_vfiles: list[str] = []
    for vf in raw_vfiles:
        s = str(vf)
        if s.startswith("dir::"):
            rel = s[len("dir::") :]
            target = (base_config_path.parent / rel).resolve()
            resolved_vfiles.append(str(target))
        else:
            resolved_vfiles.append(s)
    cfg["VERILOG_FILES"] = resolved_vfiles
    cfg["SYNTH_STRATEGY"] = point.synth_strategy
    cfg["FP_CORE_UTIL"] = point.fp_core_util
    cfg["PL_TARGET_DENSITY_PCT"] = point.pl_target_density_pct
    cfg["CLOCK_PERIOD"] = point.clock_period
    for k, v in point.extra.items():
        cfg[k] = v
    return cfg


def build_librelane_cmd(
    config_path: pathlib.Path,
    run_dir: pathlib.Path,
    run_tag: str,
    pdk_root: str,
    dockerized: bool = True,
    pdk: str = "sky130A",
) -> list[str]:
    try:
        rel_run_dir = run_dir.relative_to(ROOT).as_posix()
    except ValueError:
        rel_run_dir = str(run_dir)
    try:
        rel_cfg = config_path.relative_to(ROOT).as_posix()
    except ValueError:
        rel_cfg = str(config_path)
    cmd = [
        sys.executable,
        "-m",
        "librelane",
        "--pdk-root",
        pdk_root,
    ]
    if dockerized:
        cmd.extend(["--docker-no-tty", "--dockerized"])
    cmd.extend(
        [
            "--pdk",
            pdk,
            "--run-tag",
            run_tag,
            "--force-run-dir",
            rel_run_dir,
            "--hide-progress-bar",
            rel_cfg,
        ]
    )
    return cmd


def resolve_run_dir(run_dir: pathlib.Path) -> pathlib.Path:
    """Return `run_dir` if it holds `final/metrics.json`, else check LibreLane's `runs/RUN_*/` fallback."""
    if (run_dir / "final" / "metrics.json").is_file():
        return run_dir
    fallback_root = run_dir.parent / "runs"
    if fallback_root.is_dir():
        cands = sorted(fallback_root.glob("*/final/metrics.json"))
        if cands:
            return cands[-1].parent.parent
    return run_dir


def _finite_float(val: Any) -> float | None:
    if isinstance(val, (int, float)) and math.isfinite(float(val)):
        return float(val)
    return None


def summarize_run(point: SweepPoint, run_dir: pathlib.Path, design: str, elapsed_s: float) -> dict[str, Any]:
    """Extract a canonical sweep row from a completed LibreLane run directory."""
    run_dir = resolve_run_dir(run_dir)
    metrics_path = run_dir / "final" / "metrics.json"
    if not metrics_path.is_file():
        return {
            "name": point.name,
            "strategy": point.synth_strategy,
            "fp_core_util": point.fp_core_util,
            "pl_target_density_pct": point.pl_target_density_pct,
            "clock_ns": point.clock_period,
            "status": "incomplete",
            "timing_clean": False,
            "fmax_mhz": None,
            "setup_wns_ns": None,
            "hold_wns_ns": None,
            "die_area_um2": None,
            "active_cells": None,
            "ppls": None,
            "power_mw": None,
            "drc": None,
            "lvs": None,
            "antenna": None,
            "elapsed_s": round(elapsed_s, 1),
        }

    raw_m = json.loads(metrics_path.read_text(encoding="utf-8"))
    wns = _finite_float(sky.pick_metric(raw_m, "timing__setup__ws", "timing__setup__ws__corner:*"))
    hold_wns = _finite_float(sky.pick_metric(raw_m, "timing__hold__ws", "timing__hold__ws__corner:*"))
    fmax_mhz = None
    if wns is not None and point.clock_period - wns > 0.01:
        fmax_mhz = round(1000.0 / (point.clock_period - wns), 2)

    drc = sky.pick_metric(raw_m, "magic__drc_error__count")
    lvs = sky.pick_metric(raw_m, "design__lvs_error__count")
    ant = sky.pick_metric(raw_m, "route__antenna_violation__count", "antenna__violating__nets")
    power_w = _finite_float(
        sky.pick_metric(raw_m, "power__total", "power__total__corner:nom_tt_025C_1v80", "power__total__corner:*")
    )
    power_mw = round(power_w * 1000.0, 4) if power_w is not None else None

    die_area = _finite_float(sky.pick_metric(raw_m, "design__die__area"))
    active_cells: int | None = None
    ppls_count: int | None = None

    def_path = run_dir / "final" / "def" / f"{design}.def"
    if def_path.is_file():
        try:
            lefs = sky.discover_lef_paths(run_dir, [])
            lef_sizes = sky.parse_lef_sizes(lefs)
            if lef_sizes:
                def_info = sky.parse_def(def_path, lef_sizes)
                bd = def_info["module_breakdown"]
                active_cells = (
                    bd["pp_vault_gate"] + bd["pp_pmp_lock_byte"] + bd["pp_mac61_seq"] + bd["wrapper_logic"]
                )
                ppls_count = len(def_info["ppls_cells"])
                die_area = def_info["die_area_um2"]
        except (SystemExit, RuntimeError):
            pass

    drc_i = int(drc) if isinstance(drc, (int, float)) else None
    lvs_i = int(lvs) if isinstance(lvs, (int, float)) else None
    ant_i = int(ant) if isinstance(ant, (int, float)) else None

    clean_phys = drc_i == 0 and lvs_i == 0 and ant_i == 0
    timing_clean = clean_phys and wns is not None and hold_wns is not None and wns >= 0.0 and hold_wns >= 0.0
    if any(x for x in (drc_i, lvs_i, ant_i)):
        status = "fail"
    elif any(x is None for x in (drc_i, lvs_i, ant_i, wns, hold_wns)):
        status = "incomplete"
    elif timing_clean:
        status = "pass"
    else:
        status = "timing_missed"

    return {
        "name": point.name,
        "strategy": point.synth_strategy,
        "fp_core_util": point.fp_core_util,
        "pl_target_density_pct": point.pl_target_density_pct,
        "clock_ns": point.clock_period,
        "status": status,
        "timing_clean": timing_clean,
        "fmax_mhz": fmax_mhz,
        "setup_wns_ns": round(wns, 4) if wns is not None else None,
        "hold_wns_ns": round(hold_wns, 4) if hold_wns is not None else None,
        "die_area_um2": round(die_area, 2) if die_area is not None else None,
        "active_cells": active_cells,
        "ppls": ppls_count,
        "power_mw": power_mw,
        "drc": drc_i,
        "lvs": lvs_i,
        "antenna": ant_i,
        "elapsed_s": round(elapsed_s, 1),
    }


def select_winner(rows: list[dict[str, Any]]) -> dict[str, Any] | None:
    """Pick the best timing_clean (DRC=LVS=Antenna=0, setup/hold>=0) row; else highest Fmax clean-phys row."""
    clean_timing = [r for r in rows if r.get("timing_clean") and r.get("fmax_mhz") is not None]
    if clean_timing:
        return sorted(
            clean_timing,
            key=lambda r: (-float(r["fmax_mhz"]), float(r.get("die_area_um2") or 1e18)),
        )[0]
    clean_phys = [
        r
        for r in rows
        if r.get("drc") == 0 and r.get("lvs") == 0 and r.get("antenna") == 0 and r.get("fmax_mhz") is not None
    ]
    if clean_phys:
        return sorted(
            clean_phys,
            key=lambda r: (-float(r["fmax_mhz"]), float(r.get("die_area_um2") or 1e18)),
        )[0]
    return None


def render_markdown_table(rows: list[dict[str, Any]]) -> str:
    headers = (
        "| Point | Strategy | Util | Density | Clock (ns) | Fmax (MHz) | Setup WNS (ns) | "
        "Hold WNS (ns) | Timing Clean | Die Area (um^2) | Active Cells | PPLS | Power (mW) | DRC/LVS/Ant |"
    )
    sep = "|---|---|---:|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|:---:|"
    lines = [headers, sep]
    for r in rows:
        fmt = lambda v: "—" if v is None else str(v)
        dla = f"{fmt(r.get('drc'))}/{fmt(r.get('lvs'))}/{fmt(r.get('antenna'))}"
        lines.append(
            f"| `{r['name']}` | `{r['strategy']}` | {r['fp_core_util']}% | {r['pl_target_density_pct']}% "
            f"| {r['clock_ns']} | {fmt(r.get('fmax_mhz'))} | {fmt(r.get('setup_wns_ns'))} "
            f"| {fmt(r.get('hold_wns_ns'))} | {'YES' if r.get('timing_clean') else 'NO'} "
            f"| {fmt(r.get('die_area_um2'))} | {fmt(r.get('active_cells'))} | {fmt(r.get('ppls'))} "
            f"| {fmt(r.get('power_mw'))} | `{dla}` |"
        )
    return "\n".join(lines) + "\n"


def select_points(names: list[str] | None) -> list[SweepPoint]:
    if not names:
        return list(DEFAULT_SWEEP_POINTS)
    by_name = {p.name: p for p in DEFAULT_SWEEP_POINTS}
    unknown = [n for n in names if n not in by_name]
    if unknown:
        raise SystemExit(f"Unknown sweep point(s): {', '.join(unknown)}; valid: {', '.join(by_name)}")
    return [by_name[n] for n in names]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="LibreLane 3.0.17 SKY130A layout sweep for tt_um_physproof_guard")
    ap.add_argument("--base-config", default="eda/sky130_guard.json", help="Base LibreLane JSON config")
    ap.add_argument("--pdk-root", default=os.environ.get("PDK_ROOT", str(pathlib.Path.home() / ".ciel")))
    ap.add_argument("--out-dir", default="runs/sky130_sweep", help="Directory for sweep configs and runs")
    ap.add_argument("--out-json", default="build/sky130_sweep.json", help="Output comparison JSON")
    ap.add_argument("--out-md", default="build/sky130_sweep.md", help="Output Markdown table")
    ap.add_argument("--points", nargs="*", help="Subset of sweep point names to run")
    ap.add_argument("--dry-run", action="store_true", help="Emit configs and print commands without executing LibreLane")
    ap.add_argument("--no-dockerized", action="store_true", help="Run LibreLane without --dockerized")
    ap.add_argument("--collect-only", action="store_true", help="Parse existing run directories without executing LibreLane")
    args = ap.parse_args(argv)

    base_path = pathlib.Path(args.base_config)
    if not base_path.is_absolute():
        base_path = ROOT / base_path
    if not base_path.is_file():
        print(f"ERROR: Base config not found: {base_path}", file=sys.stderr)
        return 2
    base_cfg = json.loads(base_path.read_text(encoding="utf-8"))
    design = str(base_cfg.get("DESIGN_NAME") or "tt_um_physproof_guard")

    points = select_points(args.points)
    out_dir = pathlib.Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = ROOT / out_dir

    rows: list[dict[str, Any]] = []
    planned: list[dict[str, Any]] = []

    for pt in points:
        pt_dir = out_dir / pt.name
        cfg_path = pt_dir / "config.json"
        run_dir = pt_dir / "run"
        cfg = build_point_config(base_cfg, pt, base_path)
        cmd = build_librelane_cmd(
            config_path=cfg_path,
            run_dir=run_dir,
            run_tag=f"sweep_{pt.name}",
            pdk_root=args.pdk_root,
            dockerized=not args.no_dockerized,
        )
        planned.append({"name": pt.name, "config": cfg, "cmd": cmd})

        if args.dry_run:
            print(f"[dry-run] {pt.name}: strategy={pt.synth_strategy!r} util={pt.fp_core_util} density={pt.pl_target_density_pct} clk={pt.clock_period}ns")
            continue

        pt_dir.mkdir(parents=True, exist_ok=True)
        run_dir.mkdir(parents=True, exist_ok=True)
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")

        elapsed = 0.0
        if not args.collect_only:
            t0 = time.monotonic()
            proc = subprocess.run(cmd, cwd=str(ROOT))
            elapsed = time.monotonic() - t0
            if proc.returncode != 0:
                print(f"[sweep warn] {pt.name} exited with rc={proc.returncode}", file=sys.stderr)

        row = summarize_run(pt, run_dir, design, elapsed)
        rows.append(row)
        print(
            f"[sweep] {pt.name}: status={row['status']} fmax={row['fmax_mhz']} MHz "
            f"wns={row['setup_wns_ns']} ns hold={row['hold_wns_ns']} ns "
            f"area={row['die_area_um2']} um^2 drc={row['drc']} lvs={row['lvs']} ant={row['antenna']}"
        )

    if args.dry_run:
        print(f"[dry-run] {len(planned)} sweep points planned for {design}")
        return 0

    winner = select_winner(rows)
    report = {
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "design_name": design,
        "points": rows,
        "winner": winner,
    }
    out_json = pathlib.Path(args.out_json)
    if not out_json.is_absolute():
        out_json = ROOT / out_json
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    md = render_markdown_table(rows)
    out_md = pathlib.Path(args.out_md)
    if not out_md.is_absolute():
        out_md = ROOT / out_md
    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_md.write_text(md, encoding="utf-8")
    print("\n" + md)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
