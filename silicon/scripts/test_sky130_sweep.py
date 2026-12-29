#!/usr/bin/env python3
"""Unit tests for the LibreLane 3.0.17 SKY130A sweep helper (`silicon/scripts/sky130_sweep.py`)."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import sky130_sweep as sw  # noqa: E402
from test_extract_sky130_ppls import CLEAN, DEF, LEF, RESOLVED  # noqa: E402


class Sky130SweepTests(unittest.TestCase):
    def test_dry_run_exits_zero_and_plans_all_points(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = sw.main(["--dry-run"])
        self.assertEqual(rc, 0)
        text = out.getvalue()
        self.assertIn("area0_u40_d55", text)
        self.assertIn("delay4_u40_d55", text)
        self.assertIn("7 sweep points planned", text)

    def test_unknown_point_fails_closed(self) -> None:
        with self.assertRaises(SystemExit):
            sw.select_points(["nonexistent_point"])

    def test_build_point_config_resolves_dir_prefix_and_overrides(self) -> None:
        base_path = sw.ROOT / "eda" / "sky130_guard.json"
        base_cfg = json.loads(base_path.read_text(encoding="utf-8"))
        pt = sw.SweepPoint("delay4_u35_d50", "DELAY 4", 35, 50, 20.0)
        cfg = sw.build_point_config(base_cfg, pt, base_path)
        self.assertEqual(cfg["SYNTH_STRATEGY"], "DELAY 4")
        self.assertEqual(cfg["FP_CORE_UTIL"], 35)
        self.assertEqual(cfg["PL_TARGET_DENSITY_PCT"], 50)
        self.assertEqual(cfg["CLOCK_PERIOD"], 20.0)
        self.assertFalse(cfg["VERILOG_FILES"][0].startswith("dir::"))
        self.assertTrue(cfg["VERILOG_FILES"][0].endswith("rtl/physproof_soc.v"))

    def test_librelane_cmd_puts_dockerized_before_force_run_dir_and_fallback_resolves(self) -> None:
        cfg_p = sw.ROOT / "runs" / "sky130_sweep" / "delay4_u40_d55" / "config.json"
        run_p = sw.ROOT / "runs" / "sky130_sweep" / "delay4_u40_d55" / "run"
        cmd = sw.build_librelane_cmd(cfg_p, run_p, "sweep_delay4_u40_d55", "/pdk", dockerized=True)
        self.assertLess(cmd.index("--dockerized"), cmd.index("--force-run-dir"))
        self.assertEqual(cmd[cmd.index("--force-run-dir") + 1], "runs/sky130_sweep/delay4_u40_d55/run")
        with tempfile.TemporaryDirectory() as tmp:
            pt_dir = pathlib.Path(tmp) / "delay4_u40_d55"
            fb = pt_dir / "runs" / "RUN_2026-12-29_00-00-00"
            (fb / "final").mkdir(parents=True)
            (fb / "final" / "metrics.json").write_text("{}", encoding="utf-8")
            self.assertEqual(sw.resolve_run_dir(pt_dir / "run"), fb)

    def test_collect_only_summarizes_and_selects_timing_clean_winner(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            t = pathlib.Path(tmp)
            out_dir = t / "sweep"
            for name, wns, area in (
                ("area0_u40_d55", -1.3792, 42331.08),
                ("delay4_u40_d55", 0.85, 44100.0),
            ):
                run = out_dir / name / "run"
                (run / "final" / "def").mkdir(parents=True)
                (run / "final" / "def" / "tt_um_physproof_guard.def").write_text(DEF, encoding="utf-8")
                (run / "cells.lef").write_text(LEF, encoding="utf-8")
                (run / "resolved.json").write_text(
                    json.dumps({**RESOLVED, "CELL_LEFS": [str(run / "cells.lef")]}), encoding="utf-8"
                )
                (run / "final" / "metrics.json").write_text(
                    json.dumps({**CLEAN, "timing__setup__ws": wns, "design__die__area": area, "power__total": 0.0075}),
                    encoding="utf-8",
                )
            out_json = t / "sweep.json"
            out_md = t / "sweep.md"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = sw.main(
                    [
                        "--collect-only",
                        "--points", "area0_u40_d55", "delay4_u40_d55",
                        "--out-dir", str(out_dir),
                        "--out-json", str(out_json),
                        "--out-md", str(out_md),
                    ]
                )
            self.assertEqual(rc, 0)
            rep = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(len(rep["points"]), 2)
            self.assertEqual(rep["winner"]["name"], "delay4_u40_d55")
            self.assertTrue(rep["winner"]["timing_clean"])
            self.assertGreater(rep["winner"]["fmax_mhz"], 50.0)
            md = out_md.read_text(encoding="utf-8")
            self.assertIn("| `delay4_u40_d55` | `DELAY 4` |", md)


if __name__ == "__main__":
    unittest.main()
