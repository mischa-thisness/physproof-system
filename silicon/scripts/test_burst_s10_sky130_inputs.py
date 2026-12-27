#!/usr/bin/env python3
"""extract_sky130_ppls.py: no invented cell sizes, tool versions or clocks, and honest trust flags."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import struct
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import extract_sky130_ppls as sky  # noqa: E402
from test_extract_sky130_ppls import CLEAN, DEF, LEF, RESOLVED  # noqa: E402


class RunInputTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = pathlib.Path(tmp.name)
        self.run_dir = self.tmp / "run"
        (self.run_dir / "final" / "def").mkdir(parents=True)
        (self.run_dir / "final" / "def" / "tt_um_physproof_guard.def").write_text(DEF, encoding="utf-8")
        (self.run_dir / "final" / "metrics.json").write_text(json.dumps(CLEAN), encoding="utf-8")
        self.lef = self.tmp / "cells.lef"
        self.lef.write_text(LEF, encoding="utf-8")
        self.resolved = self.run_dir / "resolved.json"
        self.resolved.write_text(json.dumps(RESOLVED), encoding="utf-8")
        self.die = self.tmp / "die.bin"
        self.published: list[str] = []

    def extract(self, *lefs: pathlib.Path) -> tuple[int, dict]:
        def fake_publish(endpoint: str, tok: str, target: str, data: bytes, content_type: str) -> bool:
            self.published.append(target)
            return True

        env = {"PHYSPROOF_SYNC_TOKEN": "t", "PHYSPROOF_LIVE_TOKEN": "", "PDK_ROOT": "", "HOME": str(self.tmp), "LIBRELANE_VERSION": ""}
        with (
            mock.patch.object(sky, "publish_r2_file", fake_publish),
            mock.patch.dict(os.environ, env),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            rc = sky.main([
                "--run-dir", str(self.run_dir), "--out-ppls", str(self.die), "--out-metrics", str(self.tmp / "m.json"),
                "--publish", *[arg for lef in lefs for arg in ("--lef", str(lef))],
            ])
        return rc, json.loads((self.tmp / "m.json").read_text(encoding="utf-8"))

    def assert_stops(self, message: str, *lefs: pathlib.Path) -> None:
        with self.assertRaises(SystemExit) as stop:
            self.extract(*lefs)
        self.assertIn(message, str(stop.exception.code))
        self.assertEqual((self.die.exists(), self.published), (False, []))

    def test_cell_without_a_lef_size_stops_the_run(self) -> None:
        self.assert_stops("sky130_fd_sc_hd__and2_1, sky130_fd_sc_hd__dfxtp_1")
        self.lef.write_text(LEF.split("END", 1)[0] + "END sky130_fd_sc_hd__and2_1\n", encoding="utf-8")
        self.assert_stops("No LEF size for 1 placed cell types: sky130_fd_sc_hd__dfxtp_1", self.lef)

    def test_missing_lef_argument_stops_the_run(self) -> None:
        self.assert_stops("LEF file not found", self.lef, self.tmp / "absent.lef")

    def test_unreadable_resolved_json_stops_the_run(self) -> None:
        for text in ("{ broken", "[]"):
            with self.subTest(text=text):
                self.resolved.write_text(text, encoding="utf-8")
                self.assert_stops("resolved.json", self.lef)

    def test_without_resolved_json_nothing_is_claimed_or_published(self) -> None:
        self.resolved.unlink()
        rc, metrics = self.extract(self.lef)
        self.assertEqual((rc, metrics["status"], self.published), (3, "incomplete", []))
        for key in ("flow", "pdk", "std_cell_library", "clock_period_ns", "fmax_mhz"):
            self.assertIsNone(metrics[key], key)
        self.assertIn("clock_period_ns missing", metrics["status_reasons"])

    def test_each_setting_is_needed(self) -> None:
        for key in RESOLVED:
            with self.subTest(key=key):
                self.resolved.write_text(json.dumps({k: v for k, v in RESOLVED.items() if k != key}), encoding="utf-8")
                rc, metrics = self.extract(self.lef)
                self.assertEqual((rc, metrics["status"], len(metrics["status_reasons"])), (3, "incomplete", 1))

    def test_complete_run_uses_its_own_values(self) -> None:
        self.resolved.write_text(json.dumps({**RESOLVED, "meta": {"librelane_version": "9.9"}, "CLOCK_PERIOD": 10}), encoding="utf-8")
        rc, metrics = self.extract(self.lef)
        self.assertEqual((rc, metrics["status"], metrics["flow"], metrics["clock_period_ns"]), (0, "pass", "LibreLane 9.9", 10.0))
        self.assertEqual(metrics["fmax_mhz"], round(1000.0 / (10 - CLEAN["timing__setup__ws"]), 2))
        self.assertEqual((metrics["lef_exact_matches"], metrics["lef_fallbacks"]), (2, 0))
        x, y, w, h, module, trust, heat = struct.unpack_from("<ffffIIf", self.die.read_bytes(), 24)
        self.assertAlmostEqual(w, 7.36 / 185.515, places=6)  # the flip-flop of pp_pmp_lock_byte comes first


class TrustFlagTests(unittest.TestCase):
    def test_only_compared_modules_get_the_proved_flag(self) -> None:
        for instance, module, trust in (
            ("u_vgate._1_", 1, 1),
            ("u_lock._1_", 2, 1),
            ("u_mac61._1_", 3, 4),
            ("msg_reg[3]_sky130", 3, 4),
            ("_0412_", 4, 4),
        ):
            with self.subTest(instance=instance):
                self.assertEqual(sky.classify_cell(instance, "sky130_fd_sc_hd__nand2_1")[:2], (module, trust))

    def test_logic_is_still_drawn_over_taps_and_buffers(self) -> None:
        names = {"_9_": "nand2_1", "u_lock._1_": "nand2_1", "clkbuf_0": "clkbuf_1", "tap_1": "tapvpwrvgnd_1"}
        rows = "\n".join(f"- {i} sky130_fd_sc_hd__{m} + PLACED ( 1000 1000 ) N ;" for i, m in names.items())
        sizes = {f"sky130_fd_sc_hd__{m}": (1.0, 2.72) for m in names.values()}
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "x.def"
            path.write_text(f"UNITS DISTANCE MICRONS 1000 ;\nDIEAREA ( 0 0 ) ( 9000 9000 ) ;\nCOMPONENTS 4 ;\n{rows}\nEND COMPONENTS\n", encoding="utf-8")
            cells = sky.parse_def(path, sizes)["ppls_cells"]
        self.assertEqual([c[4] for c in cells], [6, 5, 2, 4])


if __name__ == "__main__":
    unittest.main()
