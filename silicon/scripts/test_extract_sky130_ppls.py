#!/usr/bin/env python3
"""Unit tests for the signoff status computed by silicon/scripts/extract_sky130_ppls.py."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import extract_sky130_ppls as sky  # noqa: E402

DEF = """VERSION 5.8 ;
UNITS DISTANCE MICRONS 1000 ;
DIEAREA ( 0 0 ) ( 185515 196235 ) ;
COMPONENTS 2 ;
    - u_mac61._1_ sky130_fd_sc_hd__and2_1 + PLACED ( 10000 10000 ) N ;
    - u_lock._2_ sky130_fd_sc_hd__dfxtp_1 + PLACED ( 20000 10000 ) N ;
END COMPONENTS
NETS 2 ;
END DESIGN
"""
LEF = """MACRO sky130_fd_sc_hd__and2_1
  SIZE 2.300 BY 2.720 ;
END sky130_fd_sc_hd__and2_1
MACRO sky130_fd_sc_hd__dfxtp_1
  SIZE 7.360 BY 2.720 ;
END sky130_fd_sc_hd__dfxtp_1
"""
RESOLVED = {
    "meta": {"librelane_version": "3.0.17"},
    "PDK": "sky130A",
    "STD_CELL_LIBRARY": "sky130_fd_sc_hd",
    "DESIGN_NAME": "tt_um_physproof_guard",
    "CLOCK_PERIOD": 20.0,
}
CLEAN = {
    "magic__drc_error__count": 0,
    "design__lvs_error__count": 0,
    "antenna__violating__nets": 0,
    "timing__setup__ws": 0.25,
    "timing__hold__ws": 0.1111,
}


class SignoffStatusTests(unittest.TestCase):
    def extract(self, raw: dict, *flags: str, token: str = "") -> tuple[int, dict, str, list[str]]:
        """Run the script on a small run directory; returns exit code, metrics, output, published files."""
        published: list[str] = []

        def fake_publish(endpoint: str, tok: str, target: str, data: bytes, content_type: str) -> bool:
            published.append(target)
            return True

        with tempfile.TemporaryDirectory() as tmp:
            run = pathlib.Path(tmp) / "run"
            (run / "final" / "def").mkdir(parents=True)
            (run / "final" / "def" / "tt_um_physproof_guard.def").write_text(DEF, encoding="utf-8")
            (run / "final" / "metrics.json").write_text(json.dumps(raw), encoding="utf-8")
            (run / "cells.lef").write_text(LEF, encoding="utf-8")
            (run / "resolved.json").write_text(json.dumps({**RESOLVED, "CELL_LEFS": [str(run / "cells.lef")]}), encoding="utf-8")
            manifest = pathlib.Path(tmp) / "soc.json"
            manifest.write_text("{}", encoding="utf-8")
            out = io.StringIO()
            env = {"PHYSPROOF_SYNC_TOKEN": token, "PHYSPROOF_LIVE_TOKEN": "", "PDK_ROOT": "", "HOME": tmp}
            with (
                mock.patch.object(sky, "publish_r2_file", fake_publish),
                mock.patch.dict(os.environ, env),
                contextlib.redirect_stdout(out),
                contextlib.redirect_stderr(out),
            ):
                rc = sky.main([
                    "--run-dir", str(run), "--out-ppls", f"{tmp}/die.bin", "--out-metrics", f"{tmp}/m.json",
                    "--merge-manifest", str(manifest), *flags,
                ])
            merged = json.loads(manifest.read_text(encoding="utf-8"))["eda"]["sky130_librelane"]
            self.assertEqual(merged, json.loads(pathlib.Path(f"{tmp}/m.json").read_text(encoding="utf-8")))
        return rc, merged, out.getvalue(), published

    def test_clean_layout_with_nonnegative_slack_passes(self) -> None:
        rc, metrics, out, published = self.extract(CLEAN, "--publish", token="t")
        self.assertEqual((rc, metrics["status"], metrics["status_reasons"]), (0, "pass", []))
        self.assertIn("signoff PASS", out)
        self.assertEqual(published, ["soc/soc-die.bin", "soc/manifest.json"])

    def test_negative_slack_is_not_a_pass(self) -> None:
        # Slacks of the hardened tt_um_physproof_guard at a 20 ns clock.
        rc, metrics, out, published = self.extract({**CLEAN, "timing__setup__ws": -14.5528}, "--publish", token="t")
        self.assertEqual((rc, metrics["status"]), (0, "timing_missed"))
        self.assertEqual(metrics["status_reasons"], ["setup_wns_ns=-14.5528"])
        self.assertIn("TIMING MISSED", out)
        self.assertNotIn("PASS", out)
        self.assertEqual(len(published), 2)

    def test_worst_corner_counts_when_there_is_no_summary_value(self) -> None:
        raw = {k: v for k, v in CLEAN.items() if k != "timing__setup__ws"}
        raw["timing__setup__ws__corner:nom_tt_025C_1v80"] = 1.0
        raw["timing__setup__ws__corner:nom_ss_100C_1v60"] = -2.0
        self.assertEqual(self.extract(raw)[1]["status"], "timing_missed")

    def test_layout_errors_fail_and_publish_nothing(self) -> None:
        for key in ("magic__drc_error__count", "design__lvs_error__count", "antenna__violating__nets"):
            with self.subTest(metric=key):
                rc, metrics, _, published = self.extract({**CLEAN, key: 3, "timing__setup__ws": -1.0}, "--publish", token="t")
                self.assertEqual((rc, metrics["status"], published), (3, "fail", []))

    def test_missing_metric_is_incomplete(self) -> None:
        for key in CLEAN:
            with self.subTest(metric=key):
                raw = {k: v for k, v in CLEAN.items() if k != key}
                rc, metrics, _, published = self.extract(raw, "--publish", token="t")
                self.assertEqual((rc, metrics["status"], published), (3, "incomplete", []))

    def test_slack_that_is_not_a_finite_number_is_incomplete(self) -> None:
        # OpenSTA reports an infinite slack when no path is constrained, which says nothing about the timing.
        for value in (float("inf"), float("nan")):
            for key in ("timing__setup__ws", "timing__hold__ws"):
                with self.subTest(metric=key, value=value):
                    rc, metrics, _, published = self.extract({**CLEAN, key: value}, "--publish", token="t")
                    self.assertEqual((rc, metrics["status"], published), (3, "incomplete", []))
                    json.dumps(metrics, allow_nan=False)

    def test_small_negative_slack_is_not_rounded_to_a_pass(self) -> None:
        self.assertEqual(self.extract({**CLEAN, "timing__setup__ws": -0.00004})[1]["status"], "timing_missed")

    def test_publish_without_token_is_an_error(self) -> None:
        self.assertEqual(self.extract(CLEAN, "--publish")[0], 2)

    def test_mac61_seq_cells_grouped_under_pp_mac61_seq(self) -> None:
        for inst in (
            "u_mac61._1_",
            "mac_tag[0]_sky130_fd_sc_hd__dfrtp_2_Q",
            "mac_done_sky130_fd_sc_hd__dfrtp_2_Q",
            "mac_ok_sky130_fd_sc_hd__nor3_2_Y",
            "msg_reg[5]_sky130_fd_sc_hd__dfrtp_2_Q",
        ):
            with self.subTest(inst=inst):
                mod_id, trust, _, bucket, is_filler = sky.classify_cell(inst, "sky130_fd_sc_hd__and2_1")
                self.assertEqual((mod_id, trust, bucket, is_filler), (3, 4, "pp_mac61_seq", False))
        # Wrapper-owned mac_start_reg stays in wrapper_logic (not pp_mac61_seq)
        mod_id, trust, _, bucket, _ = sky.classify_cell("mac_start_reg_sky130_fd_sc_hd__dfstp_2_Q", "sky130_fd_sc_hd__dfstp_2")
        self.assertEqual((mod_id, trust, bucket), (4, 4, "wrapper_logic"))
        rc, metrics, _, _ = self.extract(CLEAN)
        self.assertEqual(rc, 0)
        self.assertEqual(metrics["module_breakdown"]["pp_mac61_seq"], 1)
        self.assertNotIn("pp_mac61_unit", metrics["module_breakdown"])
        self.assertEqual(metrics["active_logic_cells"], 2)

    def test_lec_json_merged_and_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lec_ok = pathlib.Path(tmp) / "lec_ok.json"
            lec_ok.write_text(
                json.dumps(
                    {
                        "status": "proved_equiv",
                        "mutant_control": "killed",
                        "base_case_status": "proved",
                        "base_case_mutant_control": "killed",
                        "bmc_status": "proved",
                        "bmc_mutant_control": "killed",
                        "equiv_cells_proven": 147,
                    }
                ),
                encoding="utf-8",
            )
            rc, metrics, _, published = self.extract(
                {
                    **CLEAN,
                    "design__max_slew_violation__count": 141,
                    "design__max_fanout_violation__count": 1,
                    "design__max_cap_violation__count": 0,
                    "timing__unannotated_net__count": 24,
                    "timing__unannotated_net_filtered__count": 0,
                },
                "--lec-json",
                str(lec_ok),
                "--publish",
                token="t",
            )
            self.assertEqual((rc, metrics["status"]), (0, "pass"))
            self.assertEqual(metrics["max_slew_violations"], 141)
            self.assertEqual(metrics["max_fanout_violations"], 1)
            self.assertEqual(metrics["max_cap_violations"], 0)
            self.assertEqual(metrics["unannotated_nets"], 24)
            self.assertEqual(metrics["unannotated_nets_filtered"], 0)
            self.assertEqual(metrics["netlist_lec"]["status"], "proved_equiv")
            self.assertEqual(metrics["netlist_lec"]["mutant_control"], "killed")
            self.assertEqual(metrics["netlist_lec"]["base_case_status"], "proved")
            self.assertEqual(metrics["netlist_lec"]["bmc_status"], "proved")
            self.assertEqual(len(published), 2)

            lec_fail = pathlib.Path(tmp) / "lec_fail.json"
            lec_fail.write_text(json.dumps({"status": "fail", "mutant_control": "not_run"}), encoding="utf-8")
            rc2, metrics2, _, pub2 = self.extract(CLEAN, "--lec-json", str(lec_fail), "--publish", token="t")
            self.assertEqual((rc2, metrics2["status"], pub2), (3, "fail", []))

            lec_mut = pathlib.Path(tmp) / "lec_mut.json"
            lec_mut.write_text(json.dumps({"status": "proved_equiv", "mutant_control": "failed"}), encoding="utf-8")
            rc3, metrics3, _, pub3 = self.extract(CLEAN, "--lec-json", str(lec_mut), "--publish", token="t")
            self.assertEqual((rc3, metrics3["status"], pub3), (3, "fail", []))

            lec_base_fail = pathlib.Path(tmp) / "lec_base_fail.json"
            lec_base_fail.write_text(
                json.dumps({"status": "proved_equiv", "mutant_control": "killed", "base_case_status": "fail"}),
                encoding="utf-8",
            )
            rc4a, metrics4a, _, pub4a = self.extract(CLEAN, "--lec-json", str(lec_base_fail), "--publish", token="t")
            self.assertEqual((rc4a, metrics4a["status"], pub4a), (3, "fail", []))

            lec_bmc_fail = pathlib.Path(tmp) / "lec_bmc_fail.json"
            lec_bmc_fail.write_text(
                json.dumps({"status": "proved_equiv", "mutant_control": "killed", "bmc_status": "fail"}),
                encoding="utf-8",
            )
            rc4, metrics4, _, pub4 = self.extract(CLEAN, "--lec-json", str(lec_bmc_fail), "--publish", token="t")
            self.assertEqual((rc4, metrics4["status"], pub4), (3, "fail", []))


if __name__ == "__main__":
    unittest.main()
