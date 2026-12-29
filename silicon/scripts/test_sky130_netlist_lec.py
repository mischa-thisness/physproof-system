#!/usr/bin/env python3
"""Unit tests for SKY130A post-PnR gate-level netlist LEC (`silicon/scripts/sky130_netlist_lec.py`)."""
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

import sky130_netlist_lec as lec  # noqa: E402

SAMPLE_LIB = """
library (sky130_fd_sc_hd__tt_025C_1v80) {
  cell ("sky130_fd_sc_hd__and2_2") { area : 5.0; }
  cell ("sky130_fd_sc_hd__or2_2") { area : 5.0; }
  cell ("sky130_fd_sc_hd__dfrtp_2") { area : 20.0; }
  cell ("sky130_fd_sc_hd__dfstp_2") { area : 20.0; }
  cell ("sky130_fd_sc_hd__decap_3") { area : 3.0; }
}
"""

SAMPLE_NL = """
module tt_um_physproof_guard (clk, rst_n, ui_in, uo_out);
  input clk, rst_n;
  input [7:0] ui_in;
  output [7:0] uo_out;
  wire n1;
  sky130_fd_sc_hd__tapvpwrvgnd_1 TAP_0 ();
  sky130_fd_sc_hd__fill_1 FILL_0 ();
  sky130_fd_sc_hd__decap_3 DECAP_0 ();
  sky130_fd_sc_hd__diode_2 DIODE_0 (.DIODE(n1));
  sky130_fd_sc_hd__and2_2 mac_tag_and0 (.A(ui_in[0]), .B(ui_in[1]), .X(n1));
  sky130_fd_sc_hd__dfrtp_2 mac_tag_ff0 (.CLK(clk), .D(n1), .RESET_B(rst_n), .Q(uo_out[0]));
endmodule
"""

PASS_OUT = """
21. Executing EQUIV_STATUS pass.
Found 147 $equiv cells in equiv:
  Of those cells 147 are proven and 0 are unproven.
  Equivalence successfully proven!
"""

MUTANT_FAIL_OUT = """
21. Executing EQUIV_STATUS pass.
Found 147 $equiv cells in equiv:
  Of those cells 145 are proven and 2 are unproven.
ERROR: Found 2 unproven $equiv cells in 'equiv_status -assert'.
"""


class Sky130NetlistLecTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = pathlib.Path(tmp.name)
        self.rtl = self.tmp / "rtl.v"
        self.rtl.write_text("module tt_um_physproof_guard; endmodule\n", encoding="utf-8")
        self.nl = self.tmp / "tt_um_physproof_guard.nl.v"
        self.nl.write_text(SAMPLE_NL, encoding="utf-8")
        self.lib = self.tmp / "sky130_fd_sc_hd__tt_025C_1v80.lib"
        self.lib.write_text(SAMPLE_LIB, encoding="utf-8")
        self.fake_yosys = self.tmp / "yosys"
        self.fake_yosys.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        self.out_json = self.tmp / "lec.json"

    def test_physical_stubs_accept_physical_only_and_reject_unknown_logic_cell(self) -> None:
        lib_cells = lec.parse_liberty_cell_names(self.lib)
        total, ports_by_type = lec.inspect_netlist_cells(SAMPLE_NL)
        self.assertEqual(total, 6)
        stubs, phys = lec.build_physical_stubs(ports_by_type, lib_cells)
        self.assertEqual(
            phys,
            [
                "sky130_fd_sc_hd__decap_3",
                "sky130_fd_sc_hd__diode_2",
                "sky130_fd_sc_hd__fill_1",
                "sky130_fd_sc_hd__tapvpwrvgnd_1",
            ],
        )
        # decap_3 is already in Liberty -> must not be duplicated in stubs
        self.assertNotIn("decap_3", stubs)
        self.assertIn("module sky130_fd_sc_hd__tapvpwrvgnd_1 (); endmodule", stubs)
        self.assertIn("module sky130_fd_sc_hd__fill_1 (); endmodule", stubs)
        self.assertIn("module sky130_fd_sc_hd__diode_2 (input DIODE); endmodule", stubs)

        # Unknown logic cell must fail closed
        bad_ports = {**ports_by_type, "sky130_fd_sc_hd__mystery_gate_1": {"A", "X"}}
        with self.assertRaises(RuntimeError):
            lec.build_physical_stubs(bad_ports, lib_cells)

        # Physical cell with unexpected output port must fail closed
        bad_phys = {**ports_by_type, "sky130_fd_sc_hd__fill_1": {"X"}}
        with self.assertRaises(RuntimeError):
            lec.build_physical_stubs(bad_phys, lib_cells)

    def test_generate_negative_control_mutants_produces_comb_and_ff_mutants(self) -> None:
        muts = lec.generate_negative_control_mutants(SAMPLE_NL)
        ids = [m[0] for m in muts]
        self.assertEqual(ids, ["comb_gate_swap", "ff_reset_to_set"])
        self.assertIn("sky130_fd_sc_hd__or2_2 mac_tag_and0", muts[0][2])
        self.assertIn("sky130_fd_sc_hd__dfstp_2 mac_tag_ff0", muts[1][2])
        self.assertIn(".SET_B(rst_n)", muts[1][2])

    def test_parse_yosys_equiv_output_fail_closed(self) -> None:
        p = lec.parse_yosys_equiv_output(0, PASS_OUT)
        self.assertTrue(p["proved"])
        self.assertEqual((p["equiv_cells_total"], p["equiv_cells_proven"], p["equiv_cells_unproven"]), (147, 147, 0))

        # rc=0 without proven cells must NOT pass
        self.assertFalse(lec.parse_yosys_equiv_output(0, "Equivalence successfully proven!")["proved"])
        # rc=1 with unproven cells must fail and report unproven count
        f = lec.parse_yosys_equiv_output(1, MUTANT_FAIL_OUT)
        self.assertFalse(f["proved"])
        self.assertEqual(f["equiv_cells_unproven"], 2)

    def test_cli_fail_closed_on_missing_inputs(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stderr(out):
            rc1 = lec.main(["--rtl", str(self.tmp / "missing.v"), "--netlist", str(self.nl), "--liberty", str(self.lib), "--yosys", str(self.fake_yosys)])
            rc2 = lec.main(["--rtl", str(self.rtl), "--netlist", str(self.tmp / "missing.nl.v"), "--liberty", str(self.lib), "--yosys", str(self.fake_yosys)])
            rc3 = lec.main(["--rtl", str(self.rtl), "--netlist", str(self.nl), "--liberty", str(self.tmp / "missing.lib"), "--yosys", str(self.fake_yosys)])
            with mock.patch.dict(os.environ, {"PDK_ROOT": "", "HOME": str(self.tmp)}):
                rc4 = lec.main(["--rtl", str(self.rtl), "--netlist", str(self.nl), "--run-dir", str(self.tmp), "--yosys", str(self.fake_yosys)])
        self.assertEqual((rc1, rc2, rc3, rc4), (2, 2, 2, 2))

    def test_cli_pass_with_mutants_killed(self) -> None:
        calls = iter(
            [
                (0, PASS_OUT, 1.2),
                (1, MUTANT_FAIL_OUT, 0.9),
                (1, MUTANT_FAIL_OUT, 0.8),
            ]
        )
        out = io.StringIO()
        with (
            mock.patch.object(lec, "run_yosys", side_effect=lambda *a, **k: next(calls)),
            mock.patch.object(lec, "get_yosys_version", return_value="Yosys 0.52"),
            contextlib.redirect_stdout(out),
        ):
            rc = lec.main(
                [
                    "--rtl", str(self.rtl),
                    "--netlist", str(self.nl),
                    "--liberty", str(self.lib),
                    "--yosys", str(self.fake_yosys),
                    "--out", str(self.out_json),
                    "--mutant-test",
                ]
            )
        self.assertEqual(rc, 0)
        doc = json.loads(self.out_json.read_text(encoding="utf-8"))
        self.assertEqual(doc["status"], "proved_equiv")
        self.assertEqual(doc["mutant_control"], "killed")
        self.assertEqual(doc["equiv_cells_proven"], 147)
        self.assertEqual(len(doc["mutants"]), 2)
        self.assertTrue(all(m["killed"] for m in doc["mutants"]))

    def test_cli_fails_if_mutant_survives(self) -> None:
        calls = iter(
            [
                (0, PASS_OUT, 1.2),
                (0, PASS_OUT, 0.9),  # Mutant 1 survived -> must FAIL!
                (1, MUTANT_FAIL_OUT, 0.8),
            ]
        )
        out = io.StringIO()
        with (
            mock.patch.object(lec, "run_yosys", side_effect=lambda *a, **k: next(calls)),
            mock.patch.object(lec, "get_yosys_version", return_value="Yosys 0.52"),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(out),
        ):
            rc = lec.main(
                [
                    "--rtl", str(self.rtl),
                    "--netlist", str(self.nl),
                    "--liberty", str(self.lib),
                    "--yosys", str(self.fake_yosys),
                    "--out", str(self.out_json),
                    "--mutant-test",
                ]
            )
        self.assertEqual(rc, 1)
        doc = json.loads(self.out_json.read_text(encoding="utf-8"))
        self.assertEqual(doc["mutant_control"], "failed")
        self.assertFalse(doc["mutants"][0]["killed"])


if __name__ == "__main__":
    unittest.main()
