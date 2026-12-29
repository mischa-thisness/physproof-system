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
  cell ("sky130_fd_sc_hd__nand2_2") { area : 5.0; }
  cell ("sky130_fd_sc_hd__nor2_2") { area : 5.0; }
  cell ("sky130_fd_sc_hd__and4_2") { area : 7.0; }
  cell ("sky130_fd_sc_hd__or4_2") { area : 7.0; }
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
  wire n1, n2, n3, n4, n5, n6;
  sky130_fd_sc_hd__tapvpwrvgnd_1 TAP_0 ();
  sky130_fd_sc_hd__fill_1 FILL_0 ();
  sky130_fd_sc_hd__decap_3 DECAP_0 ();
  sky130_fd_sc_hd__diode_2 DIODE_0 (.DIODE(n1));
  sky130_fd_sc_hd__nor2_2 \\mac_tag[0]_comb (.A(ui_in[0]), .B(ui_in[1]), .Y(n1));
  sky130_fd_sc_hd__and2_2 \\mac_tag[15]_comb (.A(ui_in[2]), .B(ui_in[3]), .X(n2));
  sky130_fd_sc_hd__dfrtp_2 \\mac_tag[0]_ff (.CLK(clk), .D(n1), .RESET_B(rst_n), .Q(uo_out[0]));
  sky130_fd_sc_hd__nand2_2 \\msg_reg[4]_comb (.A(ui_in[4]), .B(ui_in[5]), .Y(n3));
  sky130_fd_sc_hd__dfrtp_2 \\msg_reg[10]_ff (.CLK(clk), .D(n3), .RESET_B(rst_n), .Q(uo_out[1]));
  sky130_fd_sc_hd__or4_2 mac_ok_tree0 (.A(n1), .B(n2), .C(n3), .D(ui_in[6]), .X(n4));
  sky130_fd_sc_hd__and2_2 \\u_vgate.vault_we_and (.A(ui_in[0]), .B(ui_in[1]), .X(n5));
  sky130_fd_sc_hd__and4_2 in_vault_and4 (.A(ui_in[0]), .B(ui_in[1]), .C(ui_in[2]), .D(ui_in[3]), .X(n6));
  sky130_fd_sc_hd__dfrtp_2 pmp_locked_ff (.CLK(clk), .D(n5), .RESET_B(rst_n), .Q(uo_out[3]));
  sky130_fd_sc_hd__dfrtp_2 mac_done_ff (.CLK(clk), .D(n4), .RESET_B(rst_n), .Q(uo_out[2]));
endmodule
"""

PASS_OUT = """
20. Executing EQUIV_STATUS pass.
Found 147 $equiv cells in equiv:
  Of those cells 13 are proven and 134 are unproven.
22. Executing EQUIV_STATUS pass.
Found 147 $equiv cells in equiv:
  Of those cells 147 are proven and 0 are unproven.
  Equivalence successfully proven!
"""

BASE_CASE_PASS_OUT = """
      146   $assert
Solving problem with 661545 variables and 1764305 clauses..
SAT proof finished - no model found: SUCCESS!
"""

BASE_CASE_PASS_OUT_LEGACY_STAT = """
     $assert                       146
SAT proof finished - no model found: SUCCESS!
"""

BASE_CASE_FAIL_OUT = """
      146   $assert
SAT proof finished - model found: FAIL!
ERROR: Called with -verify and proof did fail!
"""

BMC_PASS_OUT = """
Solving problem with 589707 variables and 1575016 clauses..
SAT proof finished - no model found: SUCCESS!
"""

BMC_FAIL_OUT = """
SAT proof finished - model found: FAIL!
ERROR: Called with -verify and proof did fail!
"""

MUTANT_FAIL_OUT = """
20. Executing EQUIV_STATUS pass.
Found 147 $equiv cells in equiv:
  Of those cells 12 are proven and 135 are unproven.
22. Executing EQUIV_STATUS pass.
Found 147 $equiv cells in equiv:
  Of those cells 146 are proven and 1 are unproven.
ERROR: Found 1 unproven $equiv cells in 'equiv_status -assert'.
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
        self.assertEqual(total, 14)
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
        self.assertNotIn("decap_3", stubs)
        self.assertIn("module sky130_fd_sc_hd__tapvpwrvgnd_1 (); endmodule", stubs)
        self.assertIn("module sky130_fd_sc_hd__fill_1 (); endmodule", stubs)
        self.assertIn("module sky130_fd_sc_hd__diode_2 (input DIODE); endmodule", stubs)

        bad_ports = {**ports_by_type, "sky130_fd_sc_hd__mystery_gate_1": {"A", "X"}}
        with self.assertRaises(RuntimeError):
            lec.build_physical_stubs(bad_ports, lib_cells)

        bad_phys = {**ports_by_type, "sky130_fd_sc_hd__fill_1": {"X"}}
        with self.assertRaises(RuntimeError):
            lec.build_physical_stubs(bad_phys, lib_cells)

    def test_generate_negative_control_mutants_spans_datapath_security_and_control(self) -> None:
        muts = lec.generate_negative_control_mutants(SAMPLE_NL)
        self.assertEqual(len(muts), 10)
        buckets = {m["bucket"] for m in muts}
        self.assertEqual(buckets, {"pp_mac61_seq_datapath", "pp_vault_gate", "pp_pmp_lock_byte", "control"})
        ids = [m["id"] for m in muts]
        self.assertIn("dp_mac_tag_low_comb", ids)
        self.assertIn("dp_mac_tag_high_comb", ids)
        self.assertIn("dp_mac_tag0_reset_flip", ids)
        self.assertIn("dp_msg_reg_comb", ids)
        self.assertIn("dp_msg_reg10_reset_flip", ids)
        self.assertIn("dp_mac_ok_comparator", ids)
        self.assertIn("sec_vault_gate_we", ids)
        self.assertIn("sec_vault_gate_decode", ids)
        self.assertIn("sec_pmp_lock_reset_flip", ids)
        self.assertIn("ctrl_mac_done_reset_flip", ids)
        bmc_targets = [m["id"] for m in muts if m["bmc_target"]]
        self.assertEqual(
            bmc_targets,
            ["dp_mac_tag0_reset_flip", "dp_msg_reg10_reset_flip", "sec_pmp_lock_reset_flip"],
        )

    def test_parse_yosys_equiv_and_bmc_outputs_fail_closed(self) -> None:
        p = lec.parse_yosys_equiv_output(0, PASS_OUT)
        self.assertTrue(p["proved"])
        self.assertEqual(
            (p["equiv_cells_total"], p["equiv_cells_proven"], p["equiv_cells_unproven"]),
            (147, 147, 0),
        )
        self.assertEqual((p["equiv_simple_proven"], p["equiv_induct_additional"]), (13, 134))

        self.assertFalse(lec.parse_yosys_equiv_output(0, "Equivalence successfully proven!")["proved"])
        f = lec.parse_yosys_equiv_output(1, MUTANT_FAIL_OUT)
        self.assertFalse(f["proved"])
        self.assertEqual(f["equiv_cells_unproven"], 1)

        bc = lec.parse_yosys_base_case_output(0, BASE_CASE_PASS_OUT)
        self.assertTrue(bc["proved"])
        self.assertEqual(bc["assert_cells"], 146)
        bc_old = lec.parse_yosys_base_case_output(0, BASE_CASE_PASS_OUT_LEGACY_STAT)
        self.assertTrue(bc_old["proved"])
        self.assertEqual(bc_old["assert_cells"], 146)
        self.assertFalse(lec.parse_yosys_base_case_output(0, BMC_PASS_OUT)["proved"])  # 0 $assert -> fail-closed
        bcf = lec.parse_yosys_base_case_output(1, BASE_CASE_FAIL_OUT)
        self.assertFalse(bcf["proved"])
        self.assertTrue(bcf["counterexample_found"])

        self.assertTrue(lec.parse_yosys_bmc_output(0, BMC_PASS_OUT)["proved"])
        self.assertFalse(lec.parse_yosys_bmc_output(0, "")["proved"])
        bmf = lec.parse_yosys_bmc_output(1, BMC_FAIL_OUT)
        self.assertFalse(bmf["proved"])
        self.assertTrue(bmf["counterexample_found"])

    def test_cli_fail_closed_on_missing_inputs(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stderr(out):
            rc1 = lec.main(["--rtl", str(self.tmp / "missing.v"), "--netlist", str(self.nl), "--liberty", str(self.lib), "--yosys", str(self.fake_yosys)])
            rc2 = lec.main(["--rtl", str(self.rtl), "--netlist", str(self.tmp / "missing.nl.v"), "--liberty", str(self.lib), "--yosys", str(self.fake_yosys)])
            rc3 = lec.main(["--rtl", str(self.rtl), "--netlist", str(self.nl), "--liberty", str(self.tmp / "missing.lib"), "--yosys", str(self.fake_yosys)])
            with mock.patch.dict(os.environ, {"PDK_ROOT": "", "HOME": str(self.tmp)}):
                rc4 = lec.main(["--rtl", str(self.rtl), "--netlist", str(self.nl), "--run-dir", str(self.tmp), "--yosys", str(self.fake_yosys)])
        self.assertEqual((rc1, rc2, rc3, rc4), (2, 2, 2, 2))

    def test_cli_pass_with_base_case_bmc_and_all_mutants_killed(self) -> None:
        # 1 clean LEC + 1 clean base-case + 1 clean BMC + 10 mutant LECs + 3 base-case + 3 BMC mutants = 19 calls
        def fake_yosys(_bin: str, script: str, _timeout: int) -> tuple[int, str, float]:
            is_base = "equiv_miter -assert -undef" in script
            is_bmc = "miter -equiv" in script
            is_mut = "mutant_" in script
            if is_base:
                return (1, BASE_CASE_FAIL_OUT, 0.3) if is_mut else (0, BASE_CASE_PASS_OUT, 0.4)
            if is_bmc:
                return (1, BMC_FAIL_OUT, 0.4) if is_mut else (0, BMC_PASS_OUT, 0.5)
            return (1, MUTANT_FAIL_OUT, 0.9) if is_mut else (0, PASS_OUT, 1.2)

        out = io.StringIO()
        with (
            mock.patch.object(lec, "run_yosys", side_effect=fake_yosys),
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
        self.assertEqual(doc["base_case_status"], "proved")
        self.assertEqual(doc["base_case_cycles"], 6)
        self.assertEqual(doc["base_case_assert_cells"], 146)
        self.assertEqual(doc["base_case_mutant_control"], "killed")
        self.assertEqual(doc["bmc_status"], "proved")
        self.assertEqual(doc["bmc_reset_cycles"], 10)
        self.assertEqual(doc["bmc_mutant_control"], "killed")
        self.assertEqual(doc["mutant_control"], "killed")
        self.assertEqual((doc["equiv_simple_proven"], doc["equiv_induct_additional"]), (13, 134))
        self.assertEqual((doc["mutants_killed"], doc["mutants_total"]), (10, 10))
        self.assertEqual(len(doc["base_case_mutants"]), 3)
        self.assertTrue(all(m["killed"] for m in doc["base_case_mutants"]))
        self.assertEqual(len(doc["bmc_mutants"]), 3)
        self.assertTrue(all(m["killed"] for m in doc["bmc_mutants"]))

    def test_cli_fails_if_base_case_bmc_or_mutant_fails(self) -> None:
        def fake_yosys_base_fail(_bin: str, script: str, _timeout: int) -> tuple[int, str, float]:
            if "equiv_miter -assert -undef" in script:
                return (1, BASE_CASE_FAIL_OUT, 0.3)
            if "miter -equiv" in script:
                return (0, BMC_PASS_OUT, 0.4)
            return (0, PASS_OUT, 1.2)

        out = io.StringIO()
        with (
            mock.patch.object(lec, "run_yosys", side_effect=fake_yosys_base_fail),
            mock.patch.object(lec, "get_yosys_version", return_value="Yosys 0.52"),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(out),
        ):
            rc0 = lec.main(
                [
                    "--rtl", str(self.rtl),
                    "--netlist", str(self.nl),
                    "--liberty", str(self.lib),
                    "--yosys", str(self.fake_yosys),
                    "--out", str(self.out_json),
                    "--mutant-test",
                ]
            )
        self.assertEqual(rc0, 1)
        doc0 = json.loads(self.out_json.read_text(encoding="utf-8"))
        self.assertEqual((doc0["status"], doc0["base_case_status"]), ("fail", "fail"))

        def fake_yosys_bmc_fail(_bin: str, script: str, _timeout: int) -> tuple[int, str, float]:
            if "equiv_miter -assert -undef" in script:
                return (0, BASE_CASE_PASS_OUT, 0.3)
            if "miter -equiv" in script:
                return (1, BMC_FAIL_OUT, 0.4)
            return (0, PASS_OUT, 1.2)

        with (
            mock.patch.object(lec, "run_yosys", side_effect=fake_yosys_bmc_fail),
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
        self.assertEqual((doc["status"], doc["bmc_status"]), ("fail", "fail"))

        # Now clean passes, but base-case mutant survives -> must fail!
        def fake_yosys_base_mut_survive(_bin: str, script: str, _timeout: int) -> tuple[int, str, float]:
            is_base = "equiv_miter -assert -undef" in script
            is_bmc = "miter -equiv" in script
            is_mut = "mutant_" in script
            if is_base:
                return (0, BASE_CASE_PASS_OUT, 0.3)
            if is_bmc:
                return (1, BMC_FAIL_OUT, 0.4) if is_mut else (0, BMC_PASS_OUT, 0.4)
            return (1, MUTANT_FAIL_OUT, 0.8) if is_mut else (0, PASS_OUT, 1.0)

        with (
            mock.patch.object(lec, "run_yosys", side_effect=fake_yosys_base_mut_survive),
            mock.patch.object(lec, "get_yosys_version", return_value="Yosys 0.52"),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(out),
        ):
            rc2 = lec.main(
                [
                    "--rtl", str(self.rtl),
                    "--netlist", str(self.nl),
                    "--liberty", str(self.lib),
                    "--yosys", str(self.fake_yosys),
                    "--out", str(self.out_json),
                    "--mutant-test",
                ]
            )
        self.assertEqual(rc2, 1)
        doc2 = json.loads(self.out_json.read_text(encoding="utf-8"))
        self.assertEqual(
            (doc2["mutant_control"], doc2["base_case_mutant_control"], doc2["bmc_mutant_control"]),
            ("killed", "failed", "killed"),
        )

        # And rejecting --base-cycles <= --seq (gap in induction base) -> exit 2
        with contextlib.redirect_stderr(out):
            rc3 = lec.main(
                [
                    "--rtl", str(self.rtl),
                    "--netlist", str(self.nl),
                    "--liberty", str(self.lib),
                    "--yosys", str(self.fake_yosys),
                    "--seq", "4",
                    "--base-cycles", "4",
                ]
            )
        self.assertEqual(rc3, 2)


if __name__ == "__main__":
    unittest.main()
