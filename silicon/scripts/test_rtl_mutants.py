#!/usr/bin/env python3
"""Unit tests for the stdlib Verilog-2005 single-mutation sweeper (`silicon/scripts/rtl_mutants.py`)."""
from __future__ import annotations

import pathlib
import sys
import unittest

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import rtl_mutants as rm  # noqa: E402

SAMPLE_RTL = """// Comment with == and + should be ignored
module sample_mod (
    input  wire [7:0] a,
    input  wire [7:0] b,
    input  wire       sel,
    input  wire       clk,
    input  wire       rst,
    output wire [7:0] y
);
    reg [7:0] r;
    wire [15:0] ext = {8'd0, a};
    wire [7:0] sum = (a + b);
    assign y = (sel ? (a & 8'hF0) : (b >> 2));
    always @(posedge clk or posedge rst) begin
        if (rst) begin
            r <= 8'h00;
        end else begin
            r <= sum;
        end
    end
endmodule
"""


class RtlMutantsGeneratorTests(unittest.TestCase):
    def test_generates_expected_mutation_kinds_and_skips_headers(self) -> None:
        mutants = rm.generate_mutants(SAMPLE_RTL)
        kinds = {m.kind for m in mutants}
        self.assertIn("arith_add_sub", kinds)
        self.assertIn("bit_and_or", kinds)
        self.assertIn("bit_and_xor", kinds)
        self.assertIn("shift_dir", kinds)
        self.assertIn("shift_amt_dec", kinds)
        self.assertIn("shift_amt_inc", kinds)
        self.assertIn("mux_swap", kinds)
        self.assertIn("const_flip_lsb", kinds)
        self.assertIn("const_flip_msb", kinds)
        # Nonblocking `r <= 8'h00;` must NOT be treated as relational `<=`!
        self.assertNotIn("rel_le_lt", kinds)
        self.assertNotIn("rel_le_ge", kinds)
        # Comment line 1 and port declarations must never be mutated
        self.assertTrue(all(m.line >= 11 for m in mutants))
        # Zero-extension pad `{8'd0, a}` must NOT be mutated
        self.assertFalse(any("8'd0" in m.description for m in mutants))

    def test_apply_mutant_modifies_only_target_line(self) -> None:
        lines = SAMPLE_RTL.splitlines()
        mutants = rm.generate_mutants(SAMPLE_RTL)
        self.assertGreater(len(mutants), 0)
        for m in mutants:
            mutated = rm.apply_mutant(lines, m).splitlines()
            self.assertEqual(len(mutated), len(lines))
            diffs = [i + 1 for i, (a, b) in enumerate(zip(lines, mutated)) if a != b]
            self.assertEqual(diffs, [m.line])

    def test_module_filter(self) -> None:
        two_mods = SAMPLE_RTL + "\nmodule other (input wire a, output wire y);\n    assign y = (~a);\nendmodule\n"
        only_other = rm.generate_mutants(two_mods, modules_filter={"other"})
        self.assertTrue(only_other)
        self.assertEqual({m.module for m in only_other}, {"other"})
        self.assertIn("bit_not_drop", {m.kind for m in only_other})

    def test_real_rtl_generates_mutants_across_all_modules(self) -> None:
        rtl_text = rm.DEFAULT_RTL.read_text(encoding="utf-8")
        mutants = rm.generate_mutants(rtl_text)
        mods = {m.module for m in mutants}
        self.assertGreater(len(mutants), 200)
        for expected in (
            "pp_vault_gate",
            "pp_pmp_lock_byte",
            "pp_mac61_unit",
            "pp_custom0_dec",
            "pp_ct_mul_ctrl",
            "pp_q411_mac_ctrl",
            "pp_q411_mul16",
            "pp_popcount8",
            "pp_landauer_counter",
            "pp_pmp_entry",
            "pp_pmp_firewall",
            "pp_pmp_firewall8",
            "tt_um_physproof_guard",
        ):
            self.assertIn(expected, mods)


if __name__ == "__main__":
    unittest.main()
