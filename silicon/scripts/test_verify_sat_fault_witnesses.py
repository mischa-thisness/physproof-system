#!/usr/bin/env python3
"""Unit tests for `silicon/scripts/verify_sat_fault_witnesses.py`."""
from __future__ import annotations

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_sat_fault_witnesses as vsw  # noqa: E402


class TestVerifySatFaultWitnesses(unittest.TestCase):
    def test_all_four_sat_witnesses_distinguish_and_match_rtl_anchors(self) -> None:
        rtl_text = vsw.DEFAULT_RTL.read_text(encoding="utf-8")
        res = vsw.verify_reference_all(rtl_text)
        self.assertEqual(res["checked"], 4)
        self.assertTrue(res["all_distinguish"])
        ids = [row["mutant_id"] for row in res["witnesses"]]
        self.assertEqual(
            ids,
            [
                "ctmul_drop_op_valid",
                "c0_zeroize_drop_rs2_check",
                "mac61_ge_p61_disabled",
                "pmpe_tor_disabled",
            ],
        )

    def test_mac61_witness_is_exact_nonzero_multiple_of_p61(self) -> None:
        spec = next(w for w in vsw.SAT_FAULT_WITNESSES if w.mutant_id == "mac61_ge_p61_disabled")
        k1 = spec.inputs["k1"] & vsw.P61
        k2 = spec.inputs["k2"] & vsw.P61
        msg = spec.inputs["msg"] & vsw.P61
        self.assertGreater(k1, 0)
        self.assertGreater(msg, 0)
        total = k1 * msg + k2
        self.assertGreater(total, 0)
        self.assertEqual(total % vsw.P61, 0)

    def test_missing_anchor_fails_closed(self) -> None:
        errs = vsw.check_anchors("module empty; endmodule\n")
        self.assertEqual(len(errs), 4)

    def test_rendered_testbenches_contain_module_and_markers(self) -> None:
        for spec in vsw.SAT_FAULT_WITNESSES:
            tb_gold = vsw.render_witness_tb_v(spec, expect_faulted=False)
            tb_fault = vsw.render_witness_tb_v(spec, expect_faulted=True)
            self.assertIn(spec.module_name, tb_gold)
            self.assertIn(f"WITNESS_GOLD_OK: {spec.mutant_id}", tb_gold)
            self.assertIn(f"WITNESS_FAULT_DIFF_OK: {spec.mutant_id}", tb_fault)
            self.assertIn("$fatal;", tb_gold)
            self.assertIn("$fatal;", tb_fault)


if __name__ == "__main__":
    unittest.main()
