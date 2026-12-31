#!/usr/bin/env python3
"""Verify the four `metal-smt` SAT distinguishing witnesses against `silicon/rtl/physproof_soc.v`.

Pure Python >= 3.10 standard library (zero third-party dependencies).

Each of the four planted hardware faults that the pre-1,601 simulation testbench missed
(`ctmul_drop_op_valid`, `c0_zeroize_drop_rs2_check`, `mac61_ge_p61_disabled`,
`pmpe_tor_disabled`) was solved as an unconstrained full-width bitvector miter in
`metal/synth/metal-smt/tests/rtl_fault_miters.rs` (`4/4 SAT`).

This script provides:
  1. Pure-Python bit-exact reference verification of all 4 SAT witnesses (`gold != fault`)
     and single-module anchor isolation checks against `silicon/rtl/physproof_soc.v`.
  2. Executable Verilog-2005 testbench rendering + live `iverilog -g2005`/`vvp` simulation
     (`--simulate`) checking that EACH SAT witness passes on unmodified golden RTL and
     diverges with the exact predicted faulted output on the mutated RTL.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_RTL = ROOT / "rtl" / "physproof_soc.v"
P61 = (1 << 61) - 1


@dataclass(frozen=True)
class SatFaultWitness:
    mutant_id: str
    module_name: str
    anchor: str
    replacement: str
    inputs: dict[str, int]
    expected_gold: dict[str, int]
    expected_fault: dict[str, int]
    description: str


SAT_FAULT_WITNESSES: tuple[SatFaultWitness, ...] = (
    SatFaultWitness(
        mutant_id="ctmul_drop_op_valid",
        module_name="pp_ct_mul_ctrl",
        anchor="    assign mul_busy = ((rst_n & op_valid) & op_ct_mul);",
        replacement="    assign mul_busy = (rst_n & op_ct_mul);",
        inputs={
            "rst_n": 1,
            "op_valid": 0,
            "op_is_mul": 0,
            "op_is_mac61": 1,
            "cycle_cnt": 0,
            "rs1_val": 0,
            "rs2_val": 0,
        },
        expected_gold={
            "mul_busy": 0,
            "mul_stall": 0,
            "mul_done": 0,
            "early_exit_en": 0,
            "next_cycle_cnt": 0,
        },
        expected_fault={
            "mul_busy": 1,
            "mul_stall": 1,
            "mul_done": 0,
            "early_exit_en": 0,
            "next_cycle_cnt": 1,
        },
        description="metal-smt SAT witness: op_valid=0 bubble with rst_n=1, op_is_mac61=1",
    ),
    SatFaultWitness(
        mutant_id="c0_zeroize_drop_rs2_check",
        module_name="pp_custom0_dec",
        anchor="    assign is_pp_zeroize = (((is_custom0 & (funct3 == 3'h1)) & (funct7 == 7'h0)) & (rs2 == 5'h0));",
        replacement="    assign is_pp_zeroize = ((is_custom0 & (funct3 == 3'h1)) & (funct7 == 7'h0));",
        inputs={
            "insn": 0x0050100B,
            "priv_mode": 3,
        },
        expected_gold={
            "is_custom0": 1,
            "is_pp_mac61": 0,
            "is_pp_zeroize": 0,
            "mac61_en": 0,
            "zeroize_en": 0,
            "illegal_custom0": 1,
        },
        expected_fault={
            "is_custom0": 1,
            "is_pp_mac61": 0,
            "is_pp_zeroize": 1,
            "mac61_en": 0,
            "zeroize_en": 1,
            "illegal_custom0": 0,
        },
        description="metal-smt SAT witness: custom-0 funct3=1 funct7=0 with reserved rs2=5 in M-mode",
    ),
    SatFaultWitness(
        mutant_id="mac61_ge_p61_disabled",
        module_name="pp_mac61_unit",
        anchor="    assign ge_p61 = (s2 >= 64'h1FFFFFFFFFFFFFFF);",
        replacement="    assign ge_p61 = 1'b0;",
        inputs={
            "k1": 0x1B4E73EB3CF3FBE8,
            "k2": 0x021451E462876AF7,
            "msg": 0x1EBAAF12A923F9ED,
            "expected_tag": 0x0000000000000000,
        },
        expected_gold={
            "tag_out": 0x0000000000000000,
            "verify_ok": 1,
        },
        expected_fault={
            "tag_out": 0x1FFFFFFFFFFFFFFF,
            "verify_ok": 0,
        },
        description="metal-smt SAT witness: full 61x61->128-bit product+k2 == 0 mod P61 requiring canonical fold to 0",
    ),
    SatFaultWitness(
        mutant_id="pmpe_tor_disabled",
        module_name="pp_pmp_entry",
        anchor="        (amode == 2'd1) ? tor_hit :",
        replacement="        (amode == 2'd1) ? 1'b0 :",
        inputs={
            "cfg": 0x08,
            "prev_addr": 0x0C65A646CB7BC94F,
            "cur_addr": 0x36ADEF4FFDDD77E6,
            "pa": 0x714D57953DDF6534,
        },
        expected_gold={
            "matched": 1,
        },
        expected_fault={
            "matched": 0,
        },
        description="metal-smt SAT witness: TOR mode (amode=2'b01) with prev<<2 <= pa < cur<<2",
    ),
)


def eval_witness_reference(spec: SatFaultWitness, *, faulted: bool) -> dict[str, int]:
    """Bit-exact Python reference matching `silicon/rtl/physproof_soc.v`."""
    inp = spec.inputs
    if spec.mutant_id == "ctmul_drop_op_valid":
        op_ct_mul = inp["op_is_mul"] | inp["op_is_mac61"]
        mul_busy = (inp["rst_n"] & op_ct_mul) if faulted else (inp["rst_n"] & inp["op_valid"] & op_ct_mul)
        at_final = 1 if (inp["cycle_cnt"] & 3) == 3 else 0
        mul_done = mul_busy & at_final
        mul_stall = mul_busy & (1 - mul_done)
        next_cnt = ((inp["cycle_cnt"] + 1) & 3) if mul_stall else 0
        return {
            "mul_busy": mul_busy,
            "mul_stall": mul_stall,
            "mul_done": mul_done,
            "early_exit_en": 0,
            "next_cycle_cnt": next_cnt,
        }
    if spec.mutant_id == "c0_zeroize_drop_rs2_check":
        insn = inp["insn"]
        priv = inp["priv_mode"]
        opcode = insn & 0x7F
        funct3 = (insn >> 12) & 0x7
        rs2 = (insn >> 20) & 0x1F
        fmt = (insn >> 25) & 0x3
        funct7 = (insn >> 25) & 0x7F
        is_c0 = 1 if opcode == 0x0B else 0
        is_mac = 1 if (is_c0 and funct3 == 0 and fmt == 0) else 0
        if faulted:
            is_z = 1 if (is_c0 and funct3 == 1 and funct7 == 0) else 0
        else:
            is_z = 1 if (is_c0 and funct3 == 1 and funct7 == 0 and rs2 == 0) else 0
        is_m = 1 if (priv & 3) == 3 else 0
        mac_en = is_mac
        z_en = is_z & is_m
        ill = 1 if (is_c0 and not mac_en and not z_en) else 0
        return {
            "is_custom0": is_c0,
            "is_pp_mac61": is_mac,
            "is_pp_zeroize": is_z,
            "mac61_en": mac_en,
            "zeroize_en": z_en,
            "illegal_custom0": ill,
        }
    if spec.mutant_id == "mac61_ge_p61_disabled":
        k1_m = inp["k1"] & P61
        k2_m = inp["k2"] & P61
        msg_m = inp["msg"] & P61
        prod = k1_m * msg_m + k2_m
        lo1 = prod & P61
        hi1 = (prod >> 61) & ((1 << 64) - 1)
        s1 = (lo1 + hi1) & ((1 << 64) - 1)
        lo2 = s1 & P61
        hi2 = s1 >> 61
        s2 = (lo2 + hi2) & ((1 << 64) - 1)
        ge_p61 = 0 if faulted else (1 if s2 >= P61 else 0)
        tag = ((s2 - P61) & ((1 << 64) - 1)) if ge_p61 else s2
        verify_ok = 1 if tag == inp["expected_tag"] else 0
        return {"tag_out": tag, "verify_ok": verify_ok}
    if spec.mutant_id == "pmpe_tor_disabled":
        cfg = inp["cfg"]
        prev_addr = inp["prev_addr"]
        cur_addr = inp["cur_addr"]
        pa = inp["pa"]
        mask64 = (1 << 64) - 1
        amode = (cfg >> 3) & 3
        napot_all = (cur_addr & 0x001FFFFFFFFFFFFF) == 0x001FFFFFFFFFFFFF
        napot_mask = (((cur_addr ^ ((cur_addr + 1) & mask64)) << 2) & mask64) | 3
        cur_shl2 = (cur_addr << 2) & mask64
        prev_shl2 = (prev_addr << 2) & mask64
        napot_hit = 1 if napot_all else (1 if (((pa ^ cur_shl2) & (~napot_mask & mask64)) == 0) else 0)
        tor_hit = 1 if (prev_shl2 <= pa < cur_shl2) else 0
        na4_hit = 1 if (((pa ^ cur_shl2) & (~3 & mask64)) == 0) else 0
        if amode == 0:
            matched = 0
        elif amode == 1:
            matched = 0 if faulted else tor_hit
        elif amode == 2:
            matched = na4_hit
        else:
            matched = napot_hit
        return {"matched": matched}
    raise ValueError(f"Unknown witness mutant_id: {spec.mutant_id!r}")


def _extract_module_body(rtl_text: str, module_name: str) -> str:
    pat = re.compile(
        rf"^\s*module\s+{re.escape(module_name)}\b.*?^\s*endmodule\b",
        re.MULTILINE | re.DOTALL,
    )
    m = pat.search(rtl_text)
    if not m:
        raise ValueError(f"Module {module_name!r} not found in RTL")
    return m.group(0)


def check_anchors(rtl_text: str) -> list[str]:
    """Verify each of the 4 anchors matches once globally and once inside its own module."""
    errs: list[str] = []
    for spec in SAT_FAULT_WITNESSES:
        total = rtl_text.count(spec.anchor)
        if total != 1:
            errs.append(f"{spec.mutant_id}: expected 1 global anchor match, got {total}")
            continue
        mod_body = _extract_module_body(rtl_text, spec.module_name)
        in_mod = mod_body.count(spec.anchor)
        if in_mod != 1:
            errs.append(f"{spec.mutant_id}: anchor not inside module {spec.module_name}")
    return errs


def render_witness_tb_v(spec: SatFaultWitness, *, expect_faulted: bool) -> str:
    """Render a standalone Verilog-2005 testbench checking one SAT witness."""
    inp = spec.inputs
    exp = spec.expected_fault if expect_faulted else spec.expected_gold
    marker = "WITNESS_FAULT_DIFF_OK" if expect_faulted else "WITNESS_GOLD_OK"

    if spec.mutant_id == "ctmul_drop_op_valid":
        return (
            "`timescale 1ns/1ps\n"
            "module tb_sat_witness;\n"
            "    wire mul_busy, mul_stall, mul_done, early_exit_en;\n"
            "    wire [1:0] next_cycle_cnt;\n"
            "    pp_ct_mul_ctrl dut (\n"
            f"        .rst_n(1'b{inp['rst_n']}), .op_valid(1'b{inp['op_valid']}),\n"
            f"        .op_is_mul(1'b{inp['op_is_mul']}), .op_is_mac61(1'b{inp['op_is_mac61']}),\n"
            f"        .cycle_cnt(2'd{inp['cycle_cnt']}), .rs1_val(64'h{inp['rs1_val']:016X}), .rs2_val(64'h{inp['rs2_val']:016X}),\n"
            "        .mul_busy(mul_busy), .mul_stall(mul_stall), .mul_done(mul_done),\n"
            "        .early_exit_en(early_exit_en), .next_cycle_cnt(next_cycle_cnt)\n"
            "    );\n"
            "    initial begin\n"
            "        #1;\n"
            f"        if (mul_busy === 1'b{exp['mul_busy']} && mul_stall === 1'b{exp['mul_stall']} &&\n"
            f"            mul_done === 1'b{exp['mul_done']} && early_exit_en === 1'b{exp['early_exit_en']} &&\n"
            f"            next_cycle_cnt === 2'd{exp['next_cycle_cnt']}) begin\n"
            f"            $display(\"{marker}: {spec.mutant_id}\");\n"
            "        end else begin\n"
            f"            $display(\"WITNESS_MISMATCH: {spec.mutant_id} got=%b%b%b%b/%0d\", mul_busy, mul_stall, mul_done, early_exit_en, next_cycle_cnt);\n"
            "            $fatal;\n"
            "        end\n"
            "        $finish;\n"
            "    end\n"
            "endmodule\n"
        )
    if spec.mutant_id == "c0_zeroize_drop_rs2_check":
        return (
            "`timescale 1ns/1ps\n"
            "module tb_sat_witness;\n"
            "    wire is_custom0, is_pp_mac61, is_pp_zeroize, mac61_en, zeroize_en, illegal_custom0;\n"
            "    pp_custom0_dec dut (\n"
            f"        .insn(32'h{inp['insn']:08X}), .priv_mode(2'd{inp['priv_mode']}),\n"
            "        .is_custom0(is_custom0), .is_pp_mac61(is_pp_mac61), .is_pp_zeroize(is_pp_zeroize),\n"
            "        .mac61_en(mac61_en), .zeroize_en(zeroize_en), .illegal_custom0(illegal_custom0)\n"
            "    );\n"
            "    initial begin\n"
            "        #1;\n"
            f"        if (is_custom0 === 1'b{exp['is_custom0']} && is_pp_mac61 === 1'b{exp['is_pp_mac61']} &&\n"
            f"            is_pp_zeroize === 1'b{exp['is_pp_zeroize']} && mac61_en === 1'b{exp['mac61_en']} &&\n"
            f"            zeroize_en === 1'b{exp['zeroize_en']} && illegal_custom0 === 1'b{exp['illegal_custom0']}) begin\n"
            f"            $display(\"{marker}: {spec.mutant_id}\");\n"
            "        end else begin\n"
            f"            $display(\"WITNESS_MISMATCH: {spec.mutant_id} got=%b%b%b%b%b%b\", is_custom0, is_pp_mac61, is_pp_zeroize, mac61_en, zeroize_en, illegal_custom0);\n"
            "            $fatal;\n"
            "        end\n"
            "        $finish;\n"
            "    end\n"
            "endmodule\n"
        )
    if spec.mutant_id == "mac61_ge_p61_disabled":
        return (
            "`timescale 1ns/1ps\n"
            "module tb_sat_witness;\n"
            "    wire [63:0] tag_out;\n"
            "    wire verify_ok;\n"
            "    pp_mac61_unit dut (\n"
            f"        .k1(64'h{inp['k1']:016X}), .k2(64'h{inp['k2']:016X}),\n"
            f"        .msg(64'h{inp['msg']:016X}), .expected_tag(64'h{inp['expected_tag']:016X}),\n"
            "        .tag_out(tag_out), .verify_ok(verify_ok)\n"
            "    );\n"
            "    initial begin\n"
            "        #1;\n"
            f"        if (tag_out === 64'h{exp['tag_out']:016X} && verify_ok === 1'b{exp['verify_ok']}) begin\n"
            f"            $display(\"{marker}: {spec.mutant_id}\");\n"
            "        end else begin\n"
            f"            $display(\"WITNESS_MISMATCH: {spec.mutant_id} got tag=%h ok=%b\", tag_out, verify_ok);\n"
            "            $fatal;\n"
            "        end\n"
            "        $finish;\n"
            "    end\n"
            "endmodule\n"
        )
    if spec.mutant_id == "pmpe_tor_disabled":
        return (
            "`timescale 1ns/1ps\n"
            "module tb_sat_witness;\n"
            "    wire matched;\n"
            "    pp_pmp_entry dut (\n"
            f"        .cfg(8'h{inp['cfg']:02X}), .prev_addr(64'h{inp['prev_addr']:016X}),\n"
            f"        .cur_addr(64'h{inp['cur_addr']:016X}), .pa(64'h{inp['pa']:016X}),\n"
            "        .matched(matched)\n"
            "    );\n"
            "    initial begin\n"
            "        #1;\n"
            f"        if (matched === 1'b{exp['matched']}) begin\n"
            f"            $display(\"{marker}: {spec.mutant_id}\");\n"
            "        end else begin\n"
            f"            $display(\"WITNESS_MISMATCH: {spec.mutant_id} got matched=%b\", matched);\n"
            "            $fatal;\n"
            "        end\n"
            "        $finish;\n"
            "    end\n"
            "endmodule\n"
        )
    raise ValueError(f"Unknown witness mutant_id: {spec.mutant_id!r}")


def verify_reference_all(rtl_text: str) -> dict[str, Any]:
    """Run all offline reference & anchor checks."""
    anchor_errs = check_anchors(rtl_text)
    if anchor_errs:
        raise ValueError(f"Anchor verification failed: {anchor_errs}")
    rows: list[dict[str, Any]] = []
    for spec in SAT_FAULT_WITNESSES:
        gold = eval_witness_reference(spec, faulted=False)
        fault = eval_witness_reference(spec, faulted=True)
        if gold != spec.expected_gold:
            raise ValueError(f"{spec.mutant_id}: reference gold {gold} != expected {spec.expected_gold}")
        if fault != spec.expected_fault:
            raise ValueError(f"{spec.mutant_id}: reference fault {fault} != expected {spec.expected_fault}")
        if gold == fault:
            raise ValueError(f"{spec.mutant_id}: witness does not distinguish gold vs fault")
        # Ensure both golden and faulted Verilog TBs render cleanly
        tb_g = render_witness_tb_v(spec, expect_faulted=False)
        tb_f = render_witness_tb_v(spec, expect_faulted=True)
        if "WITNESS_GOLD_OK" not in tb_g or "WITNESS_FAULT_DIFF_OK" not in tb_f:
            raise ValueError(f"{spec.mutant_id}: rendered TB missing expected marker")
        rows.append(
            {
                "mutant_id": spec.mutant_id,
                "module_name": spec.module_name,
                "distinguishes": True,
                "gold_outputs": gold,
                "fault_outputs": fault,
            }
        )
    return {"checked": len(rows), "all_distinguish": True, "witnesses": rows}


def simulate_all(rtl_path: pathlib.Path) -> dict[str, Any]:
    """Compile & simulate all 4 SAT witnesses on both golden and faulted RTL via Icarus Verilog."""
    iverilog = shutil.which("iverilog")
    vvp = shutil.which("vvp")
    if not iverilog or not vvp:
        raise RuntimeError("iverilog and vvp must be in PATH for --simulate")

    rtl_text = rtl_path.read_text(encoding="utf-8")
    verify_reference_all(rtl_text)

    results: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="pp_sat_wit_") as td:
        td_p = pathlib.Path(td)
        for spec in SAT_FAULT_WITNESSES:
            mut_rtl = td_p / f"{spec.mutant_id}_mut.v"
            mut_rtl.write_text(rtl_text.replace(spec.anchor, spec.replacement, 1), encoding="utf-8")

            gold_tb = td_p / f"{spec.mutant_id}_gold_tb.v"
            fault_tb = td_p / f"{spec.mutant_id}_fault_tb.v"
            gold_tb.write_text(render_witness_tb_v(spec, expect_faulted=False), encoding="utf-8")
            fault_tb.write_text(render_witness_tb_v(spec, expect_faulted=True), encoding="utf-8")

            # 1. Golden RTL must match expected_gold
            g_bin = td_p / f"{spec.mutant_id}_gold.vvp"
            subprocess.run([iverilog, "-g2005", "-o", str(g_bin), str(rtl_path), str(gold_tb)], check=True, capture_output=True, text=True)
            g_run = subprocess.run([vvp, str(g_bin)], check=True, capture_output=True, text=True)
            gold_ok = f"WITNESS_GOLD_OK: {spec.mutant_id}" in g_run.stdout

            # 2. Faulted RTL must match expected_fault (which != expected_gold)
            f_bin = td_p / f"{spec.mutant_id}_fault.vvp"
            subprocess.run([iverilog, "-g2005", "-o", str(f_bin), str(mut_rtl), str(fault_tb)], check=True, capture_output=True, text=True)
            f_run = subprocess.run([vvp, str(f_bin)], check=True, capture_output=True, text=True)
            fault_diff_ok = f"WITNESS_FAULT_DIFF_OK: {spec.mutant_id}" in f_run.stdout

            # 3. Negative control: faulted RTL MUST FAIL golden TB!
            fg_bin = td_p / f"{spec.mutant_id}_fault_vs_gold.vvp"
            subprocess.run([iverilog, "-g2005", "-o", str(fg_bin), str(mut_rtl), str(gold_tb)], check=True, capture_output=True, text=True)
            fg_run = subprocess.run([vvp, str(fg_bin)], check=False, capture_output=True, text=True)
            fault_caught_by_gold_tb = (f"WITNESS_MISMATCH: {spec.mutant_id}" in fg_run.stdout) and (
                f"WITNESS_GOLD_OK: {spec.mutant_id}" not in fg_run.stdout
            )

            if not (gold_ok and fault_diff_ok and fault_caught_by_gold_tb):
                raise RuntimeError(
                    f"SAT witness simulation failed for {spec.mutant_id}: "
                    f"gold_ok={gold_ok}, fault_diff_ok={fault_diff_ok}, caught={fault_caught_by_gold_tb}"
                )
            results.append(
                {
                    "mutant_id": spec.mutant_id,
                    "module_name": spec.module_name,
                    "gold_ok": gold_ok,
                    "fault_diff_ok": fault_diff_ok,
                    "fault_caught_by_gold_tb": fault_caught_by_gold_tb,
                }
            )
    return {"simulated": len(results), "all_passed": True, "results": results}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--rtl", type=pathlib.Path, default=DEFAULT_RTL)
    ap.add_argument("--simulate", action="store_true", help="Run live iverilog/vvp golden-vs-faulted checks")
    args = ap.parse_args(argv)

    if args.simulate:
        out = simulate_all(args.rtl)
    else:
        out = verify_reference_all(args.rtl.read_text(encoding="utf-8"))
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
