#!/usr/bin/env python3
"""Offline stdlib unit tests for `silicon/scripts/core_kernel_verilog.py`."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import core_kernel_verilog as ckv  # noqa: E402


class TestCoreKernelVerilog(unittest.TestCase):
    def test_rtl_fault_patterns_match_uniquely(self) -> None:
        rtl_text = ckv.RTL.read_text()
        rtl_faults = [f for f in ckv.KERNEL_FAULTS if f[0] == "rtl"]
        self.assertGreaterEqual(len(rtl_faults), 4)
        for _, desc, good, bad in rtl_faults:
            self.assertEqual(rtl_text.count(good), 1, f"{desc}: expected 1 match for {good!r}")
            self.assertNotEqual(good, bad, f"{desc}: mutation must differ")

    def test_build_image_words_dirty_and_clean(self) -> None:
        rom = [0x0000_0013, 0x0010_0073]
        dom_a = [0x0000_006F]
        dom_b = [0x0010_0073]
        clean = ckv.build_image_words(rom, dom_a, dom_b, dirty_ram=False)
        self.assertEqual(clean[0x8000_0000], 0x0000_0013)
        self.assertEqual(clean[0x8000_0004], 0x0010_0073)
        self.assertEqual(clean[0x8000_2000], 0x0000_006F)
        self.assertEqual(clean[0x8000_4000], 0x0010_0073)
        self.assertNotIn(ckv.DIRTY_PT_START, clean)

        dirty = ckv.build_image_words(rom, dom_a, dom_b, dirty_ram=True)
        self.assertIn(ckv.DIRTY_PT_START, dirty)
        self.assertNotEqual(dirty[ckv.DIRTY_PT_START], 0)
        self.assertIn(ckv.DIRTY_VAULT_START, dirty)
        for i, w in enumerate(ckv.UNUSED_SENTINEL_WORDS):
            self.assertEqual(dirty[ckv.UNUSED_SENTINEL_ADDR + 4 * i], w)
        # ROM and payload words still override dirty background
        self.assertEqual(dirty[0x8000_0000], 0x0000_0013)
        self.assertEqual(dirty[0x8000_2000], 0x0000_006F)
        self.assertEqual(dirty[0x8000_4000], 0x0010_0073)

    def test_format_program_text_roundtrip_layout(self) -> None:
        words = {0x8000_0000: 0x11223344, 0x8000_0004: 0x55667788, 0x8000_2000: 0xAABBCCDD}
        txt = ckv.format_program_text("demo", 123, words, ext_up=40, ext_down=160)
        lines = txt.splitlines()
        self.assertEqual(lines[0], "program demo 123")
        self.assertEqual(lines[1], "# ext 40 160")
        self.assertEqual(lines[2], "@80000000 11223344 55667788")
        self.assertEqual(lines[3], "@80002000 aabbccdd")

    def test_mutate_rom_modifies_instructions(self) -> None:
        # Synthetic ROM containing a `lui` at idx 40 and `addi t0, x0, 0x80` (`0x08000293`)
        rom = [0x0000_0013] * 60
        rom[40] = 0x1234_52B7  # lui t0, 0x12345
        rom[50] = 0x0800_0293  # addi t0, x0, 0x80
        m1 = ckv.mutate_rom(rom, "corrupt_k1")
        self.assertEqual(m1[40], rom[40] ^ 0x1000)
        self.assertEqual(m1[50], rom[50])

        m2 = ckv.mutate_rom(rom, "disable_mtie")
        self.assertEqual(m2[50], 0x0000_0293)
        self.assertEqual(m2[40], rom[40])

    def test_analyze_trace_and_postconditions(self) -> None:
        satp_a = 0x8000_0000_0008_0008
        satp_b = 0x8000_0000_0008_000B
        init_words = ckv.build_image_words([0x13], [0x13], [0x13], dirty_ram=True)
        trace_lines = [
            f"80000000 00000013 3 [80001000]=a5 [80001020]=13370000000005a5 satp={satp_a:x} priv=0 cycle=1 instret=1",
            "2000 00000013 0 cycle=2 instret=2",
            "2004 irq 0 code=7 priv=3 cycle=3 instret=2",
            f"80000200 00000013 3 satp={satp_b:x} priv=0 cycle=4 instret=3",
            "4000 00000013 0 cycle=5 instret=4",
            "4004 irq 0 code=7 priv=3 cycle=6 instret=4",
            f"80000200 00000013 3 satp={satp_a:x} priv=0 cycle=7 instret=5",
            "2008 00000013 0 [80003000]=1555 cycle=8 instret=6",
            "80000300 00000013 3 uart=49 cycle=9 instret=7",
            "80000304 00000013 3 uart=50 cycle=10 instret=8",
            "80000308 00000013 3 uart=43 cycle=11 instret=9",
            "8000030c 00000013 3 uart=5f cycle=12 instret=10",
            f"80000200 00000013 3 satp={satp_b:x} priv=0 cycle=13 instret=11",
            "4008 00000013 0 [80005000]=1 cycle=14 instret=12",
            "80000310 00000013 3 uart=4d cycle=15 instret=13",
            "80000314 00000013 3 uart=41 cycle=16 instret=14",
            "80000318 00000013 3 uart=43 cycle=17 instret=15",
            "8000031c 00000013 3 uart=5f cycle=18 instret=16",
            "80000320 00000013 3 uart=4f cycle=19 instret=17",
            "80000324 00000013 3 uart=4b cycle=20 instret=18",
            "80000328 00000013 3 uart=a cycle=21 instret=19",
            "samples 0:0,0:1",
        ]
        summary = ckv.analyze_trace("roundrobin-multi-switch-witness", trace_lines, "halt", init_words, satp_a, satp_b)
        spec = next(s for s in ckv.SCENARIOS if s.name == "roundrobin-multi-switch-witness")
        self.assertEqual(ckv.check_postconditions(spec, summary), [])

        # Negative control: missing UART / clobbered unused RAM / insufficient switches must fail!
        bad_lines = list(trace_lines)
        bad_lines.insert(2, "80000008 00000013 3 [80006000]=dead0000 cycle=2 instret=2")
        bad_summary = ckv.analyze_trace("roundrobin-multi-switch-witness", bad_lines, "limit", init_words, satp_a, satp_b)
        errs = ckv.check_postconditions(spec, bad_summary)
        self.assertTrue(any("unused RAM" in e for e in errs), errs)
        self.assertTrue(any("clean halt" in e for e in errs), errs)

    def test_parse_const_matches_emit_kernel_roms_schema(self) -> None:
        consts = {
            "domA_code_base": 0x8000_2000,
            "domB_code_base": 0x8000_4000,
            "satp_domA": 0x8000_1000_0008_0008,
            "satp_domB": 0x8000_2000_0008_000B,
        }
        self.assertEqual(ckv._parse_const(consts, "domA_code_base"), 0x8000_2000)
        self.assertEqual(ckv._parse_const(consts, "domB_code_base"), 0x8000_4000)
        self.assertEqual(ckv._parse_const(consts, "satp_domA"), 0x8000_1000_0008_0008)
        self.assertEqual(ckv._parse_const(consts, "satp_domB"), 0x8000_2000_0008_000B)
        self.assertEqual(ckv._parse_const({"k": "0x80002000"}, "k"), 0x8000_2000)


if __name__ == "__main__":
    unittest.main()
