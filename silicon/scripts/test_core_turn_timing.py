#!/usr/bin/env python3
"""Comprehensive offline stdlib `unittest` suite for Round 9 TURN timing tools:
  - `silicon/scripts/core64_clint_sim.py`
  - `silicon/scripts/core_turn_tb.cpp`
  - `silicon/scripts/core_turn_timing.py`

All numbers checked here are computed in the pure-Python `Core64ClintSim` simulator
(Verilator RTL execution check pending).
"""
from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO = SCRIPTS_DIR.parent.parent
sys.path.insert(0, str(SCRIPTS_DIR))
sys.path.insert(0, str(REPO / "scripts" / "lockstep"))

import core64_clint_sim as sim_mod  # noqa: E402
import core_turn_timing as ctt  # noqa: E402
import rv64  # noqa: E402


def _make_sim(code: list[int], extra_words: dict[int, int] | None = None) -> sim_mod.Core64ClintSim:
    words = {sim_mod.DRAM_BASE + 4 * i: w for i, w in enumerate(code)}
    if extra_words:
        words.update(extra_words)
    sim = sim_mod.Core64ClintSim()
    sim.load_words(words)
    return sim


def _u64_words(addr: int, val: int) -> dict[int, int]:
    return {addr: val & 0xFFFF_FFFF, addr + 4: (val >> 32) & 0xFFFF_FFFF}


class TestCore64ClintSimCycles(unittest.TestCase):
    """Exact cycle-count verification of `Core64ClintSim` against `pp_rv64im_clint_core.v`."""

    def test_basic_m_mode_instruction_cycle_counts(self) -> None:
        # M-mode: ALU=3, branch=3, store=3, CSR=3, UART=3, DRAM ld=4, CLINT ld/sd=3, mul/mulhu/div=68
        code = [
            rv64.encode("addi", rd=1, rs1=0, imm=17),             # 0: ALU (3)
            rv64.encode("bne", rs1=1, rs2=0, imm=4),              # 1: branch taken (3)
            rv64.encode("auipc", rd=2, imm=1 << 12),              # 2: auipc -> 0x8000_1008 (3)
            rv64.encode("sd", rs1=2, rs2=1, imm=0),               # 3: DRAM store (3)
            rv64.encode("ld", rd=3, rs1=2, imm=0),                # 4: DRAM load (4)
            rv64.encode("csrrs", rd=4, rs1=0, csr=rv64.CSRS["misa"]),  # 5: CSR read (3)
            rv64.encode("lui", rd=5, imm=0x10000 << 12),          # 6: UART base (3)
            rv64.encode("addi", rd=6, rs1=0, imm=ord("Z")),       # 7: ALU (3)
            rv64.encode("sb", rs1=5, rs2=6, imm=0),               # 8: UART TX store (3)
            rv64.encode("lui", rd=7, imm=0x0200C << 12),          # 9: CLINT mtime hi (3)
            rv64.encode("ld", rd=8, rs1=7, imm=-8),               # 10: CLINT ld mtime (3!)
            rv64.encode("lui", rd=9, imm=0x02004 << 12),          # 11: CLINT mtimecmp (3)
            rv64.encode("addi", rd=10, rs1=8, imm=500),           # 12: ALU (3)
            rv64.encode("sd", rs1=9, rs2=10, imm=0),              # 13: CLINT sd mtimecmp (3)
            rv64.encode("mul", rd=11, rs1=1, rs2=3),              # 14: mul (68)
            rv64.encode("mulhu", rd=12, rs1=1, rs2=3),            # 15: mulhu (68)
            rv64.encode("div", rd=13, rs1=11, rs2=1),             # 16: div (68)
        ]
        sim = _make_sim(code)
        expected_cycles = [3, 3, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 68, 68, 68]
        got = [sim.step_instruction(fast=False).cycles for _ in expected_cycles]
        self.assertEqual(got, expected_cycles)
        self.assertEqual(sim.regs[3], 17)
        self.assertEqual(sim.regs[4], sim_mod.MISA_VALUE)
        self.assertEqual(bytes(sim.uart_tx), b"Z")
        self.assertEqual(sim.regs[11], 17 * 17)
        self.assertEqual(sim.regs[12], 0)
        self.assertEqual(sim.regs[13], 17)
        self.assertEqual(sim.mtimecmp, sim.regs[8] + 500)

    def test_exception_4_cycles_and_irq_1_cycle_and_wfi_wake_mie0(self) -> None:
        handler_addr = sim_mod.DRAM_BASE + 0x100
        # Main: set mtvec, execute illegal insn (4-cycle trap -> handler skips +4), then arm CLINT + wfi with MIE=0,
        # then enable MIE=1 so pending MTI takes 1-cycle interrupt!
        main = [
            rv64.encode("auipc", rd=5, imm=0),                    # 0: 0x8000_0000
            rv64.encode("addi", rd=5, rs1=5, imm=0x100),          # 1: handler_addr = 0x8000_0100
            rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["mtvec"]),  # 2
            0x0000_0000,                                          # 3: illegal -> 4-cycle exception!
            # Returned here at +0x10 after handler bumps mepc += 4:
            rv64.encode("addi", rd=6, rs1=0, imm=0x80),           # 4: MTIE bit
            rv64.encode("csrrw", rd=0, rs1=6, csr=rv64.CSRS["mie"]),    # 5: enable MTIE (mstatus.MIE stays 0!)
            rv64.encode("lui", rd=7, imm=0x0200C << 12),          # 6
            rv64.encode("ld", rd=8, rs1=7, imm=-8),               # 7: read mtime (tick_held)
            rv64.encode("addi", rd=8, rs1=8, imm=40),             # 8: alarm = mtime + 40
            rv64.encode("lui", rd=9, imm=0x02004 << 12),          # 9
            rv64.encode("sd", rs1=9, rs2=8, imm=0),               # 10: mtimecmp = alarm
            rv64.encode("wfi"),                                   # 11: wait with MIE=0!
            rv64.encode("addi", rd=10, rs1=0, imm=0x77),          # 12: executes right after wake!
            rv64.encode("csrrsi", rd=0, rs1=8, csr=rv64.CSRS["mstatus"]),  # 13: set mstatus.MIE=1 -> next step is 1-cycle IRQ!
            rv64.encode("addi", rd=11, rs1=0, imm=0x99),          # 14: preempted by 1-cycle MTI!
        ]
        handler = [
            rv64.encode("csrrs", rd=28, rs1=0, csr=rv64.CSRS["mepc"]),
            rv64.encode("addi", rd=28, rs1=28, imm=4),
            rv64.encode("csrrw", rd=0, rs1=28, csr=rv64.CSRS["mepc"]),
            rv64.encode("mret"),
        ]
        extra = {handler_addr + 4 * i: w for i, w in enumerate(handler)}
        sim = _make_sim(main, extra)

        for _ in range(3):
            self.assertEqual(sim.step_instruction(fast=False).cycles, 3)

        # Illegal instruction -> 4-cycle exception entry to mtvec
        exc_step = sim.step_instruction(fast=False)
        self.assertEqual(exc_step.cycles, 4)
        self.assertEqual(exc_step.trap_cause, 2)
        self.assertEqual(sim.pc, handler_addr)
        # Handler runs 4 insns (3 cycles each) and mret's to main[4]
        for _ in range(4):
            self.assertEqual(sim.step_instruction(fast=False).cycles, 3)
        self.assertEqual(sim.pc, sim_mod.DRAM_BASE + 16)

        # Run up to and including `wfi` (8 insns: main[4..11])
        for _ in range(8):
            sim.step_instruction(fast=False)
        self.assertEqual(sim.phase, sim_mod.PHASE_HALTED)
        self.assertEqual(sim.mstatus & 8, 0)  # mstatus.MIE == 0!
        alarm = sim.mtimecmp

        # Idle in HALTED until mtime == alarm, then wake in 1 cycle!
        idle_cycles = 0
        while True:
            st = sim.step_instruction(fast=False)
            if st.kind == "wake":
                self.assertEqual(st.start_tick, alarm)
                self.assertEqual(st.cycles, 1)
                break
            self.assertEqual(st.kind, "idle")
            idle_cycles += 1
        self.assertGreater(idle_cycles, 0)
        # Exact wake tick: first post-wfi instruction begins at alarm + 1!
        self.assertEqual(sim.tick, alarm + 1)
        self.assertEqual(sim.pc, sim_mod.DRAM_BASE + 4 * 12)

        # Post-wfi `addi x10, x0, 0x77` executes WITHOUT taking an IRQ (MIE=0)
        post = sim.step_instruction(fast=False)
        self.assertEqual(post.kind, "insn")
        self.assertEqual(post.cycles, 3)
        self.assertEqual(sim.regs[10], 0x77)

        # Enable MIE=1 -> immediately next step takes MTI interrupt in EXACTLY 1 cycle!
        sim.step_instruction(fast=False)
        irq = sim.step_instruction(fast=False)
        self.assertEqual(irq.kind, "irq")
        self.assertEqual(irq.irq_code, 7)
        self.assertEqual(irq.cycles, 1)
        self.assertEqual(sim.pc, handler_addr)
        self.assertEqual(sim.mcause, (1 << 63) | 7)

    def test_wfi_jitter_absorption_equalizes_start_tick(self) -> None:
        """Two programs entering `wfi` at different earlier ticks both start post-`wfi` at `alarm + 1`."""
        alarm = 120

        def run_with_padding(n_nops: int) -> int:
            code = [
                rv64.encode("addi", rd=6, rs1=0, imm=0x80),
                rv64.encode("csrrw", rd=0, rs1=6, csr=rv64.CSRS["mie"]),
                rv64.encode("lui", rd=9, imm=0x02004 << 12),
                rv64.encode("addi", rd=8, rs1=0, imm=alarm),
                rv64.encode("sd", rs1=9, rs2=8, imm=0),
                *[rv64.encode("addi", rd=0, rs1=0, imm=0) for _ in range(n_nops)],
                rv64.encode("wfi"),
                rv64.encode("addi", rd=10, rs1=0, imm=1),
            ]
            sim = _make_sim(code)
            while sim.regs[10] == 0:
                if sim.pc == sim_mod.DRAM_BASE + 4 * (len(code) - 1) and sim.begins_o:
                    return sim.tick
                sim.step_instruction(fast=False)
            raise AssertionError("unreachable")

        t_short = run_with_padding(0)
        t_long = run_with_padding(11)
        self.assertEqual(t_short, alarm + 1)
        self.assertEqual(t_long, alarm + 1)

    def test_sv39_walk_exact_cycle_counts_1_2_3_levels(self) -> None:
        """Verify Sv39 translation adds +3 (gigapage), +5 (megapage), and +7 (4 KiB page) cycles."""
        l2_pa = 0x8000_8000
        l1_pa = 0x8000_9000
        l0_pa = 0x8000_A000
        u_code_pa = 0x8000_2000
        u_data_pa = 0x8000_3000

        def measure_u_cycles(pt_words: dict[int, int], u_va: int, u_code: list[int]) -> list[int]:
            # Open all memory in PMP0 (NAPOT all-ones) so only Sv39 is tested; enter U-mode at u_va.
            boot = [
                rv64.encode("addi", rd=5, rs1=0, imm=-1),
                rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["pmpaddr0"]),
                rv64.encode("addi", rd=5, rs1=0, imm=0x1F),
                rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["pmpcfg0"]),
                # satp = (8 << 60) | (l2_pa >> 12)
                rv64.encode("lui", rd=5, imm=-(1 << 31)),
                rv64.encode("slli", rd=5, rs1=5, imm=32),
                rv64.encode("lui", rd=6, imm=0x00080 << 12),
                rv64.encode("ori", rd=6, rs1=6, imm=8),
                rv64.encode("or", rd=5, rs1=5, rs2=6),
                rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["satp"]),
                rv64.encode("sfence.vma", rs1=0, rs2=0),
                rv64.encode("lui", rd=5, imm=u_va & 0xFFFF_F000),
                rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["mepc"]),
                rv64.encode("addi", rd=5, rs1=0, imm=3),
                rv64.encode("slli", rd=5, rs1=5, imm=11),
                rv64.encode("csrrc", rd=0, rs1=5, csr=rv64.CSRS["mstatus"]),
                rv64.encode("mret"),
            ]
            extra = dict(pt_words)
            for i, w in enumerate(u_code):
                extra[u_code_pa + 4 * i] = w
            sim = _make_sim(boot, extra)
            for _ in range(len(boot)):
                sim.step_instruction(fast=False)
            self.assertEqual(sim.priv, sim_mod.PRIV_U)
            self.assertEqual(sim.pc, u_va)
            return [sim.step_instruction(fast=False).cycles for _ in u_code]

        # 1-level gigapage at VPN2=0 (VA 0x0000_2000 -> PA 0x8000_2000, V|R|W|X|U|A|D = 0xDF)
        pte_giga = ((0x80000 << 10) | 0xDF)
        u_prog_1 = [
            rv64.encode("addi", rd=1, rs1=0, imm=9),
            rv64.encode("mul", rd=2, rs1=1, rs2=1),
        ]
        # Fetch adds +3 cycles: ALU = 3+3 = 6, mul = 68+3 = 71!
        self.assertEqual(measure_u_cycles(_u64_words(l2_pa + 0, pte_giga), 0x2000, u_prog_1), [6, 71])

        # 2-level megapage: L2[0] -> L1, L1[0] -> PA 0x8000_0000 (2 MiB, V|R|W|X|U|A|D = 0xDF)
        pt_2 = {
            **_u64_words(l2_pa + 0, ((l1_pa >> 12) << 10) | 0x01),
            **_u64_words(l1_pa + 0, ((0x80000 << 10) | 0xDF)),
        }
        # Fetch adds +5 cycles: ALU = 3+5 = 8, mul = 68+5 = 73!
        self.assertEqual(measure_u_cycles(pt_2, 0x2000, u_prog_1), [8, 73])

        # 3-level 4 KiB pages: VA 0x2000 -> u_code_pa, VA 0x3000 -> u_data_pa
        pt_3 = {
            **_u64_words(l2_pa + 0, ((l1_pa >> 12) << 10) | 0x01),
            **_u64_words(l1_pa + 0, ((l0_pa >> 12) << 10) | 0x01),
            **_u64_words(l0_pa + 8 * 2, ((u_code_pa >> 12) << 10) | 0xDB),
            **_u64_words(l0_pa + 8 * 3, ((u_data_pa >> 12) << 10) | 0xD7),
        }
        u_prog_3 = [
            rv64.encode("lui", rd=6, imm=3 << 12),          # 3 + 7 = 10
            rv64.encode("sd", rs1=6, rs2=6, imm=0),         # 3 + 7 + 7 = 17
            rv64.encode("ld", rd=7, rs1=6, imm=0),          # 4 + 7 + 7 = 18
            rv64.encode("mul", rd=8, rs1=7, rs2=7),         # 68 + 7 = 75
        ]
        self.assertEqual(measure_u_cycles(pt_3, 0x2000, u_prog_3), [10, 17, 18, 75])

    def test_fast_skip_muldiv_and_halted_exact_bit_parity(self) -> None:
        """`fast=True` (skipping MULDIV & HALTED inner cycles) matches pure `step_cycle(0)` bit-for-bit."""
        code = [
            rv64.encode("addi", rd=1, rs1=0, imm=-123),
            rv64.encode("addi", rd=2, rs1=0, imm=45),
            rv64.encode("mul", rd=3, rs1=1, rs2=2),
            rv64.encode("mulhu", rd=4, rs1=1, rs2=2),
            rv64.encode("div", rd=5, rs1=1, rs2=2),
            rv64.encode("rem", rd=6, rs1=1, rs2=2),
            rv64.encode("addi", rd=7, rs1=0, imm=0x80),
            rv64.encode("csrrw", rd=0, rs1=7, csr=rv64.CSRS["mie"]),
            rv64.encode("lui", rd=8, imm=0x02004 << 12),
            rv64.encode("addi", rd=9, rs1=0, imm=500),
            rv64.encode("sd", rs1=8, rs2=9, imm=0),
            rv64.encode("wfi"),
            rv64.encode("addi", rd=10, rs1=0, imm=99),
        ]
        s_ref = _make_sim(code)
        s_fast = _make_sim(code)

        # Compare every instruction through wfi wake and final addi
        while s_ref.regs[10] == 0:
            s_ref.step_instruction(fast=False)
            if s_fast.phase == sim_mod.PHASE_HALTED and not s_fast.irq_wake_o:
                # Match exact tick count by stepping s_ref through the skipped idle cycles too
                skipped = s_fast.fast_skip_halted(1000)
                for _ in range(skipped - 1):
                    s_ref.step_instruction(fast=False)
            else:
                s_fast.step_instruction(fast=True)
            self.assertEqual(s_fast.snapshot(), s_ref.snapshot())
        self.assertEqual(s_fast.regs[10], 99)
        self.assertEqual(s_fast.tick, 504)  # wake at 500 -> FETCH at 501 -> addi (3 cyc) -> 504


class TestRoundRobinBootAndT1a(unittest.TestCase):
    """Cross-check `Core64ClintSim` against `RoundRobinRom.lean` and verify T1a leaks."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.rom_words = ctt.parse_lean_rom(ctt.DEFAULT_RR_LEAN, rom_def="bootStage3RoundRobinRom")
        cls.consts = {
            "domA_code_base": ctt.DOMA_CODE_BASE,
            "domB_code_base": ctt.DOMB_CODE_BASE,
            "satp_domA": ctt.SATP_DOMA,
            "satp_domB": ctt.SATP_DOMB,
            "rr_switch_count_addr": ctt.RR_SWITCH_COUNT_ADDR,
        }

    def test_lean_rom_length_and_exact_9546_boot_and_witness(self) -> None:
        """Exact Lean `bootStage3RoundRobinRom` boots in 9546 steps and passes multi-switch witness."""
        self.assertEqual(len(self.rom_words), 322)
        info = ctt.verify_roundrobin_witness(self.rom_words, self.consts)
        self.assertTrue(info["ok"], info)
        self.assertEqual(info["boot_steps"], ctt.RR_BOOT_STEPS)
        self.assertEqual(info["boot_tick"], 28670)
        self.assertEqual(info["boot_pc"], 0x2000)
        self.assertEqual(info["boot_satp"], ctt.SATP_DOMA)
        self.assertEqual(info["uart"], "IPC_MAC_OK\n")
        self.assertGreaterEqual(info["switch_count"], 3)
        self.assertGreaterEqual(info["mti_irqs"], 2)
        self.assertTrue(info["unused_sentinel_intact"])

    def test_t1a_clean_control_and_concrete_leaks_multi_turn(self) -> None:
        """Clean control has 0 diff; old kernel leaks on minimal T4 mul pair, ecall straddle, and early exit
        (computed in Python simulator; Verilator check pending)."""
        pairs = ctt.canonical_t1a_pairs()
        comps, _ = ctt.evaluate_pairs(
            engine="python",
            rom_words=self.rom_words,
            pairs=pairs,
            consts=self.consts,
            target_turns=6,
            fast=True,
        )
        by_name = {c.name: c for c in comps}

        # 1. Clean-pipeline identical-pair control: MUST be 0 across all turns!
        ctrl = by_name["clean-control-identical"]
        self.assertTrue(ctrl.b_ran)
        self.assertEqual(ctrl.boot_tick_1, 28670)
        self.assertEqual(ctrl.b_starts_1, (37083, 53909, 70735))
        self.assertEqual(ctrl.b_diffs, (0, 0, 0))
        self.assertEqual(ctrl.max_abs_diff, 0)

        # 2. Minimal T4 counterexample: 1-insn `jal x0, 0` vs 2-insn `mul; jal -4`
        # Drifts across multiple turns: +15, +40, +65 cycles!
        t4 = by_name["minimal-t4-jal-vs-mul"]
        self.assertEqual(t4.b_starts_1, (37083, 53909, 70735))
        self.assertEqual(t4.b_starts_2, (37098, 53949, 70800))
        self.assertEqual(t4.b_diffs, (15, 40, 65))
        self.assertGreater(t4.b_diffs[2], t4.b_diffs[0])  # cumulative secular drift!

        # 3. Single-mul straddle & SYS_IPC_SEND_MAC boundary straddle!
        mul_s = by_name["max-mul-straddle"]
        self.assertEqual(mul_s.b_diffs[0], 67)
        ecall_s = by_name["ecall-mac-straddle"]
        self.assertEqual(ecall_s.b_starts_2[0], 37633)
        self.assertEqual(ecall_s.b_diffs, (550, 550, 550))

        # 4. Early exit & crash distinguishability
        ex = by_name["early-exit-vs-loop"]
        self.assertEqual(ex.b_starts_2[0], 29085)
        self.assertEqual(ex.b_diffs[0], -7998)
        self.assertTrue(ex.b_count_mismatch)  # idle turns skipped -> B gets 5 turns instead of 3!
        eb = by_name["ebreak-vs-early-exit"]
        self.assertEqual(eb.b_diffs[0], 27)


class TestGeneratorT1cBatchAndWatch(unittest.TestCase):
    """Determinism, category coverage, T1c detection, Verilator batch format, and watch-line validation."""

    def test_random_pair_generator_determinism_and_full_coverage(self) -> None:
        p1 = ctt.generate_random_pairs(seed=ctt.DEFAULT_SEED, count=1000)
        p2 = ctt.generate_random_pairs(seed=ctt.DEFAULT_SEED, count=50)
        self.assertEqual(len(p1), 1000)
        self.assertEqual(p1[:50], p2)
        cats_a1 = {p.category_a1 for p in p1}
        cats_a2 = {p.category_a2 for p in p1}
        self.assertEqual(cats_a1, set(ctt.PROGRAM_CATEGORIES))
        self.assertEqual(cats_a2, set(ctt.PROGRAM_CATEGORIES))
        b_kinds = {p.b_kind for p in p1}
        self.assertEqual(b_kinds, {"b_alu_loop", "b_sv39_mem", "b_mul_loop", "b_verify_loop"})
        for p in p1:
            self.assertGreater(len(p.dom_a1), 0)
            self.assertLessEqual(len(p.dom_a1), 1024)
            self.assertGreater(len(p.dom_a2), 0)
            self.assertLessEqual(len(p.dom_a2), 1024)
            self.assertGreater(len(p.dom_b), 0)

    def test_batch_format_and_tb_output_parser_roundtrip(self) -> None:
        spec = ctt.RunSpec("case-0", (0x0000_006F,), (0x0000_006F,), 100_000, 4)
        consts = {"satp_domA": ctt.SATP_DOMA, "satp_domB": ctt.SATP_DOMB, "rr_switch_count_addr": ctt.RR_SWITCH_COUNT_ADDR}
        txt = ctt.format_batch_text([0x0000_0013, 0x1050_0073], [spec], consts, dirty_ram=True)
        self.assertIn("const satp_a 8000100000080008", txt)
        self.assertIn("rom\n@80000000 00000013 10500073\nendrom", txt)
        self.assertIn("run case-0 100000 4", txt)
        self.assertIn("endrun", txt)

        sample_out = (
            "# turn timing 1 core64-clint\n"
            "result case-0 end=turns total_cycles=70735 boot_tick=28670 wait_cycles=1234 "
            "mti_irqs=5 switch_count=5 uart=4950435f turns=A:28670:2000:0,B:37083:4000:400\n"
        )
        parsed = ctt.parse_tb_output(sample_out)
        self.assertIn("case-0", parsed)
        r = parsed["case-0"]
        self.assertEqual(r.end, "turns")
        self.assertEqual(r.total_cycles, 70735)
        self.assertEqual(r.boot_tick, 28670)
        self.assertEqual(r.wait_cycles, 1234)
        self.assertEqual(r.uart_bytes, b"IPC_")
        self.assertEqual(r.b_turn_ticks(), [37083])
        self.assertAlmostEqual(r.wait_share_post_boot, 1234 / (70735 - 28670))

    def test_core_turn_tb_cpp_signal_names_match_rtl(self) -> None:
        tb_text = ctt.TB_CPP.read_text(encoding="utf-8")
        rtl_text = ctt.RTL.read_text(encoding="utf-8")
        for port in ("phase_o", "begins_o", "pc_o", "tick_o", "uart_valid", "uart_byte", "irq_take_o", "irq_wake_o", "irq_code_o"):
            self.assertIn(f"top->{port}", tb_text)
            self.assertIn(port, rtl_text)
        for internal in ("bank0", "bank7", "regs", "priv", "satp", "mie"):
            self.assertIn(f"pp_rv64im_clint_core__DOT__{internal}", tb_text)

    def test_t1c_detector_and_rom_mutators_and_manifest_loader(self) -> None:
        clean = [
            ctt.PairComparison(0, "p0", "alu_loop", "muldiv_heavy", "b_jal", 28670, 28670, (38670, 58670), (38670, 58670), (0, 0), 0, False, True, None)
        ]
        self.assertEqual(ctt.check_mistake_detected(clean), (False, 0, ""))

        leaking = [
            ctt.PairComparison(0, "p0", "alu_loop", "muldiv_heavy", "b_jal", 28670, 28670, (38670,), (38685,), (15,), 15, False, True, None)
        ]
        caught, diff, who = ctt.check_mistake_detected(leaking)
        self.assertTrue(caught)
        self.assertEqual(diff, 15)
        self.assertEqual(who, "p0")

        # Synthetic fixed-turn ROM with 2 `wfi`s and a `lui t2, 4` at idx 110
        synth = [rv64.encode("addi", rd=0, rs1=0, imm=0)] * 120
        synth[105] = rv64.encode("wfi")
        synth[110] = rv64.encode("lui", rd=7, imm=4 << 12)
        synth[118] = rv64.encode("wfi")
        m_nowait = ctt.mutate_fixed_turn_rom(synth, "no_waiting")
        self.assertEqual(m_nowait[105], rv64.encode("addi", rd=0, rs1=0, imm=0))
        self.assertEqual(m_nowait[118], rv64.encode("wfi"))
        m_small = ctt.mutate_fixed_turn_rom(synth, "s_too_small")
        self.assertEqual(m_small[110], rv64.encode("addi", rd=7, rs1=0, imm=256))

        # Manifest JSON round-trip (both emit_kernel_roms and standalone schemas)
        with tempfile.TemporaryDirectory() as td:
            p_emit = Path(td) / "emit.json"
            p_emit.write_text(json.dumps({"roms": {"fixed_turn": ["0x00000013", "0x10500073"]}, "constants": {"satp_domA": ctt.SATP_DOMA}}))
            ws, cs = ctt.load_rom_manifest(p_emit, rom_key="fixed_turn")
            self.assertEqual(ws, [0x0000_0013, 0x1050_0073])
            self.assertEqual(cs["satp_domA"], ctt.SATP_DOMA)

    def test_watch_lines_valid_under_watch_line_parse(self) -> None:
        buf = io.StringIO()
        now = [1_798_900_000.0]
        w = ctt.make_watch("turn-test-01", "cea2a17", out=buf, clock=lambda: now[0])
        self.assertTrue(w.tick("t1a old kernel", 1, 20, num={"pairs_done": 1, "max_diff_cycles": 15}))
        now[0] += 30.0
        self.assertTrue(
            w.state(
                "t1a old kernel",
                20,
                20,
                num={"pairs_done": 20, "max_diff_cycles": 550, "nonzero_pairs": 19},
                series={"pair_starts": [[1, 0, 15], [2, 0, 550]]},
                now=True,
            )
        )
        self.assertTrue(w.end("done", part="t1a old kernel", done=20, of=20, num={"pairs_done": 20, "max_diff_cycles": 550}))
        lines = [ln for ln in buf.getvalue().splitlines() if ln.strip()]
        self.assertEqual(len(lines), 3)
        for ln in lines:
            parsed = ctt.parse_watch_line(ln)
            self.assertIsNotNone(parsed, f"watch_line.parse rejected: {ln}")
            job, kind, payload = parsed
            self.assertEqual(job, "turn")
            self.assertIn(kind, ("tick", "state", "end"))
            self.assertEqual(payload["run"], "turn-test-01")


if __name__ == "__main__":
    unittest.main()
