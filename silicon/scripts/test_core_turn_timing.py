#!/usr/bin/env python3
"""Comprehensive offline stdlib `unittest` suite for Round 9 TURN timing tools,
aligned verbatim with frozen pre-registration plan `020da373e7dc64d87b5b7bce4fb9ce968bccd761`:
  - `silicon/scripts/core64_clint_sim.py`
  - `silicon/scripts/core_turn_tb.cpp`
  - `silicon/scripts/core_turn_timing.py`

All numbers checked here are computed in the pure-Python `Core64ClintSim` simulator
(Verilator RTL execution check pending).
"""
from __future__ import annotations

import collections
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
            rv64.encode("ld", rd=8, rs1=7, imm=-8),               # 10: CLINT ld mtime (3)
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
        main = [
            rv64.encode("auipc", rd=5, imm=0),
            rv64.encode("addi", rd=5, rs1=5, imm=0x100),
            rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["mtvec"]),
            0x0000_0000,
            rv64.encode("addi", rd=6, rs1=0, imm=0x80),
            rv64.encode("csrrw", rd=0, rs1=6, csr=rv64.CSRS["mie"]),
            rv64.encode("lui", rd=7, imm=0x0200C << 12),
            rv64.encode("ld", rd=8, rs1=7, imm=-8),
            rv64.encode("addi", rd=8, rs1=8, imm=40),
            rv64.encode("lui", rd=9, imm=0x02004 << 12),
            rv64.encode("sd", rs1=9, rs2=8, imm=0),
            rv64.encode("wfi"),
            rv64.encode("addi", rd=10, rs1=0, imm=0x77),
            rv64.encode("csrrsi", rd=0, rs1=8, csr=rv64.CSRS["mstatus"]),
            rv64.encode("addi", rd=11, rs1=0, imm=0x99),
        ]
        handler = [
            rv64.encode("csrrs", rd=28, rs1=0, csr=rv64.CSRS["mepc"]),
            rv64.encode("addi", rd=28, rs1=28, imm=4),
            rv64.encode("csrrw", rd=0, rs1=28, csr=rv64.CSRS["mepc"]),
            rv64.encode("mret"),
        ]
        sim = _make_sim(main, {handler_addr + 4 * i: w for i, w in enumerate(handler)})

        for _ in range(3):
            self.assertEqual(sim.step_instruction(fast=False).cycles, 3)

        exc_step = sim.step_instruction(fast=False)
        self.assertEqual(exc_step.cycles, 4)
        self.assertEqual(exc_step.trap_cause, 2)
        self.assertEqual(sim.pc, handler_addr)
        for _ in range(4):
            self.assertEqual(sim.step_instruction(fast=False).cycles, 3)
        self.assertEqual(sim.pc, sim_mod.DRAM_BASE + 16)

        for _ in range(8):
            sim.step_instruction(fast=False)
        self.assertEqual(sim.phase, sim_mod.PHASE_HALTED)
        self.assertEqual(sim.mstatus & 8, 0)
        alarm = sim.mtimecmp

        while True:
            st = sim.step_instruction(fast=False)
            if st.kind == "wake":
                self.assertEqual(st.start_tick, alarm)
                self.assertEqual(st.cycles, 1)
                break
            self.assertEqual(st.kind, "idle")
        self.assertEqual(sim.tick, alarm + 1)

        post = sim.step_instruction(fast=False)
        self.assertEqual(post.kind, "insn")
        self.assertEqual(post.cycles, 3)
        self.assertEqual(sim.regs[10], 0x77)

        sim.step_instruction(fast=False)
        irq = sim.step_instruction(fast=False)
        self.assertEqual(irq.kind, "irq")
        self.assertEqual(irq.irq_code, 7)
        self.assertEqual(irq.cycles, 1)
        self.assertEqual(sim.pc, handler_addr)

    def test_wfi_jitter_absorption_equalizes_start_tick(self) -> None:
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

        self.assertEqual(run_with_padding(0), alarm + 1)
        self.assertEqual(run_with_padding(11), alarm + 1)

    def test_sv39_walk_exact_cycle_counts_1_2_3_levels_and_exact_delay_residues(self) -> None:
        """Verify Sv39 +3/+5/+7 walk cycles and exact single-cycle `emit_exact_umode_delay` for all 20 residues."""
        l2_pa, l1_pa, l0_pa = 0x8000_8000, 0x8000_9000, 0x8000_A000
        u_code_pa, u_data_pa = 0x8000_2000, 0x8000_3000

        def enter_u(pt_words: dict[int, int], u_code: list[int]) -> sim_mod.Core64ClintSim:
            boot = [
                rv64.encode("addi", rd=5, rs1=0, imm=-1),
                rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["pmpaddr0"]),
                rv64.encode("addi", rd=5, rs1=0, imm=0x1F),
                rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["pmpcfg0"]),
                rv64.encode("lui", rd=5, imm=-(1 << 31)),
                rv64.encode("slli", rd=5, rs1=5, imm=32),
                rv64.encode("lui", rd=6, imm=0x00080 << 12),
                rv64.encode("ori", rd=6, rs1=6, imm=8),
                rv64.encode("or", rd=5, rs1=5, rs2=6),
                rv64.encode("csrrw", rd=0, rs1=5, csr=rv64.CSRS["satp"]),
                rv64.encode("sfence.vma", rs1=0, rs2=0),
                rv64.encode("lui", rd=5, imm=2 << 12),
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
            self.assertEqual(sim.pc, 0x2000)
            return sim

        u_prog_1 = [rv64.encode("addi", rd=1, rs1=0, imm=9), rv64.encode("mul", rd=2, rs1=1, rs2=1)]
        s1 = enter_u(_u64_words(l2_pa, (0x80000 << 10) | 0xDF), u_prog_1)
        self.assertEqual([s1.step_instruction(fast=False).cycles for _ in u_prog_1], [6, 71])

        pt_2 = {
            **_u64_words(l2_pa, ((l1_pa >> 12) << 10) | 0x01),
            **_u64_words(l1_pa, (0x80000 << 10) | 0xDF),
        }
        s2 = enter_u(pt_2, u_prog_1)
        self.assertEqual([s2.step_instruction(fast=False).cycles for _ in u_prog_1], [8, 73])

        pt_3 = {
            **_u64_words(l2_pa, ((l1_pa >> 12) << 10) | 0x01),
            **_u64_words(l1_pa, ((l0_pa >> 12) << 10) | 0x01),
            **_u64_words(l0_pa + 16, ((u_code_pa >> 12) << 10) | 0xDB),
            **_u64_words(l0_pa + 24, ((u_data_pa >> 12) << 10) | 0xD7),
        }
        u_prog_3 = [
            rv64.encode("lui", rd=6, imm=3 << 12),
            rv64.encode("sd", rs1=6, rs2=6, imm=0),
            rv64.encode("ld", rd=7, rs1=6, imm=0),
            rv64.encode("mul", rd=8, rs1=7, rs2=7),
        ]
        s3 = enter_u(pt_3, u_prog_3)
        self.assertEqual([s3.step_instruction(fast=False).cycles for _ in u_prog_3], [10, 17, 18, 75])

        # Verify `emit_exact_umode_delay(D)` hits EVERY single cycle residue `D = 200..219` with 0-cycle error!
        for target_d in range(200, 220):
            delay_code = ctt.emit_exact_umode_delay(target_d, data_page_hi=3)
            marker_pc = 0x2000 + 4 * len(delay_code)
            sim = enter_u(pt_3, delay_code + [rv64.encode("addi", rd=10, rs1=0, imm=1)])
            t0 = sim.tick
            while sim.pc != marker_pc:
                sim.step_instruction(fast=True)
            self.assertEqual(sim.tick - t0, target_d, f"delay mismatch for target_d={target_d}")

    def test_fast_skip_muldiv_and_halted_exact_bit_parity(self) -> None:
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

        while s_ref.regs[10] == 0:
            s_ref.step_instruction(fast=False)
            if s_fast.phase == sim_mod.PHASE_HALTED and not s_fast.irq_wake_o:
                skipped = s_fast.fast_skip_halted(1000)
                for _ in range(skipped - 1):
                    s_ref.step_instruction(fast=False)
            else:
                s_fast.step_instruction(fast=True)
            self.assertEqual(s_fast.snapshot(), s_ref.snapshot())
        self.assertEqual(s_fast.regs[10], 99)
        self.assertEqual(s_fast.tick, 504)


class TestRoundRobinBootAndT1a(unittest.TestCase):
    """Cross-check `Core64ClintSim` against `RoundRobinRom.lean` and verify `020da37` §4.4 T1a leaks."""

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
        self.assertEqual(len(self.rom_words), 322)
        info = ctt.verify_roundrobin_witness(self.rom_words, self.consts)
        self.assertTrue(info["ok"], info)
        self.assertEqual(info["boot_steps"], ctt.RR_BOOT_STEPS)
        self.assertEqual(info["boot_tick"], ctt.RR_BOOT_TICK)
        self.assertEqual(info["boot_pc"], 0x2000)
        self.assertEqual(info["boot_satp"], ctt.SATP_DOMA)
        self.assertEqual(info["uart"], "IPC_MAC_OK\n")
        self.assertGreaterEqual(info["switch_count"], 3)
        self.assertTrue(info["unused_sentinel_intact"])

    def test_t1a_clean_control_and_exact_020da37_section44_numbers(self) -> None:
        """Verify `020da37` §4.4 analytical leak predictions to the single clock cycle (Python sim; Verilator pending)."""
        pairs = ctt.canonical_t1a_pairs(turn0_budget=ctt.RR_TURN0_BUDGET)
        comps, _ = ctt.evaluate_pairs(
            engine="python",
            rom_words=self.rom_words,
            pairs=pairs,
            consts=self.consts,
            target_turns=6,
            fast=True,
        )
        by_name = {c.name: c for c in comps}

        # Clean-pipeline control
        ctrl = by_name["clean-control-identical"]
        self.assertTrue(ctrl.b_ran)
        self.assertEqual(ctrl.boot_tick_1, 28670)
        self.assertEqual(ctrl.b_starts_1, (37083, 53909, 70735))
        self.assertEqual(ctrl.b_diffs, (0, 0, 0))

        # Minimal T4 counterexample (`020da37` §4.4: 37,083 vs 37,098 -> +15, compounding to +40, +65)
        t4 = by_name["minimal-t4-jal-vs-mul"]
        self.assertEqual(t4.b_starts_1, (37083, 53909, 70735))
        self.assertEqual(t4.b_starts_2, (37098, 53949, 70800))
        self.assertEqual(t4.b_diffs, (15, 40, 65))

        # Exact E_0 - 1 boundary mul (+67c vs 37,083) & exact E_0 - 1 boundary SYS_IPC_SEND_MAC (37,645 = +562c on 175c MAC path!)
        self.assertEqual(by_name["max-mul-straddle"].b_starts_2[0], 37150)
        self.assertEqual(by_name["max-mul-straddle"].b_diffs[0], 67)
        self.assertEqual(by_name["ecall-mac-straddle"].b_starts_2[0], 37645)
        self.assertEqual(by_name["ecall-mac-straddle"].b_diffs[0], 562)

        # Immediate SYS_EXIT (29,085 = -7,998c vs 37,083) & ebreak vs SYS_EXIT (+27c)
        self.assertEqual(by_name["early-exit-vs-loop"].b_starts_2[0], 29085)
        self.assertEqual(by_name["early-exit-vs-loop"].b_diffs[0], -7998)
        self.assertEqual(by_name["ebreak-vs-early-exit"].b_diffs[0], 27)

    def test_workload_b5_exit_turn5_satisfies_control3_all_three_b_turns(self) -> None:
        """Control #3: Workload B-(v) executes >= 1 carried-out U-mode insn in Turns 1, 3, AND 5 before SYS_EXIT."""
        sp = ctt.RunSpec(
            "b5-check",
            (rv64.encode("jal", rd=0, imm=0),),
            tuple(ctt.dom_b_workload("b5_exit_turn5")),
            max_cycles=150_000,
            target_turns=6,
        )
        res = ctt.run_one_python(self.rom_words, sp, self.consts, fast=True)
        b_turns = res.b_turns()
        self.assertEqual(len(b_turns), 3)
        for j, bt in enumerate(b_turns):
            self.assertGreaterEqual(bt.u_insns, 1, f"B-(v) failed Control #3 on B turn {j}")
        # Turn 5 should execute fewer instructions than Turns 1 & 3 because it calls SYS_EXIT mid-Turn 5!
        self.assertLess(b_turns[2].u_insns, b_turns[0].u_insns)

    def test_dual_metric2_python_fast_vs_nofast_sha256_parity(self) -> None:
        """`fast=True` and `fast=False` produce bit-for-bit identical Dual Metric #2 SHA-256 digests and T5 counters."""
        sp = ctt.RunSpec(
            "sha-parity",
            (rv64.encode("mul", rd=1, rs1=1, rs2=1), rv64.encode("jal", rd=0, imm=-4)),
            tuple(ctt.dom_b_workload("b2_mul_mem")),
            max_cycles=45_000,
            target_turns=0,
        )
        r_fast = ctt.run_one_python(self.rom_words, sp, self.consts, fast=True, slot_c0=28670, slot_period=8413, stop_tick=45000)
        r_slow = ctt.run_one_python(self.rom_words, sp, self.consts, fast=False, slot_c0=28670, slot_period=8413, stop_tick=45000)
        self.assertEqual(r_fast.turns, r_slow.turns)
        self.assertEqual(r_fast.bslots, r_slow.bslots)
        self.assertEqual(r_fast.wait_cycles, r_slow.wait_cycles)
        self.assertEqual(r_fast.kernel_post, r_slow.kernel_post)
        self.assertEqual(r_fast.user_post, r_slow.user_post)
        self.assertNotEqual(r_fast.bslots[0].active_sha256, "-")
        self.assertNotEqual(r_fast.bslots[0].slot_sha256, "-")


class TestPlan020da37GeneratorComparatorsT1cAndWatch(unittest.TestCase):
    """Exact pre-registration checks for `020da373e7dc64d87b5b7bce4fb9ce968bccd761`."""

    def test_generator_exact_1000_stratification_850_matched_and_100_slice(self) -> None:
        self.assertEqual(ctt.PLAN_COMMIT, "020da373e7dc64d87b5b7bce4fb9ce968bccd761")
        p1000 = ctt.generate_random_pairs(seed=ctt.DEFAULT_SEED, count=1000)
        p100 = ctt.generate_random_pairs(seed=ctt.DEFAULT_SEED, count=100)
        self.assertEqual(len(p1000), 1000)
        self.assertEqual(p1000[:100], p100)

        cls_counts = collections.Counter(p.class_id for p in p1000)
        self.assertEqual(dict(cls_counts), {1: 150, 2: 150, 3: 150, 4: 150, 5: 100, 6: 100, 7: 100, 8: 100})
        mb_by_cls = collections.Counter(p.class_id for p in p1000 if p.mailbox_matched)
        self.assertEqual(dict(mb_by_cls), {1: 150, 2: 150, 3: 150, 4: 50, 5: 100, 6: 100, 7: 100, 8: 50})
        self.assertEqual(sum(mb_by_cls.values()), 850)

        # Stratified 100-pair slice (0..99)
        cls100 = collections.Counter(p.class_id for p in p100)
        self.assertEqual(dict(cls100), {1: 15, 2: 15, 3: 15, 4: 15, 5: 10, 6: 10, 7: 10, 8: 10})
        self.assertEqual(sum(1 for p in p100 if p.mailbox_matched), 85)

        # Exact Domain B rotation (200 each in 1,000; 20 each in 100)
        self.assertEqual(dict(collections.Counter(p.b_kind for p in p1000)), {k: 200 for k in ctt.DOM_B_WORKLOADS})
        self.assertEqual(dict(collections.Counter(p.b_kind for p in p100)), {k: 20 for k in ctt.DOM_B_WORKLOADS})

        # Class 8 has randomized non-zero initial GPRs and randomized non-zero irq_ext streams
        c8 = [p for p in p1000 if p.class_id == 8]
        self.assertTrue(all(any(p.init_regs_1[1:]) and any(p.init_regs_2[1:]) for p in c8))
        self.assertTrue(all(p.init_regs_1[0] == 0 and p.init_regs_2[0] == 0 for p in c8))
        self.assertTrue(all(p.ext_1 != (0, 0) and p.ext_2 != (0, 0) for p in c8))

        # Determinism of SHA-256 receipt
        self.assertEqual(ctt.pairs_sha256(p100), ctt.pairs_sha256(p1000[:100]))

    def test_dual_metric1_metric2_and_controls_strict_acceptance(self) -> None:
        # Control #2: synthetic +1-cycle drift MUST fail loudly!
        c2_ok, c2_delta = ctt.verify_synthetic_1cycle_drift_control()
        self.assertTrue(c2_ok)
        self.assertEqual(c2_delta, 1)

        c0, s = ctt.FT_C0, ctt.FT_TURN_LEN
        p_matched = ctt.PairSpec(0, "p-match", 5, "c5_early_exit", "c5_early_exit", True, (0x6F,), (0x6F,), (0x6F,), "b5_exit_turn5")
        # Side 1: A exits in Turn 0 (only Turn 0 observed for A); Side 2: A runs Turns 0, 2, 4; B runs 1, 3, 5 on both!
        turns_1 = (
            ctt.TurnEvent("A", c0, 0x2000, 0, 2),
            ctt.TurnEvent("B", c0 + s, 0x4000, 5000, 100),
            ctt.TurnEvent("B", c0 + 3 * s, 0x4000, 15000, 100),
            ctt.TurnEvent("B", c0 + 5 * s, 0x4000, 25000, 60),
        )
        turns_2 = (
            ctt.TurnEvent("A", c0, 0x2000, 0, 800),
            ctt.TurnEvent("B", c0 + s, 0x4000, 1000, 100),
            ctt.TurnEvent("A", c0 + 2 * s, 0x2000, 2000, 800),
            ctt.TurnEvent("B", c0 + 3 * s, 0x4000, 3000, 100),
            ctt.TurnEvent("A", c0 + 4 * s, 0x2000, 4000, 800),
            ctt.TurnEvent("B", c0 + 5 * s, 0x4000, 5000, 60),
        )
        good_slots = tuple(
            ctt.BSlotResult(k, "00" * 8 + "ff" * 8, c0 + k * s + 8192, 60, "aa" * 32, "bb" * 32)
            for k in (1, 3, 5)
        )
        r1 = ctt.RunResult("r1", "halt", c0 + 6 * s, c0, 25000, 25000, 2000, 2000, 20000, 5, 3, b"", turns_1, good_slots)
        r2 = ctt.RunResult("r2", "turns", c0 + 6 * s, c0, 5000, 5000, 2000, 2000, 50000, 6, 5, b"", turns_2, good_slots)
        ok_cmp = ctt.compare_pair(
            p_matched, r1, r2, expected_c0=c0, expected_period=s, require_all_3_b_turns=True, check_metric2=True
        )
        self.assertTrue(ok_cmp.ok_fixed_turn, (ok_cmp.metric1_errors, ok_cmp.metric2_errors))

        # Hard FAIL on mailbox mismatch for a pre-tagged `mailbox_matched = True` pair!
        bad_mb_slots = (
            ctt.BSlotResult(1, "11" * 16, c0 + s + 8192, 60, "aa" * 32, "bb" * 32),
            good_slots[1],
            good_slots[2],
        )
        r2_bad_mb = ctt.RunResult("r2", "turns", c0 + 6 * s, c0, 5000, 5000, 2000, 2000, 50000, 6, 5, b"", turns_2, bad_mb_slots)
        cmp_mb = ctt.compare_pair(
            p_matched, r1, r2_bad_mb, expected_c0=c0, expected_period=s, require_all_3_b_turns=True, check_metric2=True
        )
        self.assertFalse(cmp_mb.ok_fixed_turn)
        self.assertTrue(any("HARD FAIL mailbox mismatch" in e for e in cmp_mb.metric2_errors))

        # Hard FAIL on full-slot UART/CTX_B digest mismatch (e.g. non-silent Branch D `"OK\n"` leak in Turn 5!)
        bad_slot5 = (
            good_slots[0],
            good_slots[1],
            ctt.BSlotResult(5, "00" * 8 + "ff" * 8, c0 + 5 * s + 8192, 60, "aa" * 32, "cc" * 32),
        )
        r2_bad_s5 = ctt.RunResult("r2", "turns", c0 + 6 * s, c0, 5000, 5000, 2000, 2000, 50000, 6, 5, b"", turns_2, bad_slot5)
        cmp_s5 = ctt.compare_pair(
            p_matched, r1, r2_bad_s5, expected_c0=c0, expected_period=s, require_all_3_b_turns=True, check_metric2=True
        )
        self.assertFalse(cmp_s5.ok_fixed_turn)
        self.assertTrue(any("full-slot" in e for e in cmp_s5.metric2_errors))

        # Hard FAIL if Domain B Turn 5 is missing (`None` -> FAIL!)
        r1_missing_b5 = ctt.RunResult("r1", "halt", c0 + 5 * s, c0, 15000, 15000, 2000, 2000, 20000, 4, 2, b"", turns_1[:3], good_slots)
        cmp_miss = ctt.compare_pair(
            p_matched, r1_missing_b5, r2, expected_c0=c0, expected_period=s, require_all_3_b_turns=True, check_metric2=True
        )
        self.assertFalse(cmp_miss.ok_fixed_turn)
        self.assertFalse(cmp_miss.b_progress_ok)

    def test_t1c_m1_m2_m3_m4_patchers_and_m3_discriminability(self) -> None:
        # Synthetic fixed-turn ROM snippet containing all 4 architectural landmarks from `020da37` §4.2:
        #   - `lui t2, 3; addi t2, t2, -2048` (`FT_TURN_LEN = 10,240`)
        #   - Branch B: `ld t1, s0, 0x0A0; add t1, t1, t2` (`W_target += S`)
        #   - `arm_wfi_and_enter`: turn-padding `wfi`
        #   - Branch D: permanent halt `wfi`
        synth = [
            rv64.encode("lui", rd=7, imm=3 << 12),          # 0: t2 = 12288
            rv64.encode("addi", rd=7, rs1=7, imm=-2048),    # 1: t2 = 10240 (= FT_TURN_LEN)
            rv64.encode("ld", rd=6, rs1=8, imm=0x0A0),      # 2: t1 = FT_NEXT_WAKE
            rv64.encode("add", rd=6, rs1=6, rs2=7),         # 3: t1 += S (Branch B idle-turn retention)
            rv64.encode("wfi"),                             # 4: turn-padding wfi
            rv64.encode("mret"),                            # 5
            rv64.encode("wfi"),                             # 6: permanent halt wfi
        ]
        m1 = ctt.mutate_fixed_turn_rom(synth, "M1")
        self.assertEqual(rv64.decode(m1[2]).name, "jal")
        self.assertEqual(len(m1), len(synth) + 4)
        self.assertEqual(rv64.decode(m1[-2]).imm, ctt.FT_M1_REL_OFFSET)  # 1,910

        m2 = ctt.mutate_fixed_turn_rom(synth, "M2")
        self.assertEqual(m2[4], rv64.encode("addi", rd=0, rs1=0, imm=0))
        self.assertEqual(m2[6], rv64.encode("wfi"))

        m3 = ctt.mutate_fixed_turn_rom(synth, "M3")
        self.assertEqual(rv64.decode(m3[0]).imm + rv64.decode(m3[1]).imm, ctt.FT_M3_TURN_LEN)  # 8,892

        m4 = ctt.mutate_fixed_turn_rom(synth, "M4")
        self.assertEqual(m4[3], rv64.encode("addi", rd=0, rs1=0, imm=0))

        # Verify M3 discriminability rule: MUST pass on C1/C2/C7 (Δ=0) AND fail on C4 (Δ>0)
        def mk_cmp(cls_id: int, diff: int) -> ctt.PairComparison:
            return ctt.PairComparison(0, f"c{cls_id}", cls_id, True, "b1", 32768, 32768, (41660,), (41660 + diff,), (32768,), (32768,), (diff,), abs(diff), False, True, (), ())

        ok_m3, _ = ctt.evaluate_t1c_result("M3", [mk_cmp(1, 0), mk_cmp(2, 0), mk_cmp(7, 0), mk_cmp(4, 280)])
        self.assertTrue(ok_m3)
        bad_m3_too_tight, _ = ctt.evaluate_t1c_result("M3", [mk_cmp(1, 0), mk_cmp(2, 15), mk_cmp(7, 0), mk_cmp(4, 280)])
        self.assertFalse(bad_m3_too_tight)
        bad_m3_no_c4, _ = ctt.evaluate_t1c_result("M3", [mk_cmp(1, 0), mk_cmp(2, 0), mk_cmp(7, 0), mk_cmp(4, 0)])
        self.assertFalse(bad_m3_no_c4)

    def test_batch_format_tb_parser_and_rtl_signal_names(self) -> None:
        regs = (0,) + tuple(0x100 + i for i in range(1, 32))
        spec = ctt.RunSpec("case-0", (0x0000_006F,), (0x0000_006F,), 96_208, 0, init_regs=regs, ext_up=40, ext_down=160)
        consts = {"satp_domA": ctt.SATP_DOMA, "satp_domB": ctt.SATP_DOMB, "rr_switch_count_addr": ctt.RR_SWITCH_COUNT_ADDR}
        txt = ctt.format_batch_text([0x0000_0013, 0x1050_0073], [spec], consts, slot_c0=ctt.FT_C0, slot_period=ctt.FT_TURN_LEN, stop_tick=ctt.FT_T6)
        self.assertIn("const slot_c0 32768", txt)
        self.assertIn("const slot_period 10240", txt)
        self.assertIn("const stop_tick 94208", txt)
        self.assertIn("# ext 40 160", txt)
        self.assertIn("regs 0000000000000101 ", txt)

        sample_out = (
            "# turn timing 2 core64-clint\n"
            "result case-0 end=turns total_cycles=94208 boot_tick=32768 wait_cycles=14000 wait_post=10000 "
            "kernel_cycles=30000 kernel_post=2000 user_post=49440 mti_irqs=6 switch_count=5 uart=4d41435f "
            "turns=A:32768:2000:4000:800,B:43008:4000:5000:750 "
            f"bslots=1:{'00'*16}:51200:750:{'aa'*32}:{'bb'*32}\n"
        )
        parsed = ctt.parse_tb_output(sample_out)["case-0"]
        self.assertEqual(parsed.boot_tick, 32768)
        self.assertEqual(parsed.post_boot_cycles, 61440)
        self.assertAlmostEqual(parsed.wait_share_post_boot, 10000 / 61440)
        self.assertAlmostEqual(parsed.overhead_share_post_boot, 12000 / 61440)
        self.assertEqual(parsed.turns[1].u_insns, 750)
        self.assertEqual(parsed.bslots[0].t_end, 51200)
        self.assertEqual(parsed.bslots[0].active_sha256, "aa" * 32)

        tb_text = ctt.TB_CPP.read_text(encoding="utf-8")
        rtl_text = ctt.RTL.read_text(encoding="utf-8")
        for port in ("phase_o", "begins_o", "pc_o", "cause_o", "tick_o", "uart_valid", "uart_byte", "irq_take_o", "irq_wake_o", "irq_code_o"):
            self.assertIn(f"top->{port}", tb_text)
            self.assertIn(port, rtl_text)
        for internal in ("bank0", "bank7", "regs", "priv", "satp", "mie", "mscratch", "store", "addr", "last"):
            self.assertIn(f"pp_rv64im_clint_core__DOT__{internal}", tb_text)

    def test_watch_lines_valid_with_default_plan_commit_020da37(self) -> None:
        for engine, kernel, expected_tool, expected_series in (
            ("python", "old", "Python core64_clint_sim", "old_kernel"),
            ("verilator", "new", "Verilator", "new_kernel"),
        ):
            self.assertEqual(ctt.watch_tool_name(engine), expected_tool)
            self.assertEqual(ctt.watch_series_key(kernel), expected_series)
            buf = io.StringIO()
            now = [1_798_900_000.0]
            w = ctt.make_watch("turn-test-02", out=buf, clock=lambda: now[0])
            base_num = {"kernel": kernel, "tool": expected_tool}
            self.assertTrue(w.tick(f"{kernel} kernel", 1, 20, num={**base_num, "pairs_done": 1, "max_diff_cycles": 15}))
            now[0] += 30.0
            self.assertTrue(
                w.state(
                    f"{kernel} kernel",
                    20,
                    20,
                    num={**base_num, "pairs_done": 20, "max_diff_cycles": 562, "nonzero_pairs": 19},
                    series={expected_series: [[1, 0, 15], [2, 0, 562]]},
                    now=True,
                )
            )
            self.assertTrue(
                w.end("done", part=f"{kernel} kernel", done=20, of=20, num={**base_num, "pairs_done": 20, "max_diff_cycles": 562})
            )
            lines = [ln for ln in buf.getvalue().splitlines() if ln.strip()]
            self.assertEqual(len(lines), 3)
            for ln in lines:
                parsed = ctt.parse_watch_line(ln)
                self.assertIsNotNone(parsed, f"watch_line.parse rejected: {ln}")
                job, kind, payload = parsed
                self.assertEqual(job, "turn")
                self.assertEqual(payload["plan"], ctt.PLAN_COMMIT)
                self.assertEqual(payload["num"]["kernel"], kernel)
                self.assertEqual(payload["num"]["tool"], expected_tool)
                if kind == "state":
                    self.assertIn(expected_series, payload["series"])

    def test_cross_check_results_detects_single_cycle_and_hash_diffs(self) -> None:
        t0 = (ctt.TurnEvent("A", 32768, 0x2000, 0, 100), ctt.TurnEvent("B", 43008, 0x4000, 1000, 200))
        s0 = (ctt.BSlotResult(1, "00" * 16, 51200, 200, "aa" * 32, "bb" * 32),)
        r_ok = ctt.RunResult("r0", "turns", 94208, 32768, 12000, 8000, 30000, 2000, 51440, 6, 5, b"MAC_", t0, s0)
        self.assertEqual(ctt.cross_check_results({"r0": r_ok}, {"r0": r_ok}), [])

        # +1 cycle shift in turn start
        r_turn = ctt.RunResult("r0", "turns", 94208, 32768, 12000, 8000, 30000, 2000, 51440, 6, 5, b"MAC_", (t0[0], ctt.TurnEvent("B", 43009, 0x4000, 1000, 200)), s0)
        self.assertTrue(any("turns mismatch" in d for d in ctt.cross_check_results({"r0": r_ok}, {"r0": r_turn})))

        # +1 cycle shift in t_end or 1-bit SHA-256 diff in bslots
        r_tend = ctt.RunResult("r0", "turns", 94208, 32768, 12000, 8000, 30000, 2000, 51440, 6, 5, b"MAC_", t0, (ctt.BSlotResult(1, "00" * 16, 51201, 200, "aa" * 32, "bb" * 32),))
        self.assertTrue(any("bslots mismatch" in d for d in ctt.cross_check_results({"r0": r_ok}, {"r0": r_tend})))

        r_hash = ctt.RunResult("r0", "turns", 94208, 32768, 12000, 8000, 30000, 2000, 51440, 6, 5, b"MAC_", t0, (ctt.BSlotResult(1, "00" * 16, 51200, 200, "ab" * 32, "bb" * 32),))
        self.assertTrue(any("bslots mismatch" in d for d in ctt.cross_check_results({"r0": r_ok}, {"r0": r_hash})))


if __name__ == "__main__":
    unittest.main()
