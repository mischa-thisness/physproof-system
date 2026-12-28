#!/usr/bin/env python3
"""Compares the Verilog of `PhysProofSoC.Core64Clint` with the model `PhysProofISA.Stage3Clint.stepClint` (wrapping `stepIrq` + CLINT), step by step.

    python3 silicon/scripts/core_clint_lockstep.py [--seed N] [--programs N]   random programs and the fixed ones
    python3 silicon/scripts/core_clint_lockstep.py --file PROGRAMS             programs in the format of `text` below
    python3 silicon/scripts/core_clint_lockstep.py --faults                    does the test find all 34 known faults in the Verilog?

The Verilog runs first under Verilator. Its testbench drives `irq_ext` and writes down `ext_o` and its own cycle count at the start of
every step. `lockstep_trace lean-clint` then runs `stepClint` with those exact samples, and every step must agree on
PC, mode, GPRs, DRAM, CSRs (`mie`, `mip_soft`), CLINT registers (`msip`, `mtimecmp`, `offset`), traps, UART, and counters.
Needs `lake` and `verilator`.
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import os
import random
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

import core_lockstep as base
from core_lockstep import BIN, DRAM, REPO, SILICON, generate, rv64
from generate import L0, L1, L2, PRIV_S, PRIV_U, S_CODE, U_CODE, Builder, Program

RTL = SILICON / "rtl" / "pp_rv64im_clint_core.v"
OUT = REPO / "build" / "check" / "core64clint"
MIE, MIP, MSTATUS, MTVEC = (rv64.CSRS[name] for name in ("mie", "mip", "mstatus", "mtvec"))
MSIP_ADDR = 0x0200_0000
MTIMECMP_ADDR = 0x0200_4000
MTIME_ADDR = 0x0200_BFF8
ALL, SOFT = 0xAAA, 0x222
ENABLE = 8  # mstatus.MIE
MASK64 = (1 << 64) - 1

# (name, exact substring in pp_rv64im_clint_core.v, mutated substring).
# 34 surgical planted faults covering CLINT logic, bus widths, alignment, PMP, tick_held, and IRQ core logic.
FAULTS: list[tuple[str, str, str]] = [
    # CLINT timer comparison & mtime
    ("mtip strict > instead of >=", "assign clint_mtip = (~(clint_mtime < mtimecmp));", "assign clint_mtip = (mtimecmp < clint_mtime);"),
    ("mtip inverted (< instead of >=)", "assign clint_mtip = (~(clint_mtime < mtimecmp));", "assign clint_mtip = (clint_mtime < mtimecmp);"),
    ("mtime ignores offset", "assign clint_mtime = (tick + offset);", "assign clint_mtime = tick;"),
    ("mtime ignores tick", "assign clint_mtime = (tick + offset);", "assign clint_mtime = offset;"),
    # Interrupt line wiring
    ("lines drops msip (software IRQ)", "assign lines = {{ext, clint_mtip}, msip};", "assign lines = {{ext, clint_mtip}, 1'h0};"),
    ("lines drops mtip (timer IRQ)", "assign lines = {{ext, clint_mtip}, msip};", "assign lines = {{ext, 1'h0}, msip};"),
    ("lines drops ext (external IRQ)", "assign lines = {{ext, clint_mtip}, msip};", "assign lines = {{1'h0, clint_mtip}, msip};"),
    ("lines swaps mtip and msip", "assign lines = {{ext, clint_mtip}, msip};", "assign lines = {{ext, msip}, clint_mtip};"),
    # Address & width decoding
    ("msip accepts 8-byte access", "assign clint_at_msip = ((addr == 64'h0000000002000000) & (size == 3'h3));", "assign clint_at_msip = (addr == 64'h0000000002000000);"),
    ("mtimecmp ignores alignment", "assign clint_at_cmp = ((addr[63:3] == 61'h0000000000400800) & (aligned & size[1]));", "assign clint_at_cmp = ((addr[63:3] == 61'h0000000000400800) & size[1]);"),
    ("mtimecmp accepts 1/2-byte access", "assign clint_at_cmp = ((addr[63:3] == 61'h0000000000400800) & (aligned & size[1]));", "assign clint_at_cmp = ((addr[63:3] == 61'h0000000000400800) & aligned);"),
    ("mtime ignores alignment", "assign clint_at_time = ((addr[63:3] == 61'h00000000004017ff) & (aligned & size[1]));", "assign clint_at_time = ((addr[63:3] == 61'h00000000004017ff) & size[1]);"),
    ("mtime accepts 1/2-byte access", "assign clint_at_time = ((addr[63:3] == 61'h00000000004017ff) & (aligned & size[1]));", "assign clint_at_time = ((addr[63:3] == 61'h00000000004017ff) & aligned);"),
    # PMP/permission & phase gating
    ("CLINT ignores PMP/translation permission", "(permitted & (clint_at_msip | (clint_at_cmp | clint_at_time)))", "(clint_at_msip | (clint_at_cmp | clint_at_time))"),
    ("CLINT fires on non-load/store in exec", "assign clint_dev = ((in_exec & (is_load | is_store))", "assign clint_dev = (in_exec"),
    # Read data & halfword/sign-extension logic
    ("mtime load reads live tick instead of tick_held", "(tick_held + offset)", "(tick + offset)"),
    ("32-bit word swaps high and low halves", "assign clint_word = (addr[2] ? clint_old[63:32] : clint_old[31:0]);", "assign clint_word = (addr[2] ? clint_old[31:0] : clint_old[63:32]);"),
    ("lwu sign-extends instead of zero-extending", "(f3[2] ? {32'd0, clint_word} : {{32{clint_word[31]}}, clint_word})", "{{32{clint_word[31]}}, clint_word}"),
    ("lw zero-extends instead of sign-extending", "(f3[2] ? {32'd0, clint_word} : {{32{clint_word[31]}}, clint_word})", "{32'd0, clint_word}"),
    ("ld truncates CLINT read to 32-bit word", "assign clint_loaded = (size[2] ? clint_old :", "assign clint_loaded = (1'b0 ? clint_old :"),
    # Write data & partial-store logic
    ("32-bit store clears untouched half", "{b[31:0], clint_old[31:0]} : {clint_old[63:32], b[31:0]}", "{b[31:0], 32'd0} : {32'd0, b[31:0]}"),
    ("32-bit store updates wrong half", "(addr[2] ? {b[31:0], clint_old[31:0]} : {clint_old[63:32], b[31:0]})", "(addr[2] ? {clint_old[63:32], b[31:0]} : {b[31:0], clint_old[31:0]})"),
    ("CLINT load writes registers (put = dev)", "assign clint_put = (clint_dev & is_store);", "assign clint_put = clint_dev;"),
    # Sequential CLINT register updates & reset
    ("tick frozen (no increment)", "tick <= (tick + 64'h0000000000000001);", "tick <= tick;"),
    ("tick_held tracks tick every cycle", "tick_held <= (begins ? tick : tick_held);", "tick_held <= tick;"),
    ("mtimecmp reset is 0 instead of all ones", "mtimecmp <= 64'hffffffffffffffff;", "mtimecmp <= 64'h0000000000000000;"),
    ("offset write uses live tick not tick_held", "(clint_new - tick_held)", "(clint_new - tick)"),
    ("msip write ignores at_msip", "msip <= ((clint_put & clint_at_msip) ? b[0] : msip);", "msip <= (clint_put ? b[0] : msip);"),
    ("CLINT load writes x0", "((clint_dev & is_load) & (~(rd == 5'h00)))", "(clint_dev & is_load)"),
    ("CLINT access does not advance pc", "pc <= (clint_dev ? pc4 :", "pc <= (clint_dev ? pc :"),
    # Underlying IRQ core faults
    ("MIE ignored in M-mode", "assign irq_on = ((~(priv == 2'h3)) | mstatus[3]);", "assign irq_on = 1'b1;"),
    ("wake-up requires MIE", "assign irq_wake = ((phase == 4'h5) & irq_some);", "assign irq_wake = ((phase == 4'h5) & (irq_on & irq_some));"),
    ("software IRQ priority swapped with timer", "(irq_pend[3] ? 4'h3 : (irq_pend[7] ? 4'h7 :", "(irq_pend[7] ? 4'h7 : (irq_pend[3] ? 4'h3 :"),
    ("mepc saves pc+4 on interrupt", "mepc <= (irq_take ? pc :", "mepc <= (irq_take ? (pc + 64'd4) :"),
]


@dataclass
class Case:
    program: Program
    ext_up: int = 0
    ext_down: int = 0

    def text(self) -> str:
        first, _, rest = self.program.text().partition("\n")
        return f"{first}\n# ext {self.ext_up} {self.ext_down}\n{rest}"


EXT_PROFILES = [(0, 0), (12, 120), (40, 160), (200, 200), (80, 40)]


# --- helpers for directed & random programs -----------------------------------------------------------------------------------

TRAPS = DRAM + 0x1000
BODY = TRAPS + 0x40
CAUSE, T0, T1, T2, T3 = 20, 21, 22, 23, 24


def clint_handler(b: Builder, ahead: int = 120, clear_msip: bool = True, mask_ext: bool = True) -> None:
    """Vectored table at TRAPS jumping to BODY; handles timer, software, external IRQs and exceptions."""
    csr = rv64.CSRS
    for _ in range(16):
        b.i("jal", imm=BODY - b.pc)
    b.i("csrrs", rd=CAUSE, csr=csr["mcause"])
    b.i("blt", rs1=CAUSE, imm=8)
    b.i("jal", imm=generate.HANDLER - b.pc)
    # Interrupt: advance mtimecmp = mtime + ahead, optionally clear msip, optionally mask MEIE if external
    b.li(T0, MTIMECMP_ADDR)
    b.li(T1, MTIME_ADDR)
    b.i("ld", rd=T2, rs1=T1)
    b.i("addi", rd=T2, rs1=T2, imm=ahead)
    b.i("sd", rs1=T0, rs2=T2)
    if clear_msip:
        b.li(T0, MSIP_ADDR)
        b.i("sw", rs1=T0, rs2=0)
    if mask_ext:
        b.i("addi", rd=T3, imm=11)
        b.i("andi", rd=T2, rs1=CAUSE, imm=15)
        b.i("bne", rs1=T2, rs2=T3, imm=12)
        b.li(T2, 0x800)
        b.i("csrrc", rs1=T2, csr=MIE)
    b.i("addi", rd=26, rs1=26, imm=1)  # interrupt counter in x26
    b.i("mret")


def prepare(low: int = 0, enabled: int = 0x888, ahead: int = 120, clear_msip: bool = True) -> Builder:
    b = Builder()
    b.at(TRAPS, lambda: clint_handler(b, ahead=ahead, clear_msip=clear_msip))
    b.csrw("mtvec", TRAPS + low)
    b.csrw("mie", enabled)
    return b


def allow_dram_and_clint(b: Builder, clint_perm: int = 0x1B) -> None:
    """PMP0: DRAM 64 KB RWX; PMP1: CLINT 64 KB with `clint_perm` (default NAPOT RW)."""
    b.csrw("pmpaddr0", (DRAM >> 2) + 0x1FFF)
    b.csrw("pmpaddr1", (MSIP_ADDR >> 2) + 0x1FFF)
    b.csrw("pmpcfg0", 0x1F | (clint_perm << 8))


def map_dram_and_clint(b: Builder, user: bool) -> None:
    """Sv39 3-level tables mapping DRAM and CLINT identity-mapped, with U bit per `user`."""
    flags = generate.V | generate.R | generate.W | generate.X | generate.A | generate.D | (generate.U if user else 0)
    # 1 GB gigapage at VPN2=0 (covers 0x0200_0000 CLINT!) and VPN2=2 (covers 0x8000_0000 DRAM)
    b.dword(L2 + 0, flags)
    b.dword(L2 + 8 * 2, (DRAM >> 2) | flags)
    b.csrw("satp", (8 << 60) | (L2 >> 12))


def fixed_cases() -> list[Case]:
    cases: list[Case] = []

    def add(b: Builder, name: str, steps: int, *exts: tuple[int, int]) -> None:
        prog = b.program(name, steps)
        for i, (up, down) in enumerate(exts):
            cases.append(Case(Program(f"{name}-{i}", steps, prog.words), up, down))

    # 1. Basic timer preemption + wfi wake + software IRQ from reset (checks mtimecmp reset = -1 too!)
    for low in (0, 1):
        b = prepare(low=low, enabled=0x888, ahead=400)
        b.li(5, MTIMECMP_ADDR)
        b.li(6, MTIME_ADDR)
        b.li(7, MSIP_ADDR)
        b.i("ld", rd=8, rs1=5)  # read reset mtimecmp (-1)
        b.i("ld", rd=0, rs1=5)  # read into x0 (must remain 0!)
        b.i("ld", rd=9, rs1=6)  # read mtime
        b.i("addi", rd=10, rs1=9, imm=120)
        b.i("sd", rs1=5, rs2=10)  # mtimecmp = mtime + 120
        b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)
        b.i("wfi")  # woken by timer IRQ
        b.i("addi", rd=11, imm=1)
        b.i("sw", rs1=7, rs2=11)  # raise MSIP
        b.i("addi", rd=12, rs1=12, imm=1)
        # wfi with MIE=0, woken by timer
        b.i("csrrci", rs1=ENABLE, csr=MSTATUS)
        b.i("ld", rd=9, rs1=6)
        b.i("addi", rd=10, rs1=9, imm=60)
        b.i("sd", rs1=5, rs2=10)
        b.i("wfi")  # must wake even with MIE=0!
        b.i("csrrs", rd=13, csr=MIP)
        b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)
        add(b, f"clint-demo-{low}", 300, (0, 0), (40, 160))

    # 2. Exact equality boundary mtime == mtimecmp & offset/tick_held semantics
    b = prepare(low=0, enabled=0x888, ahead=500)
    b.li(5, MTIMECMP_ADDR)
    b.li(6, MTIME_ADDR)
    b.li(8, 0x0123_4567_89AB_CDEF)
    b.i("sd", rs1=6, rs2=8)  # set mtime -> non-zero offset!
    b.i("ld", rd=9, rs1=6)  # read mtime back
    b.i("addi", rd=10, rs1=9, imm=40)
    b.i("sd", rs1=5, rs2=10)  # mtimecmp = mtime + 40
    # Busy loop polling MIP until mtime == mtimecmp (exact boundary!)
    b.i("addi", rd=11, imm=40)
    loop = b.pc
    b.i("csrrs", rd=12, csr=MIP)
    b.i("ld", rd=13, rs1=6)
    b.i("addi", rd=11, rs1=11, imm=-1)
    b.i("bne", rs1=11, imm=loop - b.pc)
    b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)
    # Also test wraparound near 2^64 - 1
    b.li(8, MASK64 - 20)
    b.i("sd", rs1=6, rs2=8)
    b.li(8, MASK64 - 5)
    b.i("sd", rs1=5, rs2=8)
    b.i("ld", rd=14, rs1=6)
    b.i("ld", rd=15, rs1=6)
    add(b, "clint-boundary-offset", 350, (0, 0))

    # 3. Partial 32-bit lw/lwu/sw on mtimecmp & mtime (sign bit 0x80000000 in both halves!)
    b = prepare(low=1, enabled=0x80, ahead=800)
    b.li(5, MTIMECMP_ADDR)
    b.li(6, MTIME_ADDR)
    b.li(7, MSIP_ADDR)
    b.li(8, 0x8000_1234_9ABC_DEF0)
    b.i("sd", rs1=5, rs2=8)
    b.i("lw", rd=9, rs1=5, imm=0)
    b.i("lwu", rd=10, rs1=5, imm=0)
    b.i("lw", rd=11, rs1=5, imm=4)
    b.i("lwu", rd=12, rs1=5, imm=4)
    b.li(13, 0x0000_0000_7654_3210)
    b.i("sw", rs1=5, rs2=13, imm=0)  # must preserve high half 0x8000_1234!
    b.i("ld", rd=14, rs1=5)
    b.li(13, 0xFFFF_FFFF_8765_4321)
    b.i("sw", rs1=5, rs2=13, imm=4)  # must preserve low half 0x7654_3210!
    b.i("ld", rd=15, rs1=5)
    # Same for mtime
    b.li(8, 0x8001_0000_8002_0000)
    b.i("sd", rs1=6, rs2=8)
    b.i("lw", rd=9, rs1=6, imm=0)
    b.i("lwu", rd=10, rs1=6, imm=0)
    b.i("lw", rd=11, rs1=6, imm=4)
    b.i("lwu", rd=12, rs1=6, imm=4)
    b.li(13, 0x1122_3344)
    b.i("sw", rs1=6, rs2=13, imm=0)
    b.i("ld", rd=14, rs1=6)
    b.li(13, 0x5566_7788)
    b.i("sw", rs1=6, rs2=13, imm=4)
    b.i("ld", rd=15, rs1=6)
    # msip 4-byte read/write
    b.li(13, 0xFFFF_FFFF)
    b.i("sw", rs1=7, rs2=13, imm=0)
    b.i("lw", rd=9, rs1=7, imm=0)
    b.i("lwu", rd=10, rs1=7, imm=0)
    b.i("sw", rs1=7, rs2=0, imm=0)
    b.i("lw", rd=11, rs1=7, imm=0)
    add(b, "clint-widths", 250, (0, 0))

    # 4. Illegal widths & misaligned accesses to CLINT (must trap!)
    b = prepare(low=0, enabled=0, ahead=500)
    b.li(5, MTIMECMP_ADDR)
    b.li(6, MTIME_ADDR)
    b.li(7, MSIP_ADDR)
    for base_r in (5, 6, 7):
        b.i("lb", rd=8, rs1=base_r, imm=0)
        b.i("lh", rd=8, rs1=base_r, imm=0)
        b.i("sb", rs1=base_r, rs2=8, imm=0)
        b.i("sh", rs1=base_r, rs2=8, imm=0)
        b.i("lw", rd=8, rs1=base_r, imm=2)
        b.i("sw", rs1=base_r, rs2=8, imm=2)
        b.i("ld", rd=8, rs1=base_r, imm=4)
        b.i("sd", rs1=base_r, rs2=8, imm=4)
    # 8-byte access to msip (must trap!)
    b.i("ld", rd=8, rs1=7, imm=0)
    b.i("sd", rs1=7, rs2=8, imm=0)
    # 4-byte access to msip+4 (outside msip, must trap!)
    b.i("lw", rd=8, rs1=7, imm=4)
    b.i("sw", rs1=7, rs2=8, imm=4)
    add(b, "clint-faults", 300, (0, 0))

    # 5. Timer preemption & CLINT access in U-mode and S-mode, with/without paging, with/without PMP permission
    for mode in (PRIV_U, PRIV_S):
        for paged in (False, True):
            for clint_perm in (0x1B, 0x19, 0x18):  # RW, R-only, none
                b = prepare(low=1, enabled=0x888, ahead=200)
                allow_dram_and_clint(b, clint_perm=clint_perm)
                if paged:
                    map_dram_and_clint(b, user=(mode == PRIV_U))
                b.li(5, MTIMECMP_ADDR)
                b.li(6, MTIME_ADDR)
                b.li(7, MSIP_ADDR)
                b.i("ld", rd=8, rs1=6)
                b.i("addi", rd=8, rs1=8, imm=80)
                b.i("sd", rs1=5, rs2=8)

                def user_body(b: Builder = b) -> None:
                    b.i("ld", rd=9, rs1=6)  # translated mtime read (multi-cycle walk -> tests tick_held!)
                    b.i("sd", rs1=5, rs2=9)  # may trap if clint_perm lacks W
                    b.i("lw", rd=10, rs1=7)
                    b.i("addi", rd=11, imm=25)
                    lp = b.pc
                    b.i("mul", rd=12, rs1=9, rs2=11)
                    b.i("addi", rd=11, rs1=11, imm=-1)
                    b.i("bne", rs1=11, imm=lp - b.pc)
                    b.i("ecall")

                entry = U_CODE if mode == PRIV_U else S_CODE
                b.at(entry, user_body)
                b.enter(mode, entry)
                add(b, f"clint-mode-{'US'[mode]}-{'pg' if paged else 'bare'}-{clint_perm:x}", 300, (0, 0), (30, 150))

    # 6. Priority order when ext + msip + mtip are ALL pending simultaneously!
    b = prepare(low=1, enabled=0x888, ahead=500, clear_msip=True)
    b.li(5, MTIMECMP_ADDR)
    b.li(6, MTIME_ADDR)
    b.li(7, MSIP_ADDR)
    b.i("sd", rs1=5, rs2=0)  # mtimecmp = 0 -> mtip = 1 immediately
    b.i("addi", rd=8, imm=1)
    b.i("sw", rs1=7, rs2=8)  # msip = 1 immediately
    b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)  # takes MEI (if ext=1), then MSI, then MTI in strict priority!
    for _ in range(10):
        b.i("addi", rd=9, rs1=9, imm=1)
    add(b, "clint-priority", 200, (0, 0), (1024, 0))

    # 7. Non-load/store ALU instructions with rs1 + imm = CLINT address and f3 in {3, 6, 7}
    b = prepare(low=0, enabled=0, ahead=500)
    b.li(5, MTIMECMP_ADDR)
    b.li(6, MTIME_ADDR)
    b.li(7, MSIP_ADDR)
    b.i("ori", rd=11, rs1=5, imm=0)
    b.i("sltiu", rd=12, rs1=6, imm=0)
    b.i("sltiu", rd=13, rs1=7, imm=0)
    b.i("andi", rd=14, rs1=5, imm=0)
    b.i("slti", rd=15, rs1=5, imm=0)
    add(b, "clint-non-ls", 80, (0, 0))

    return cases


# --- random programs ----------------------------------------------------------------------------------------------------------


def random_clint_case(seed: int, n: int) -> Case:
    rng = random.Random(f"clint-lockstep {seed} {n}")
    b = Builder()
    vectored = rng.random() < 0.5
    ahead = rng.choice([25, 60, 150, 300])
    clear_msip = rng.random() < 0.8
    b.at(TRAPS, lambda: clint_handler(b, ahead=ahead, clear_msip=clear_msip))
    b.csrw("mtvec", TRAPS + (1 if vectored else 0))
    b.csrw("mie", rng.choice([0x80, 0x88, 0x888, ALL, 0x222]))
    clint_perm = rng.choice([0x1B, 0x1B, 0x19, 0x18, 0x1F])
    allow_dram_and_clint(b, clint_perm=clint_perm)
    mode = rng.choice([3, 3, 1, 0])
    paged = mode != 3 and rng.random() < 0.6
    if paged:
        map_dram_and_clint(b, user=(mode == 0))
    # Setup pointer regs: x5=MSIP, x6=MTIMECMP, x7=MTIME, x8=DRAM data
    b.li(5, MSIP_ADDR)
    b.li(6, MTIMECMP_ADDR)
    b.li(7, MTIME_ADDR)
    b.li(8, DRAM + 0x4000)
    b.li(9, rng.choice([0, 40, 120, MASK64 - 30, rng.getrandbits(64)]))
    b.li(10, rng.choice([0, 1, 0x8000_0000, rng.getrandbits(64)]))
    if rng.random() < 0.6:
        b.i("ld", rd=11, rs1=7)
        b.i("addi", rd=11, rs1=11, imm=rng.choice([30, 80, 180]))
        b.i("sd", rs1=6, rs2=11)
    if mode == 3 and rng.random() < 0.7:
        b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)

    def emit_body() -> None:
        for _ in range(rng.randint(35, 70)):
            if b.pc >= (generate.HANDLER if mode == 3 else (U_CODE if mode == 0 else S_CODE) + 0x200) - 16:
                break
            op = rng.randrange(20)
            rd = rng.choice([0, *range(11, 20)])
            ptr = rng.choice([5, 6, 6, 7, 7, 8])
            imm = rng.choice([0, 0, 0, 4, 4, 2, 8, -4])
            if op < 5:
                b.i(rng.choice(["ld", "ld", "lw", "lw", "lwu", "lwu", "lb", "lh"]), rd=rd, rs1=ptr, imm=imm)
            elif op < 10:
                src = rng.choice([0, 9, 10, 11, 12, 13])
                b.i(rng.choice(["sd", "sd", "sw", "sw", "sb", "sh"]), rs1=ptr, rs2=src, imm=imm)
            elif op == 10:
                b.i("ld", rd=11, rs1=7)
                b.i("addi", rd=11, rs1=11, imm=rng.choice([20, 60, 150]))
                b.i("sd", rs1=6, rs2=11)
            elif op == 11:
                b.i(rng.choice(["csrrs", "csrrw", "csrrc"]), rd=rd, rs1=rng.choice([0, 9, 10]), csr=rng.choice([MIE, MIP]))
            elif op == 12:
                b.i(rng.choice(["csrrsi", "csrrci"]), rd=rd, rs1=ENABLE, csr=MSTATUS)
            elif op == 13:
                b.i("wfi")
            elif op < 16:
                b.i(rng.choice(["mul", "divu", "add", "sub", "xor"]), rd=rd, rs1=rng.choice(range(9, 18)), rs2=rng.choice(range(9, 18)))
            elif op == 16:
                b.i("addi", rd=rng.choice(range(9, 18)), rs1=rng.choice(range(9, 18)), imm=rng.choice([-16, 1, 7, 64]))
            elif op == 17:
                b.i("ecall")
            else:
                b.i("addi", rd=12, rs1=12, imm=1)

    if mode == 3:
        emit_body()
    else:
        entry = U_CODE if mode == 0 else S_CODE
        b.at(entry, emit_body)
        b.enter(mode, entry)

    up, down = rng.choice(EXT_PROFILES)
    return Case(b.program(f"clint-rand-{seed}-{n}", 220), up, down)


def random_cases(seed: int, count: int) -> list[Case]:
    return [random_clint_case(seed, n) for n in range(count)]


# --- running ------------------------------------------------------------------------------------------------------------------


def lean_programs() -> bool:
    """Builds the Lean programs. True if the committed Verilog matches `lake exe emit_core64_clint`."""
    OUT.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lake", "build", "lockstep_trace", "emit_core64_clint"], cwd=SILICON, check=True, stdout=subprocess.DEVNULL)
    if not RTL.is_file():
        return False
    return subprocess.run([str(BIN / "emit_core64_clint")], check=True, stdout=subprocess.PIPE).stdout == RTL.read_bytes()


def build(rtl: Path, name: str = "obj") -> Path:
    subprocess.run(
        [
            "verilator", "--cc", "--exe", "--build", "-O3", "--public-flat-rw", "-Wno-fatal", "-Wno-lint",
            "--top-module", "pp_rv64im_clint_core", "-Mdir", str(OUT / name), "-o", "core64clint",
            str(rtl), str(SILICON / "scripts" / "core_clint_tb.cpp"),
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    return OUT / name / "core64clint"


def run(core: Path, path: Path, seen: collections.Counter) -> tuple[int, list[str]]:
    mine = subprocess.run([str(core), str(path)], check=True, stdout=subprocess.PIPE, text=True).stdout
    samples, names = [], []
    for line in mine.splitlines():
        if line.startswith("program "):
            names.append(line.split()[1])
        elif line.startswith("samples "):
            samples.append(line.split(" ", 1)[1] if " " in line else "")
    smp_path = path.with_name(f"{path.stem}-{core.parent.name}.samples")
    smp_path.write_text("".join(f"{name} {payload}\n" for name, payload in zip(names, samples, strict=True)))
    model = subprocess.run([str(BIN / "lockstep_trace"), "lean-clint", str(path), str(smp_path)], check=True, stdout=subprocess.PIPE, text=True).stdout
    return compare(mine, model, seen)


def compare(core: str, model: str, seen: collections.Counter) -> tuple[int, list[str]]:
    steps, errors = 0, []
    for (name, mine, end), (other, theirs, _) in zip(base.traces(core), base.traces(model), strict=True):
        assert name == other
        sample_line = mine.pop()
        smps = sample_line.split(" ", 1)[1].split(",") if " " in sample_line else []
        seen["programs"] += 1
        for i, line in enumerate(mine):
            if i >= len(theirs) or base.fields(line) != base.fields(theirs[i]):
                smp = smps[i] if i < len(smps) else "-"
                errors.append(f"{name}, step {i}, sample {smp}:\n  core  {line}\n  model {theirs[i] if i < len(theirs) else '-'}")
                break
            steps += 1
            _, word, mode, *rest = line.split()
            new = dict(field.split("=", 1) for field in rest)
            seen[f"mode {mode}"] += 1
            if word in ("irq", "idle", "wake"):
                seen[word] += 1
                if word == "irq":
                    seen[f"cause {new['code']}"] += 1
            elif "trap" in new:
                seen["trap " + new["trap"].split(":")[0]] += 1
            if "msip" in new:
                seen["msip write"] += 1
            if "mtimecmp" in new:
                seen["mtimecmp write"] += 1
            if "offset" in new:
                seen["mtime write"] += 1
        else:
            if end == "stuck" or len(theirs) != len(mine):
                errors.append(f"{name}: end {end}, {len(mine)} and {len(theirs)} steps")
    return steps, errors


WANTED = {"cause 3", "cause 7", "cause 11", "idle", "wake", "msip write", "mtimecmp write", "mtime write", "mode 0", "mode 1", "mode 3"}


def write(cases: list[Case], name: str) -> list[Path]:
    parts = os.cpu_count() or 1
    paths = [OUT / f"{name}-{i}.txt" for i in range(parts)]
    for i, path in enumerate(paths):
        path.write_text("".join(case.text() for case in cases[i::parts]))
    return paths


def faults(seed: int) -> int:
    path = OUT / "faults.txt"
    path.write_text("".join(case.text() for case in fixed_cases() + random_cases(seed, 120)))
    source = RTL.read_text()

    def found(number: int) -> str:
        name, good, bad = FAULTS[number]
        count = source.count(good)
        assert count == 1, f"{name}: expected 1 match for {good!r}, found {count}"
        rtl = OUT / f"fault{number}.v"
        rtl.write_text(source.replace(good, bad, 1))
        errors = run(build(rtl, f"fault{number}"), path, collections.Counter())[1]
        return f"{len(errors)} programs differ, first {errors[0].split(':')[0]}" if errors else ""

    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        results = list(pool.map(found, range(len(FAULTS))))
    for (name, _, _), result in zip(FAULTS, results, strict=True):
        print(f"found: {name} ({result})" if result else f"MISSED: {name}")
    print(f"{sum(map(bool, results))} of {len(FAULTS)} faults found")
    return 0 if all(results) else 1


def run_part(core: Path, path: Path) -> tuple[int, list[str], collections.Counter]:
    seen: collections.Counter = collections.Counter()
    steps, errors = run(core, path, seen)
    return steps, errors, seen


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--programs", type=int, default=500)
    parser.add_argument("--file", type=Path)
    parser.add_argument("--faults", action="store_true")
    args = parser.parse_args()
    start = time.monotonic()
    if not lean_programs():
        print(f"FAIL: {RTL.relative_to(REPO)} is not what `lake exe emit_core64_clint` prints")
        return 1
    if args.faults:
        return faults(args.seed)
    paths = [args.file] if args.file else write(fixed_cases() + random_cases(args.seed, args.programs), f"programs-{args.seed}")
    core = build(RTL)
    with concurrent.futures.ProcessPoolExecutor() as pool:
        results = list(pool.map(run_part, [core] * len(paths), paths))
    steps, errors = sum(r[0] for r in results), [e for r in results for e in r[1]]
    seen = sum((r[2] for r in results), collections.Counter())
    for error in errors[:10]:
        print(error)
    if not args.file and WANTED - set(seen):
        errors.append(f"never happened: {sorted(WANTED - set(seen))}")
        print(errors[-1])
    print(f"{'FAIL' if errors else 'PASS'}: {seen['programs']} programs, {steps} equal steps, {len(errors)} differences, {time.monotonic() - start:.0f} s")
    print("interrupts: " + ", ".join(f"{seen[f'cause {c}']} with cause {c}" for c in (3, 7, 11)) + f", {seen['irq']} together")
    print("steps in modes U, S and M: " + ", ".join(str(seen[f"mode {m}"]) for m in (0, 1, 3)))
    print(f"CLINT writes: msip={seen['msip write']}, mtimecmp={seen['mtimecmp write']}, mtime={seen['mtime write']}; idle={seen['idle']}, wake={seen['wake']}")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
