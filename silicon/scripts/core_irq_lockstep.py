#!/usr/bin/env python3
"""Compares the Verilog of `PhysProofSoC.Core64Irq` with the model `PhysProofISA.Stage3Irq.stepIrq`, step by step.

    python3 silicon/scripts/core_irq_lockstep.py [--seed N] [--programs N]     random programs and the fixed ones
    python3 silicon/scripts/core_irq_lockstep.py --file PROGRAMS               programs in the format of `text` below
    python3 silicon/scripts/core_irq_lockstep.py --faults                      does the test find known faults in the Verilog?

`core_lockstep.py` does this for the processor without interrupts, and this test uses its random programs. The new part is time:
the interrupt lines change in any clock cycle, and the model gets their values once per step. So the Verilog runs first. Its
testbench changes the lines at random and writes down what the processor had in its register `lines` in the first cycle of each
step. The model then runs with these values, and every step has to be equal: the program counter, the mode, the registers, the
memory, the CSRs with `mie` and `mip`, and both counters. The steps are:

    an instruction or its exception     from `begins_o` to the next `begins_o`, or until the processor waits
    `irq`                               an interrupt is taken, one cycle
    `idle`                              the processor waits after `wfi`: every cycle is one step, and nothing may change
    `wake`                              the cycle in which it stops waiting

A program ends after its number of steps, or after 40 cycles of waiting in a row. What an interrupt does within an instruction is
thus covered by the lines' changes in all cycles; a real source of interrupts is not part of the test.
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

RTL = SILICON / "rtl" / "pp_rv64im_irq_core.v"
OUT = REPO / "build" / "check" / "core64irq"
CAUSES = (1, 3, 5, 7, 9, 11)
MIE, MIP, MSTATUS, MTVEC = (rv64.CSRS[name] for name in ("mie", "mip", "mstatus", "mtvec"))
ALL, SOFT = 0xAAA, 0x222  # the fields of `mie`, and those of `mip` that a program can change
ENABLE = 8  # `mstatus.MIE`
MASK64 = (1 << 64) - 1

# (name, text in the Verilog, wrong text). `irq_we` without `csr_writes` is not here: `csrrs` and `csrrc` with x0 would then write the
# old value again, which nobody can see.
FAULTS = [
    ("MIE ignored in M-mode", "assign irq_on = ((~(priv == 2'h3)) | mstatus[3]);", "assign irq_on = 1'b1;"),
    ("MIE needed in U- and S-mode too", "assign irq_on = ((~(priv == 2'h3)) | mstatus[3]);", "assign irq_on = mstatus[3];"),
    ("no interrupt in S-mode without MIE", "assign irq_on = ((~(priv == 2'h3)) |", "assign irq_on = ((priv == 2'h0) |"),
    ("interrupt in the second cycle of a fetch", "assign irq_take = (begins & (irq_on & irq_some));", "assign irq_take = ((phase == 4'h0) & (irq_on & irq_some));"),
    ("wake-up needs MIE", "assign irq_wake = ((phase == 4'h5) & irq_some);", "assign irq_wake = ((phase == 4'h5) & (irq_on & irq_some));"),
    ("wake-up by an interrupt that is not enabled", "assign irq_wake = ((phase == 4'h5) & irq_some);", "assign irq_wake = ((phase == 4'h5) & (~(mip == 64'h0)));"),
    ("software interrupt after the timer", "(irq_pend[3] ? 4'h3 : (irq_pend[7] ? 4'h7 :", "(irq_pend[7] ? 4'h7 : (irq_pend[3] ? 4'h3 :"),
    ("external interrupt after the software interrupt", "(irq_pend[11] ? 4'hb : (irq_pend[3] ? 4'h3 :", "(irq_pend[3] ? 4'h3 : (irq_pend[11] ? 4'hb :"),
    ("`mie` ignored", "assign irq_pend = (mip & mie);", "assign irq_pend = mip;"),
    ("vectored mode ignored", "(mtvec[0] ? {{58'h000000000000000, irq_code}, 2'h0} : 64'h0000000000000000)", "64'h0000000000000000"),
    ("vectored mode without a check of the mode", "(mtvec[0] ? {{58'h000000000000000, irq_code}, 2'h0} : 64'h0000000000000000)", "{{58'h000000000000000, irq_code}, 2'h0}"),
    ("return address after the interrupted instruction", "mepc <= (irq_take ? pc :", "mepc <= (irq_take ? (pc + 64'd4) :"),
    ("cause without the bit for interrupts", "mcause <= (irq_take ? {{1'h1, 59'h000000000000000}, irq_code}", "mcause <= (irq_take ? {{1'h0, 59'h000000000000000}, irq_code}"),
    ("`mtval` keeps its value", "mtval <= (irq_take ? 64'h0000000000000000 :", "mtval <= (irq_take ? mtval :"),
    ("handler in the mode of the program", "priv <= (irq_take ? 2'h3 :", "priv <= (irq_take ? priv :"),
    ("mode before the interrupt is lost", "mstatus <= (irq_take ? (((mstatus & 64'hffffffffffffe777) | ({62'd0, priv} << 4'hb))", "mstatus <= (irq_take ? (((mstatus & 64'hffffffffffffe777) | 64'd0)"),
    ("MIE stays on in the handler", "mstatus <= (irq_take ? (((mstatus & 64'hffffffffffffe777)", "mstatus <= (irq_take ? (((mstatus & 64'hffffffffffffe77f)"),
    ("first fetch of the handler without translation", "physical <= ((irq_take | irq_wake) ? 1'h0 :", "physical <= ((irq_take | irq_wake) ? 1'h1 :"),
    ("interrupt counted as a cycle", "mcycle <= (irq_take ? mcycle :", "mcycle <= (irq_take ? (mcycle + 64'd1) :"),
    ("interrupt counted as an instruction", "minstret <= (irq_take ? minstret :", "minstret <= (irq_take ? (minstret + 64'd1) :"),
    ("reserved bits of `mie`", "(irq_new & 64'h0000000000000aaa)", "irq_new"),
    ("a program sets the timer interrupt", "64'h0000000000000222)", "64'h00000000000002a2)"),
    ("`mip` as of the last cycle of the instruction", "held <= (begins ? lines : held)", "held <= lines"),
    ("lines straight from the pins", "assign mip_held = ", "assign mip_held_unused = 64'd0; assign mip_held = 64'd0 & "),
    ("access to `mip` reads `mie`", "assign irq_old = ((csr_no == 12'h304) ? mie : mip_held);", "assign irq_old = mie;"),
    ("bits set instead of cleared", "(irq_old & (~csr_src)) : (irq_old | csr_src)", "(irq_old | csr_src) : (irq_old & (~csr_src))"),
    ("x0 written to a CSR changes nothing", "assign irq_we = (irq_access & csr_writes);", "assign irq_we = (irq_access & (~(rs1 == 5'h00)));"),
    ("old value does not reach the register", "(irq_access ? irq_old : result)", "result"),
]  # fmt: skip


@dataclass
class Case:
    """A program, and how the interrupt lines change: each line in `mask` goes up with the probability up / 1024 in a cycle, and
    down with down / 1024."""

    program: Program
    mask: int = 7
    up: int = 0
    down: int = 0

    def text(self) -> str:
        first, _, rest = self.program.text().partition("\n")
        return f"{first}\n# lines {self.mask} {self.up} {self.down}\n{rest}"


PROFILES = [(1024, 0), (300, 300), (60, 200), (20, 60), (8, 100), (4, 12), (2, 2), (400, 20)]


# --- random programs ----------------------------------------------------------------------------------------------------------


def constant(reg: int, value: int) -> list[int]:
    """Two instructions for a value below 2^31."""
    low = (value & 0xFFF ^ 0x800) - 0x800
    return [rv64.encode("lui", rd=reg, imm=value - low), rv64.encode("addi", rd=reg, rs1=reg, imm=low)]


def access(name: str, csr: int, rd: int = 0, rs1: int = 0) -> int:
    return rv64.encode(name, rd=rd, rs1=rs1, csr=csr)


def interrupt_handler(kind: str) -> list[int]:
    """`mask` and `clear` switch off the interrupt that was taken, `return` does nothing, `skip` goes on after the instruction,
    `open` allows interrupts in the handler, so that the next one loses the return address of the first."""
    csr, x = rv64.CSRS, 28
    bit = [access("csrrw", csr["mscratch"], rs1=5), access("csrrs", csr["mcause"], rd=x), rv64.encode("addi", rd=5, imm=1), rv64.encode("sll", rd=5, rs1=5, rs2=x)]
    end = [access("csrrs", csr["mscratch"], rd=5), rv64.encode("mret")]
    return {
        "mask": [*bit, access("csrrc", MIE, rs1=5), *end],
        "clear": [*bit, access("csrrc", MIP, rs1=5), *end],
        "return": [rv64.encode("mret")],
        "skip": [access("csrrs", csr["mepc"], rd=x), rv64.encode("addi", rd=x, rs1=x, imm=4), access("csrrw", csr["mepc"], rs1=x), rv64.encode("mret")],
        "open": [*bit, access("csrrc", MIE, rs1=5), access("csrrsi", MSTATUS, rs1=ENABLE), rv64.encode("mul", rd=x, rs1=x, rs2=x), *end],
    }[kind]


def add_interrupts(program: Program, rng: random.Random, reg: int, area: int, old: int) -> None:
    """The program sets `mtvec` with `csrrw mtvec, reg`. Instead of this it now jumps to `area`, sets `mtvec` to a handler for
    interrupts in front of its `old` handler, allows some interrupts and goes on."""
    words = program.words
    place = next((a for a in sorted(words) if words[a] == access("csrrw", MTVEC, rs1=reg)), None)
    if place is None:
        return
    vectored = rng.random() < 0.6
    handler = interrupt_handler(rng.choice(["mask", "mask", "clear", "return", "return", "skip", "open"]))
    table, front, body = area + 0x80, area + 0xC0, area + 0xCC
    assert all(a not in words for a in range(area, area + 0x100, 4))
    jump = lambda a, to: words.__setitem__(a, rv64.encode("jal", imm=to - a))
    for slot in range(12):
        jump(table + 4 * slot, body if slot in CAUSES else old)
    words[front], words[front + 4] = access("csrrs", rv64.CSRS["mcause"], rd=28), rv64.encode("blt", rs1=28, imm=8)
    jump(front + 8, old)
    words |= {body + 4 * i: word for i, word in enumerate(handler)}
    target = table + 1 if vectored else front
    enabled = rng.choice([ALL, ALL, sum(1 << c for c in CAUSES if rng.random() < 0.5), rng.getrandbits(12)])
    code = [rv64.encode("auipc", rd=reg), rv64.encode("addi", rd=reg, rs1=reg, imm=target - area), access("csrrw", MTVEC, rs1=reg),
            *constant(28, enabled), access("csrrw", MIE, rd=rng.choice([0, 28]), rs1=28)]  # fmt: skip
    if rng.random() < 0.5:
        code += [*constant(28, rng.getrandbits(12)), access("csrrs", MIP, rs1=28)]
    if rng.random() < 0.7:
        code.append(access("csrrsi", MSTATUS, rs1=ENABLE))
    words |= {area + 4 * i: word for i, word in enumerate(code)}
    jump(area + 4 * len(code), place + 4)
    jump(place, area)
    # Some calculations become accesses to the new CSRs.
    for address, word in words.items():
        if not (place + 4 < address < area) or old <= address < old + 0x100 or rng.random() > 0.12:
            continue
        insn = rv64.decode(word)
        if insn is None or insn.name not in base.ALU or insn.rd not in range(5, 19):
            continue
        csr = rng.choice([MIE, MIP, MIE, MIP, MSTATUS])
        if csr == MSTATUS:
            words[address] = access(rng.choice(["csrrsi", "csrrsi", "csrrci"]), csr, rd=insn.rd, rs1=ENABLE)
        else:
            words[address] = access(rng.choice(base.CSR_OPS), csr, rd=rng.choice([0, insn.rd]), rs1=rng.choice([0, *range(1, 32)]))


def random_cases(seed: int, count: int) -> list[Case]:
    others = (p for p in generate.random_programs(seed, range(5 * count)) if p.name.startswith("isa-"))
    cases = []
    for n in range(count):
        rng = random.Random(f"interrupts {seed} {n}")
        if n % 5 < 2:
            program = next(others)
            add_interrupts(program, rng, generate.SCRATCH2, DRAM + 0xF00, generate.HANDLER)
        else:
            program = base.random_program(seed, n)
            add_interrupts(program, rng, 27, DRAM + 0x3800, base.HANDLER)
        up, down = rng.choice(PROFILES[1:])
        cases.append(Case(program, rng.choice([7, 7, 7, rng.randrange(8)]), up, down))
    return cases


# --- fixed programs -----------------------------------------------------------------------------------------------------------

TRAPS = DRAM + 0x1000  # the handler, first a table for the vectored mode
STACK = DRAM + 0x7F00
CAUSE, BIT, PC, STATUS, STACK_REG = range(20, 25)  # registers of the handler


def handler(b: Builder, kind: str) -> None:
    """Exceptions go to the handler of `Builder`. For interrupts see `interrupt_handler`; `nested` saves the state and allows
    interrupts during a part of the handler."""
    csr = rv64.CSRS
    body = TRAPS + 0x40
    for _ in range(16):
        b.i("jal", imm=body - b.pc)
    b.i("csrrs", rd=CAUSE, csr=csr["mcause"])
    b.i("blt", rs1=CAUSE, imm=8)
    b.i("jal", imm=generate.HANDLER - b.pc)
    if kind != "return":
        b.i("addi", rd=BIT, imm=1)
        b.i("sll", rd=BIT, rs1=BIT, rs2=CAUSE)
        b.i("csrrc", rd=BIT, rs1=BIT, csr=csr["mip"] if kind == "clear" else csr["mie"])
    if kind == "nested":
        b.i("csrrs", rd=PC, csr=csr["mepc"])
        b.i("csrrs", rd=STATUS, csr=csr["mstatus"])
        b.i("addi", rd=STACK_REG, rs1=STACK_REG, imm=-16)
        b.i("sd", rs1=STACK_REG, rs2=PC)
        b.i("sd", rs1=STACK_REG, rs2=STATUS, imm=8)
        b.i("csrrsi", rs1=ENABLE, csr=csr["mstatus"])
        b.i("divu", rd=PC, rs1=PC, rs2=CAUSE)
        b.i("addi", rd=STATUS, imm=7)
        b.i("csrrci", rs1=ENABLE, csr=csr["mstatus"])
        b.i("ld", rd=PC, rs1=STACK_REG)
        b.i("ld", rd=STATUS, rs1=STACK_REG, imm=8)
        b.i("addi", rd=STACK_REG, rs1=STACK_REG, imm=16)
        b.i("csrrw", rs1=PC, csr=csr["mepc"])
        b.i("csrrw", rs1=STATUS, csr=csr["mstatus"])
    b.i("mret")


def prepare(kind: str = "mask", low: int = 0, enabled: int = ALL, soft: int = 0) -> Builder:
    """`low`: the two lowest bits of `mtvec`; 1 is the vectored mode."""
    b = Builder()
    b.at(TRAPS, lambda: handler(b, kind))
    b.li(STACK_REG, STACK)
    b.csrw("mtvec", TRAPS + low)
    b.csrw("mip", soft)
    b.csrw("mie", enabled)
    return b


def translate(b: Builder, user: bool) -> None:
    """Page tables with three levels that map the memory to itself. Pages with odd numbers are for the other mode."""
    flags = generate.V | generate.R | generate.W | generate.X | generate.A | generate.D
    b.dword(L2 + 8 * 2, L1 >> 2 | generate.V)
    b.dword(L1, L0 >> 2 | generate.V)
    for page in range(16):
        b.dword(L0 + 8 * page, DRAM + 0x1000 * page >> 2 | flags | (generate.U if user == (page != 5) else 0))
    b.csrw("satp", 8 << 60 | L2 >> 12)


def open_memory(b: Builder) -> None:
    b.csrw("pmpaddr0", generate.ALLOW_ALL[1])
    b.csrw("pmpcfg0", generate.ALLOW_ALL[0])


def work(b: Builder, base_reg: int, rounds: int = 6, csr: bool = False) -> None:
    """A loop with calculations, loads, stores and an `ecall`-free path, for any mode. x5 to x15 are its registers."""
    b.i("addi", rd=5, imm=rounds)
    b.i("addi", rd=6, imm=-77)
    start = b.pc
    for name in ("mul", "div", "remu", "mulh", "divuw"):
        b.i(name, rd=7, rs1=6, rs2=5)
        b.i("add", rd=6, rs1=6, rs2=7)
    b.i("sd", rs1=base_reg, rs2=6, imm=8)
    b.i("ld", rd=8, rs1=base_reg, imm=8)
    b.i("sb", rs1=base_reg, rs2=7, imm=-3)
    b.i("lw", rd=9, rs1=base_reg, imm=-4)
    if csr:
        b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)
        b.i("csrrs", rd=10, csr=MIP)
        b.i("csrrs", rd=11, csr=rv64.CSRS["minstret"])
        b.i("csrrs", rd=12, csr=rv64.CSRS["mcycle"])
        b.i("csrrw", rd=13, rs1=6, csr=rv64.CSRS["mcycle"])
        b.i("csrrw", rd=13, rs1=6, csr=rv64.CSRS["minstret"])
        b.li(14, ALL)
        b.i("csrrs", rd=15, rs1=14, csr=MIE)
        b.i("csrrsi", rs1=2, csr=MIP)
    b.i("addi", rd=5, rs1=5, imm=-1)
    b.i("bne", rs1=5, imm=start - b.pc)


def fixed_cases() -> list[Case]:
    cases: list[Case] = []

    def add(b: Builder, name: str, steps: int, *lines: tuple[int, int, int]) -> None:
        program = b.program(name, steps)
        for i, (mask, up, down) in enumerate(lines):
            cases.append(Case(Program(f"{name}-{i}", steps, program.words), mask, up, down))

    varied = [(7, up, down) for up, down in PROFILES]

    # Every set of pending interrupts, all taken one after the other in the order of their priority.
    for number in range(64):
        for low in (0, 1):
            b = prepare("mask", low, sum(1 << c for i, c in enumerate(CAUSES) if number >> i & 1), SOFT)
            for _ in range(8):
                b.i("addi", rd=5, rs1=5, imm=1)
            b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)
            for _ in range(4):
                b.i("addi", rd=5, rs1=5, imm=1)
            add(b, f"priority-{number:02x}-{low}", 120, (7, 1024, 0))

    # All four values of the lowest bits of `mtvec`, with all kinds of handlers. `return` alone comes back until the line falls.
    for low in range(4):
        for kind in ("mask", "clear", "return", "nested"):
            b = prepare(kind, low, ALL, SOFT if kind != "return" else 0)
            b.li(16, DRAM + 0x3010)
            b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)
            work(b, 16, csr=True)
            add(b, f"handler-{kind}-{low}", 500, *varied)

    # Programs in U- and S-mode are interrupted without MIE. They run with and without translation.
    for mode in (PRIV_U, PRIV_S):
        for paged in (False, True):
            for kind in ("mask", "return", "nested"):
                b = prepare(kind, mode, ALL, SOFT if kind == "nested" else 0)
                open_memory(b)
                if paged:
                    translate(b, mode == PRIV_U)
                b.li(16, DRAM + 0x3010)
                b.li(17, DRAM + 0x5010)

                def low_code(b: Builder = b, mode: int = mode) -> None:
                    work(b, 16, 3)
                    b.i("ld", rd=8, rs1=17)  # a page of the other mode
                    if mode == PRIV_S:
                        b.i("csrrsi", rs1=2, csr=rv64.CSRS["sstatus"])  # SIE, which does nothing here
                        b.i("sfence.vma")
                        b.i("wfi")
                        b.i("csrrs", rd=9, csr=MIP)  # not allowed
                    b.i("csrrw", rd=9, rs1=8, csr=MIE)  # not allowed
                    work(b, 16, 1)
                    b.i("ecall")

                entry = U_CODE if mode == PRIV_U else S_CODE
                b.at(entry, low_code)
                for _ in range(2):
                    b.enter(mode, entry)
                    b.csrw("mie", ALL)
                add(b, f"mode-{'US'[mode]}{'-paged' if paged else ''}-{kind}", 500, *varied)

    # `wfi`, with and without MIE, with few or no interrupts allowed.
    for allowed in (0, ALL, 0x800, 0x80, 0x8, SOFT):
        for enable in (0, ENABLE):
            b = prepare("mask", 1, allowed)
            b.i("csrrsi", rs1=enable, csr=MSTATUS)
            for _ in range(6):
                b.i("wfi")
                b.i("csrrs", rd=6, csr=MIP)
                b.li(7, allowed)
                b.i("csrrs", rs1=7, csr=MIE)
            add(b, f"wfi-{allowed:x}-{enable}", 400, (7, 60, 60), (7, 30, 200), (7, 1024, 0), (1, 40, 40), (2, 40, 40), (4, 40, 40), (7, 0, 0))

    # `wfi` with a pending bit that the program has set itself.
    b = prepare("clear", 0, ALL, SOFT)
    b.i("wfi")
    b.i("csrrsi", rs1=ENABLE, csr=MSTATUS)
    b.i("wfi")
    add(b, "wfi-own-bits", 100, (0, 0, 0))

    # All accesses to `mie` and `mip`, with and without rd and rs1.
    values = [0, 1, 0x222, 0x888, ALL, 0x555, 0xFFF, 1 << 63, MASK64, 0x1000_0000_0AAA]
    for name in base.CSR_OPS:
        for enable in (0, ENABLE):
            b = prepare("mask", 1, 0)
            b.i("csrrsi", rs1=enable, csr=MSTATUS)
            for i, value in enumerate(values):
                b.li(5, value)
                for csr in (MIE, MIP):
                    for rd, rs1 in ((6, 5), (0, 5), (7, 0), (0, 0), (8, 2 * i + 1), (5, 5)):
                        if b.pc < generate.HANDLER - 8:
                            b.i(name, rd=rd, rs1=rs1, csr=csr)
            add(b, f"csr-{name}-{enable}", 500, (7, 300, 300), (7, 60, 200), (7, 1024, 0), (7, 0, 0))

    # MIE on and off again while an interrupt is pending, and `mret` to M-mode with one.
    for low in (0, 1):
        b = prepare("nested", low, 0x888)
        for _ in range(5):
            for name in ("csrrsi", "csrrci", "csrrci", "csrrsi"):
                b.i(name, rd=5, rs1=ENABLE, csr=MSTATUS)
            b.li(6, 0x1880)  # MPP = 3 and MPIE
            b.i("csrrw", rs1=6, csr=MSTATUS)
            b.i("auipc", rd=6)
            b.i("addi", rd=6, rs1=6, imm=16)
            b.i("csrrw", rs1=6, csr=rv64.CSRS["mepc"])
            b.i("mret")
            b.i("csrrsi", rs1=0x8, csr=MIE)
            b.i("ebreak")
            b.i("csrrs", rd=7, csr=MIP)
        add(b, f"enable-{low}", 400, *varied)

    # The ISA test's own programs have no interrupts allowed. The lines must not change anything in them.
    for program in generate.directed_programs()[::4]:
        cases.append(Case(program, 7, 300, 300))
    return cases


# --- running ------------------------------------------------------------------------------------------------------------------


def lean_programs() -> bool:
    """Builds the Lean programs. True if the committed Verilog is what the printer prints."""
    OUT.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lake", "build", "lockstep_trace", "emit_core64_irq"], cwd=SILICON, check=True, stdout=subprocess.DEVNULL)
    return subprocess.run([str(BIN / "emit_core64_irq")], check=True, stdout=subprocess.PIPE).stdout == RTL.read_bytes()


def build(rtl: Path, name: str = "obj") -> Path:
    subprocess.run(["verilator", "--cc", "--exe", "--build", "-O3", "--public-flat-rw", "-Wno-fatal", "-Wno-lint", "--top-module",
                    "pp_rv64im_irq_core", "-Mdir", str(OUT / name), "-o", "core64", str(rtl), str(SILICON / "scripts" / "core_irq_tb.cpp")],
                   check=True, stdout=subprocess.DEVNULL)  # fmt: skip
    return OUT / name / "core64"


def run(core: Path, path: Path, seen: collections.Counter) -> tuple[int, list[str]]:
    """Runs the Verilog, then the model with the same lines, and compares. The result: number of equal steps, differences."""
    mine = subprocess.run([str(core), str(path)], check=True, stdout=subprocess.PIPE, text=True).stdout
    samples, names = [], []
    for line in mine.splitlines():
        if line.startswith("program "):
            names.append(line.split()[1])
        elif line.startswith("lines "):
            samples.append(line.split()[1])
    lines = path.with_name(f"{path.stem}-{core.parent.name}.lines")
    lines.write_text("".join(f"{name} {digits}\n" for name, digits in zip(names, samples, strict=True)))
    model = subprocess.run([str(BIN / "lockstep_trace"), "lean-irq", str(path), str(lines)], check=True, stdout=subprocess.PIPE, text=True).stdout
    return compare(mine, model, seen)


def compare(core: str, model: str, seen: collections.Counter) -> tuple[int, list[str]]:
    steps, errors = 0, []
    for (name, mine, end), (other, theirs, _) in zip(base.traces(core), base.traces(model), strict=True):
        assert name == other
        samples = mine.pop().split()[1]
        seen["programs"] += 1
        satp = mtvec = depth = 0
        before = ""
        for i, line in enumerate(mine):
            if i >= len(theirs) or base.fields(line) != base.fields(theirs[i]):
                errors.append(f"{name}, step {i}, lines {samples[i]}:\n  core  {line}\n  model {theirs[i] if i < len(theirs) else '-'}")
                break
            steps += 1
            _, word, mode, *rest = line.split()
            new = dict(field.split("=", 1) for field in rest)
            translated = mode != "3" and satp >> 60 == 8
            seen[f"mode {mode}"] += 1
            if word in ("irq", "idle", "wake"):
                kind = word
            elif "trap" in new:
                kind = "trap " + new["trap"].split(":")[0]
            else:
                kind = rv64.decode(int(word, 16)).name
            seen[kind] += 1
            if word == "irq":
                depth += 1
                rose = i > 0 and int(samples[i], 8) & ~int(samples[i - 1], 8)
                seen[f"cause {new['code']}"] += 1
                seen[f"irq in mode {mode}"] += 1
                seen["irq vectored" if mtvec & 1 else "irq direct"] += 1
                seen["irq in translated code"] += translated
                seen["irq in a handler"] += depth > 1
                seen["irq whose line rose during a multiplication or division"] += bool(rose) and before in base.MULDIV
                seen["irq whose line rose during an instruction in translated code"] += bool(rose) and translated and before != "irq"
                seen["irq right after mret"] += before == "mret"
                seen["irq right after a wake-up"] += before == "wake"
            elif kind == "mret":
                depth = max(depth - 1, 0)
            elif kind in base.CSR_OPS and int(word, 16) >> 20 in (MIE, MIP):
                seen[f"{kind} {'mie' if int(word, 16) >> 20 == MIE else 'mip'}"] += 1
            before = kind
            satp, mtvec = int(new.get("satp", f"{satp:x}"), 16), int(new.get("mtvec", f"{mtvec:x}"), 16)
        else:
            if end == "stuck" or len(theirs) != len(mine):
                errors.append(f"{name}: end {end}, {len(mine)} and {len(theirs)} steps")
    return steps, errors


WANTED = {
    *(f"cause {c}" for c in CAUSES), "idle", "wake", *(f"{kind} {m}" for kind in ("mode", "irq in mode") for m in (0, 1, 3)), "irq vectored", "irq direct",
    "irq in translated code", "irq in a handler", "irq whose line rose during a multiplication or division",
    "irq whose line rose during an instruction in translated code", "irq right after mret", "irq right after a wake-up",
    *(f"{op} {csr}" for op in base.CSR_OPS for csr in ("mie", "mip")),
}  # fmt: skip


def write(cases: list[Case], name: str) -> list[Path]:
    """The cases in as many files as there are processors."""
    parts = os.cpu_count() or 1
    paths = [OUT / f"{name}-{i}.txt" for i in range(parts)]
    for i, path in enumerate(paths):
        path.write_text("".join(case.text() for case in cases[i::parts]))
    return paths


def faults(seed: int) -> int:
    path = OUT / "faults.txt"
    path.write_text("".join(case.text() for case in random_cases(seed, 200) + fixed_cases()))
    source = RTL.read_text()

    def found(number: int) -> str:
        name, good, bad = FAULTS[number]
        assert source.count(good) == 1, f"{name}: the Verilog has changed, please update FAULTS"
        rtl = OUT / f"fault{number}.v"
        rtl.write_text(source.replace(good, bad))
        errors = run(build(rtl, f"fault{number}"), path, collections.Counter())[1]
        return f"{len(errors)} programs differ, first {errors[0].split(':')[0]}" if errors else ""

    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        results = list(pool.map(found, range(len(FAULTS))))
    for (name, _, _), result in zip(FAULTS, results, strict=True):
        print(f"found: {name} ({result})" if result else f"MISSED: {name}")
    print(f"{sum(map(bool, results))} of {len(FAULTS)} faults found")
    return 0 if all(results) else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--programs", type=int, default=4000)
    parser.add_argument("--file", type=Path)
    parser.add_argument("--faults", action="store_true")
    args = parser.parse_args()
    start = time.monotonic()
    if not lean_programs():
        print(f"FAIL: {RTL.relative_to(REPO)} is not what `lake exe emit_core64_irq` prints")
        return 1
    if args.faults:
        return faults(args.seed)
    paths = [args.file] if args.file else write(random_cases(args.seed, args.programs) + fixed_cases(), f"programs-{args.seed}")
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
    print("interrupts: " + ", ".join(f"{seen[f'cause {c}']} with cause {c}" for c in CAUSES) + f", {seen['irq']} together")
    print("steps in modes U, S and M: " + ", ".join(str(seen[f"mode {m}"]) for m in (0, 1, 3)))
    for key in sorted(k for k in seen if k.startswith("irq ")) + ["idle", "wake"]:
        print(f"{key}: {seen[key]}")
    return 1 if errors else 0


def run_part(core: Path, path: Path) -> tuple[int, list[str], collections.Counter]:
    seen: collections.Counter = collections.Counter()
    steps, errors = run(core, path, seen)
    return steps, errors, seen


if __name__ == "__main__":
    raise SystemExit(main())
