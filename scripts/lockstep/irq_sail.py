#!/usr/bin/env python3
"""Compares the ISA model with interrupts, `PhysProofISA.Stage3Irq.stepIrq`, with the simulator of the official Sail model.

    irq_sail.py --sail PATH [--seed N] [--programs N] [--jobs N]
    irq_sail.py --sail PATH --show NAME          print one program and both traces

`PATH` is `sail_riscv_sim` of the release that `sail.py` names. Needs `lake build lockstep_trace` in `silicon/`.

**What is compared.** After every step: program counter, mode, `x1` to `x31`, the doublewords of memory that a store has changed,
`mstatus`, `mtvec`, `mepc`, `mcause`, `mtval`, `mie`, the bits of `mip` that software writes, the S-mode registers, and whether an
interrupt was taken and which one. The bits of `mip` for M-mode are compared when a program reads `mip`, which every handler does.
During `wfi` both must wait for the same steps.

**Interrupt lines.** The simulator has a CLINT (software and timer line) and a small device for the external line. A program
drives the lines by stores to them. The model has no devices: its lines are an input. So each program runs on the simulator first.
The values of `MSIP`, `MTIP` and `MEIP` in the log of the simulator, step by step, are the input of the model, which runs the same
program with `nop` in the place of the stores to the devices. The test is about what a machine does with the lines, not
about the devices.

**Configuration.** That of `sail.py`, and in addition: the six interrupts exist, the CLINT and the interrupt generator exist and have
memory regions, and `wfi` waits up to `MAX_WAIT` steps instead of none. `mideleg` is read-only zero, as in the model.
Where `wfi` waits longer, the simulator goes on without an interrupt, which the specification allows; the model does not, and
the comparison of that program ends there.

Not compared: `mcycle`, which does not count the same steps, and delegation to S-mode, which the model does not have.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import itertools
import json
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import compare
import sail
from generate import (
    ALLOW_ALL,
    BASE,
    DRAM,
    HANDLER,
    MASK64,
    PRIV_M,
    PRIV_S,
    PRIV_U,
    RESUME,
    RESUME_CAUSES,
    S_CODE,
    SCRATCH,
    U_CODE,
    Builder,
    Program,
)
from rv64 import CSRS, WORDS, disassemble, encode

REPO = Path(__file__).resolve().parent.parent.parent
LEAN = REPO / "silicon" / ".lake" / "build" / "bin" / "lockstep_trace"

CLINT, MTIMECMP, GENERATOR = 0x02000000, 0x02004000, 0x0C000000
MAX_WAIT = 400
STEPS = 400
LINES = {3: 1, 7: 2, 11: 4}  # bit of `mip`: value in the input of the model
SOFT = 0x222
ALL = 0xAAA
MIE, MPIE = 8, 0x80
NOP = encode("addi")

MAIN, VECTORS, DATA = DRAM + 0x1000, DRAM + 0x100, DRAM + 0x3000
# Registers with a fixed use, besides those of `Builder`.
OLD_MIP, BIT, CLINT_REG, GENERATOR_REG, MTIMECMP_REG, EXTERNAL, NEVER, DATA_REG = (
    26,
    27,
    20,
    21,
    22,
    23,
    24,
    25,
)
TIMER_BIT = 19
LEVEL = 18  # what a store to a device writes. The handler must not change it: the generator refuses some values.
FREE = [index for index in range(16) if index != RESUME_CAUSES]


# --- programs --------------------------------------------------------------------------------------


class IrqBuilder(Builder):
    """The handler ends an interrupt at its source, or by its bit in `mie`, and goes back. An exception is skipped, and an `ecall`
    from a lower mode goes on in M-mode behind `enter`."""

    def __init__(self, vectored: bool, at_source: bool) -> None:
        self.words, self.pool = {}, []
        self.devices: set[int] = set()  # addresses of the stores to a device
        self.at_source = at_source
        self.pc = DRAM
        self.i("jal", imm=MAIN - DRAM)
        self.at(HANDLER, self.handler)
        for index in range(16):
            self.at(VECTORS + 4 * index, lambda: self.i("jal", imm=HANDLER - self.pc))
        self.pc = MAIN
        self.i("auipc", rd=BASE)
        self.i("lui", rd=SCRATCH, imm=-0x1000)
        self.i("add", rd=BASE, rs1=BASE, rs2=SCRATCH)
        self.li(RESUME_CAUSES, 1 << 8 | 1 << 9)
        self.li(CLINT_REG, CLINT)
        self.li(GENERATOR_REG, GENERATOR)
        self.li(MTIMECMP_REG, MTIMECMP)
        self.li(EXTERNAL, 1 << 11)
        self.li(NEVER, MASK64)
        self.li(DATA_REG, DATA)
        self.csrw("mtvec", VECTORS | 1 if vectored else HANDLER)
        self.csrw("pmpaddr0", ALLOW_ALL[1])
        self.csrw("pmpcfg0", ALLOW_ALL[0])

    def device(self, name: str, base: int, value: int, imm: int = 0) -> None:
        self.devices.add(self.pc)
        self.i(name, rs1=base, rs2=value, imm=imm)

    def software(self, on: bool) -> None:
        if on:
            self.i("addi", rd=LEVEL, imm=1)
        self.device("sw", CLINT_REG, LEVEL if on else 0)

    def external(self, on: bool) -> None:
        """Bit 31 says whether the named interrupts begin or end."""
        if on:
            self.li(LEVEL, 1 << 31 | 1 << 11)
        self.device("sw", GENERATOR_REG, LEVEL if on else EXTERNAL, 4)

    def timer(self, time: int | None) -> None:
        if time is not None:
            self.i("addi", rd=LEVEL, imm=time)
        self.device("sd", MTIMECMP_REG, NEVER if time is None else LEVEL)

    def handler(self) -> None:
        self.i("csrrs", rd=OLD_MIP, csr=CSRS["mip"])
        self.i("csrrs", rd=SCRATCH, csr=CSRS["mcause"])
        self.i("addi", rd=BIT, imm=1)
        self.i("sll", rd=BIT, rs1=BIT, rs2=SCRATCH)
        branch = self.pc
        self.pc += 4  # `bge` to the part for exceptions
        self.i("csrrc", rs1=BIT, csr=CSRS["mip"])
        if self.at_source:
            for code, end in (
                (3, lambda: self.software(False)),
                (7, lambda: self.timer(None)),
                (11, lambda: self.external(False)),
            ):
                self.i("andi", rd=OLD_MIP, rs1=SCRATCH, imm=15)
                self.i("addi", rd=OLD_MIP, rs1=OLD_MIP, imm=-code)
                self.i("bne", rs1=OLD_MIP, imm=8)
                end()
        else:
            self.i("csrrc", rs1=BIT, csr=CSRS["mie"])
        self.i("mret")
        here = self.pc
        self.at(branch, lambda: self.i("bge", rs1=SCRATCH, imm=here - branch))
        self.i("srl", rd=SCRATCH, rs1=RESUME_CAUSES, rs2=SCRATCH)
        self.i("andi", rd=SCRATCH, rs1=SCRATCH, imm=1)
        self.i("bne", rs1=SCRATCH, imm=20)
        self.i("csrrs", rd=SCRATCH, csr=CSRS["mepc"])
        self.i("addi", rd=SCRATCH, rs1=SCRATCH, imm=4)
        self.i("csrrw", rs1=SCRATCH, csr=CSRS["mepc"])
        self.i("mret")
        self.i("jalr", rs1=RESUME)

    def lower(self, priv: int, entry: int, bits: int = MPIE) -> None:
        self.i(
            "csrrci", rs1=MIE, csr=CSRS["mstatus"]
        )  # an interrupt would change `mepc`
        self.enter(priv, entry, bits)

    def done(self, name: str) -> tuple[Program, set[int]]:
        assert self.pc < U_CODE
        for _ in range(3):
            self.i("jal", imm=0)
        return Program(name, STEPS, self.words), self.devices


def raise_all(b: IrqBuilder, bits: int) -> None:
    """Makes the interrupts in `bits` pending, and no others."""
    b.software(bool(bits & 1 << 3))
    b.external(bool(bits & 1 << 11))
    b.timer(0 if bits & 1 << 7 else None)
    b.csrw("mip", bits & SOFT)


def directed() -> list[tuple[Program, set[int]]]:
    programs = []
    codes = (1, 3, 5, 7, 9, 11)
    # All 63 sets of pending interrupts with both kinds of `mtvec`, in all modes, `MIE` on and off. One is taken after the other.
    for mask in range(1, 64):
        bits = sum(1 << code for index, code in enumerate(codes) if mask >> index & 1)
        for vectored in (False, True):
            b = IrqBuilder(vectored, at_source=bool(mask & 1) ^ vectored)
            raise_all(b, bits)
            b.csrw("mie", ALL)
            b.i("csrrs", rd=1, csr=CSRS["mip"])  # `MIE` is 0, nothing happens
            b.i("csrrs", rd=2, csr=CSRS["mie"])
            b.i("csrrsi", rs1=MIE, csr=CSRS["mstatus"])
            b.i("csrrs", rd=3, csr=CSRS["minstret"])
            programs.append(
                b.done(f"pending-{bits:x}-{'vectored' if vectored else 'direct'}")
            )
    for bits in (*(1 << code for code in codes), ALL):
        for priv, entry, mode in ((PRIV_U, U_CODE, "u"), (PRIV_S, S_CODE, "s")):
            for enabled in (
                0,
                MPIE,
            ):  # `MIE` after `mret`; below M-mode it has no influence
                b = IrqBuilder(bool(enabled), at_source=True)
                raise_all(b, bits)
                b.csrw("mie", bits)
                b.at(
                    entry,
                    lambda b=b: (
                        b.i("addi", rd=1, imm=1),
                        b.i("addi", rd=2, imm=2),
                        b.i("ecall"),
                    ),
                )
                b.lower(priv, entry, enabled)
                b.i("csrrs", rd=3, csr=CSRS["mstatus"])
                programs.append(b.done(f"{mode}-mode-{bits:x}-mie{int(enabled != 0)}"))
            # An instruction in the lower mode that raises an exception, with an interrupt that becomes pending there.
            b = IrqBuilder(False, at_source=True)
            raise_all(b, 0)
            b.csrw("mie", bits)

            def body(b: IrqBuilder = b, bits: int = bits) -> None:
                b.i("csrrs", rd=4, csr=CSRS["mie"])
                b.i("csrrw", rs1=1, csr=CSRS["mip"])
                b.software(True)
                b.external(True)
                b.i("addi", rd=2, imm=2)
                b.i("ecall")

            b.at(entry, body)
            b.lower(priv, entry)
            programs.append(b.done(f"{mode}-mode-later-{bits:x}"))
        # `wfi`: pending already, with interrupts on and off; and it waits for the timer.
        for on in (0, MIE):
            b = IrqBuilder(False, at_source=True)
            raise_all(b, 0)
            b.csrw("mie", bits)
            if on:
                b.i("csrrsi", rs1=MIE, csr=CSRS["mstatus"])
            for _ in range(2):
                b.i("addi", rd=SCRATCH, imm=bits & SOFT)
                b.i("csrrw", rs1=SCRATCH, csr=CSRS["mip"])
                b.software(True)
                b.i("wfi") if bits & (SOFT | 8) else b.i("addi")
                b.i("addi", rd=1, rs1=1, imm=1)
            b.csrw("mie", 1 << 7)
            b.timer(250)
            b.i("wfi")
            b.i("csrrs", rd=3, csr=CSRS["mip"])
            b.i("csrrs", rd=3, csr=CSRS["minstret"])
            programs.append(b.done(f"wfi-{bits:x}-mie{int(on != 0)}"))
    # Legal values of the registers, and registers that are constant because nothing is delegated.
    b = IrqBuilder(False, at_source=False)
    raise_all(b, 0)
    for csr in ("mideleg", "sie", "sip", "mie", "mip"):
        for name in ("csrrw", "csrrs", "csrrc"):
            b.li(1, MASK64)
            b.i(name, rd=2, rs1=1, csr=NUMBERS[csr])
            b.i("csrrs", rd=3, csr=NUMBERS[csr])
        for name in ("csrrwi", "csrrsi", "csrrci"):
            b.i(name, rd=2, rs1=31, csr=NUMBERS[csr])
            b.i("csrrs", rd=3, csr=NUMBERS[csr])
        b.i("csrrw", csr=NUMBERS[csr])
    programs.append(b.done("legal-values"))
    return programs


NUMBERS = CSRS | {"sie": 0x104, "sip": 0x144}


def random_program(seed: int, number: int) -> tuple[Program, set[int]]:
    rng = random.Random(f"{seed}/{number}")
    b = IrqBuilder(rng.random() < 0.5, rng.random() < 0.6)
    b.li(TIMER_BIT, 1 << 7)
    if rng.random() < 0.9:
        raise_all(b, 0)

    def mask() -> int:
        return rng.choice(
            (
                0,
                ALL,
                MASK64,
                1 << rng.choice((1, 3, 5, 7, 9, 11)),
                rng.getrandbits(12),
                rng.getrandbits(12),
                rng.getrandbits(64),
            )
        )

    def csr_access() -> None:
        csr = rng.choice(
            ("mie",) * 5 + ("mip",) * 5 + ("sie", "sip", "mideleg", "mstatus")
        )
        name = rng.choice(("csrrw", "csrrs", "csrrc", "csrrwi", "csrrsi", "csrrci"))
        rd = rng.choice(FREE)
        if csr == "mstatus":
            b.i(
                rng.choice(("csrrsi", "csrrsi", "csrrci")),
                rd=rd,
                rs1=MIE,
                csr=CSRS[csr],
            )
        elif name.endswith("i"):
            b.i(name, rd=rd, rs1=rng.randrange(32), csr=NUMBERS[csr])
        else:
            source = rng.choice(FREE[1:])
            b.li(source, mask())
            b.i(
                name,
                rd=rd,
                rs1=rng.choice((0, source, source, source)),
                csr=NUMBERS[csr],
            )

    def simple() -> None:
        kind = rng.randrange(5)
        rd, rs1, rs2 = rng.choices(FREE, k=3)
        if kind == 0:
            b.i(
                rng.choice(("sb", "sh", "sw", "sd")),
                rs1=DATA_REG,
                rs2=rs2,
                imm=8 * rng.randrange(16),
            )
        elif kind == 1:
            b.i(
                rng.choice(("ld", "lw", "lbu")),
                rd=rd,
                rs1=DATA_REG,
                imm=8 * rng.randrange(16),
            )
        elif kind == 2:
            b.i("bne", rs1=rs1, rs2=rs2, imm=8)
            b.i("addi", rd=rd, rs1=rs1, imm=rng.randrange(-2048, 2048))
        else:
            b.i(
                rng.choice(("add", "sub", "xor", "mul", "divu", "sltu")),
                rd=rd,
                rs1=rs1,
                rs2=rs2,
            )

    def line() -> None:
        kind = rng.randrange(3)
        on = rng.random() < 0.65
        if kind == 0:
            b.software(on)
        elif kind == 1:
            b.external(on)
        else:
            b.timer(rng.randrange(40, 600) if on else None)

    def item(machine: bool) -> None:
        kind = rng.random()
        if kind < 0.35:
            simple()
        elif kind < 0.60:
            csr_access() if machine or rng.random() < 0.2 else simple()
        elif kind < 0.80:
            line()
        elif kind < 0.88:
            b.i(
                "csrrs",
                rd=rng.choice(FREE[1:]),
                csr=CSRS[
                    rng.choice(("minstret", "mepc", "mcause", "mstatus", "mtval"))
                ],
            )
        elif kind < 0.93:
            if rng.random() < 0.8:  # something to wait for
                b.timer(rng.randrange(60, 400))
                if machine:
                    b.i("csrrs", rs1=TIMER_BIT, csr=CSRS["mie"])
            b.i("wfi")
        elif kind < 0.96:
            b.i(rng.choice(("ebreak", "ecall") if not machine else ("ebreak",)))
        elif machine:
            b.csrw(
                "mtvec",
                rng.choice(
                    (
                        HANDLER,
                        VECTORS | 1,
                        HANDLER,
                        VECTORS | 1,
                        VECTORS | 3,
                        HANDLER | 2,
                    )
                ),
            )

    entries = {PRIV_U: U_CODE, PRIV_S: S_CODE}
    for _ in range(rng.randrange(2, 5)):
        for _ in range(rng.randrange(4, 20)):
            item(True)
        if rng.random() < 0.7:
            priv = rng.choice((PRIV_U, PRIV_S))
            entry = entries[priv]

            def body(priv: int = priv) -> None:
                for _ in range(rng.randrange(2, 12)):
                    item(False)
                b.i("ecall")
                entries[priv] = b.pc

            b.at(entry, body)
            b.lower(priv, entry, rng.choice((0, MPIE)))
    return b.done(f"random-{seed}-{number}")


# --- the simulator ---------------------------------------------------------------------------------

INTERRUPT = re.compile(r"Handling interrupt: 0b([01]+)$")
INTERRUPT_TVAL = re.compile(rf"handling int#[\w-]+ at priv M \| tval={sail.HEX} \|")
IGNORED = re.compile(r"clint(-hi)?(<\d>)?\[|entering WAIT-WFI state")


def configuration(default: dict) -> dict:
    config = sail.configuration(default)
    platform = config["platform"]
    for interrupts in (
        platform["interrupts"]["machine"],
        config["extensions"]["S"]["interrupts"],
    ):
        for kind in interrupts.values():
            kind["supported"] = True
    platform["clint"] |= {"supported": True, "base": CLINT}
    platform["simple_interrupt_generator"] |= {"supported": True, "base": GENERATOR}
    platform["max_time_to_wait"] = MAX_WAIT
    config["memory"]["regions"][:0] = [
        sail.region(CLINT, 0xC000, ram=False),
        sail.region(GENERATOR, sail.PAGE, ram=False),
    ]
    return config


class Event(sail.Event):
    """One step of the simulator. `inputs` has the values of the lines for the steps of the model that belong to it: one, and
    for `wfi` also one for each step of waiting and one for the end of it."""

    def __init__(self, lines: int) -> None:
        super().__init__()
        self.lines = lines
        self.inputs: list[int] = []
        self.irq: int | None = None
        self.forced = False
        self.changed_lines = False

    def add(self, line: str) -> None:
        waiting = self.word == WORDS["wfi"]
        if (m := sail.CSR.match(line)) and m[1] == "mip" and m[3] == "<-":
            value = int(m[4], 16)
            lines = sum(number for bit, number in LINES.items() if value >> bit & 1)
            if (
                self.inputs and not waiting
            ):  # the instruction wrote `mip`, or it is a store to a device
                self.changed_lines = lines != self.lines
                self.csrs["mip"] = value & SOFT
            self.lines = lines
        elif m := INTERRUPT.match(line):
            self.irq = int(m[1], 2)
            self.inputs.append(self.lines)
        elif m := INTERRUPT_TVAL.match(line):
            if int(m[1], 16) != 0:
                raise ValueError("an interrupt with a value for `mtval`")
        elif line.startswith("forced exit from WAIT-WFI"):
            self.forced = True
        elif line.startswith(("remaining in WAIT-WFI", "interrupt exit from WAIT-WFI")):
            self.inputs.append(self.lines)
        elif not IGNORED.match(line):
            super().add(line)
            if (
                sail.INSTRUCTION.match(line)
                or self.tval is not None
                and self.word is None
                and not self.inputs
            ):
                self.inputs.append(self.lines)


def convert(program: Program, devices: set[int], log: str) -> list[Event]:
    """The steps of the program, with the changes of registers, CSRs and memory in `changes`."""
    events, lines = [], 0
    for block in log.split("\n\n"):
        text = [line for line in block.splitlines() if line]
        if text:
            event = Event(lines)
            for line in text:
                event.add(line)
            lines = event.lines
            if event.pc is None and event.inputs:  # an interrupt, or the fetch failed
                event.pc = event.csrs["mepc"]
            if event.inputs:
                events.append(event)
    if any(event.changed_lines and event.pc not in devices for event in events):
        raise ValueError(
            f"{program.name}: an instruction that is no store to a device has changed the interrupt lines"
        )
    boot = len(sail.boot_code())
    if [e.pc for e in events[:boot]] != [sail.BOOT + 4 * i for i in range(boot)]:
        raise ValueError(f"{program.name}: the log does not start with the boot code")
    return events[boot:]


def state_changes(program: Program, events: list[Event]) -> list[dict[str, int]]:
    """For each step but the last one: what the trace of the model says for it."""
    registers, csrs = {}, {"mstatus": compare.MSTATUS_RESET}
    ram = bytearray(sail.DRAM_SIZE)
    for address, word in program.words.items():
        ram[address - DRAM : address - DRAM + 4] = word.to_bytes(4, "little")
    result = []
    mode = PRIV_M
    for event, after in itertools.pairwise(events):
        if event.priv is not None:
            mode = event.priv
        elif result:  # the log names no mode for an interrupt
            mode = result[-1].get("priv", result[-1]["mode"])
        change = {"at": event.pc, "mode": mode}
        if event.irq is not None:
            change["irq"] = event.irq
        if after.pc != event.pc:
            change["pc"] = after.pc
        new_mode = (
            PRIV_M
            if event.irq is not None or after.irq is None and after.priv == PRIV_M
            else after.priv
        )
        if (
            after.irq is not None
        ):  # the log does not name the mode; `mstatus` does, after the trap
            new_mode = after.csrs["mstatus"] >> 11 & 3
        if new_mode != mode:
            change["priv"] = new_mode
        for index, value in event.registers.items():
            if value != registers.get(index, 0):
                change[f"x{index}"] = value
            registers[index] = value
        for address, value, size in event.writes:
            if DRAM <= address < DRAM + sail.DRAM_SIZE:
                offset = address - DRAM & ~7
                old = bytes(ram[offset : offset + 8])
                ram[address - DRAM : address - DRAM + size] = value.to_bytes(
                    size, "little"
                )
                if ram[offset : offset + 8] != old:
                    change[f"[{DRAM + offset:x}]"] = int.from_bytes(
                        ram[offset : offset + 8], "little"
                    )
        for name, value in event.csrs.items():
            if name not in sail.COUNTERS and value != csrs.get(name, 0):
                change[name] = value
            csrs[name] = value
        result.append(change)
    return result


def parse_model(line: str) -> dict[str, int]:
    at, mode, *fields = line.split()
    change = {"at": int(at, 16), "mode": int(mode)}
    for field in fields:
        name, value = field.split("=")
        change[name] = (
            int(value) if name in ("irq", "priv", "halted") else int(value, 16)
        )
    return change


# --- comparison ------------------------------------------------------------------------------------


def compare_program(
    program: Program,
    events: list[Event],
    changes: list[dict[str, int]],
    model: list[str],
    seen: Counter,
) -> str | None:
    """None, or a description of the first difference."""
    position = 0
    for number, (event, expected) in enumerate(zip(events, changes)):
        steps = [
            parse_model(line) for line in model[position : position + len(event.inputs)]
        ]
        position += len(event.inputs)
        if len(steps) != len(event.inputs):
            return f"step {number}: the trace of the model is too short"
        waits = event.word == WORDS["wfi"] and event.tval is None and event.irq is None
        if waits:
            first, rest = steps[0], steps[1:]
            here = {"at": event.pc, "mode": expected["mode"]}
            after = {"at": event.pc + 4, "mode": expected["mode"]}
            wanted = [
                here | {"halted": 1, "pc": event.pc + 4},
                *(
                    after | {"halted": 1}
                    for _ in rest[: len(rest) if event.forced else -1]
                ),
            ]
            if not event.forced:
                wanted.append(after)
            seen["wfi forced" if event.forced else "wfi"] += 1
            seen["steps of waiting"] += max(len(rest) - 1, 0)
            if [first, *rest] != wanted:
                return f"step {number}, wfi at {event.pc:x}: simulator {wanted}, model {steps}"
            if event.forced:
                return None
            if expected.get("pc") != event.pc + 4:
                return f"step {number}: the simulator does not go on behind wfi"
        else:
            if steps[0] != expected:
                names = sorted(
                    name
                    for name in steps[0].keys() | expected.keys()
                    if steps[0].get(name) != expected.get(name)
                )
                text = ", ".join(
                    f"{n}: simulator {expected.get(n, '-') if not isinstance(expected.get(n), int) else hex(expected[n])}, model {hex(steps[0][n]) if n in steps[0] else '-'}"
                    for n in names
                )
                what = (
                    f"interrupt {event.irq}"
                    if event.irq is not None
                    else disassemble(event.word, event.pc)
                    if event.word is not None
                    else "fetch"
                )
                return f"step {number} at {event.pc:x} ({what}): {text}"
            if event.irq is not None:
                seen[f"irq {event.irq} from {'US?M'[expected['mode']]}"] += 1
                seen["irq vectored" if expected["pc"] != HANDLER else "irq direct"] += 1
                if event.lines.bit_count() > 1:
                    seen["irq with several lines"] += 1
                if number and events[number - 1].word == WORDS["wfi"]:
                    seen["irq after wfi"] += 1
                if number and events[number - 1].word == WORDS["mret"]:
                    seen["irq after mret"] += 1
            elif event.tval is not None:
                seen["exception"] += 1
            elif event.word == encode("jal"):
                seen["last instruction, a jump to itself"] += 1
            else:
                seen["instruction"] += 1
                if event.word & 0x7F == 0x73 and event.word >> 12 & 7:
                    csr = event.word >> 20
                    for name in ("mie", "mip", "minstret"):
                        seen[f"access to {name}"] += csr == CSRS[name]
        seen["steps"] += len(steps)
    return None


def run(
    programs: list[tuple[Program, set[int]]], path: str, show: bool = False
) -> tuple[Counter, list[str]]:
    seen: Counter = Counter()
    differences = []
    with tempfile.TemporaryDirectory() as name:
        config, image, text = (
            Path(name, "config.json"),
            Path(name, "program.elf"),
            Path(name, "programs"),
        )
        default = subprocess.run(
            [path, "--print-default-config"], capture_output=True, text=True, check=True
        ).stdout
        config.write_text(
            json.dumps(configuration(sail.read_config(default))), encoding="utf-8"
        )
        results = []
        with text.open("w", encoding="utf-8") as out:
            for program, devices in programs:
                image.write_bytes(sail.program_elf(program))
                options = (
                    "--trace-instr",
                    "--trace-gpr",
                    "--trace-csr",
                    "--trace-mem",
                    "--trace-exception",
                    "--trace-interrupt",
                    "--trace-step",
                )
                limit = len(sail.boot_code()) + program.steps + 1
                command = [
                    path,
                    "--config",
                    str(config),
                    "--disable-trap-loop-detection",
                    "--inst-limit",
                    str(limit),
                    *options,
                    str(image),
                ]
                proc = subprocess.run(
                    command,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                    timeout=600,
                    check=False,
                )
                if proc.returncode:
                    raise RuntimeError(f"{program.name}: {proc.stdout[-1000:]}")
                events = convert(program, devices, proc.stdout)
                results.append((program, events, state_changes(program, events)))
                without = Program(
                    program.name,
                    program.steps,
                    {a: NOP if a in devices else w for a, w in program.words.items()},
                )
                out.write(
                    without.text()
                    + "lines "
                    + "".join(str(n) for e in events[:-1] for n in e.inputs)
                    + "\n"
                )
                if show:
                    print(proc.stdout)
        proc = subprocess.run(
            [str(LEAN), "lean-irq-sail", str(text)],
            capture_output=True,
            text=True,
            check=True,
        )
        if show:
            print(proc.stdout)
        traces = {
            name: steps
            for name, steps, _ in compare.read_trace(
                iter(proc.stdout.splitlines(keepends=True))
            )
        }
        for program, events, changes in results:
            seen["programs"] += 1
            difference = compare_program(
                program, events, changes, traces[program.name], seen
            )
            if difference:
                differences.append(f"{program.name}: {difference}")
    return seen, differences


# What a run must have seen, so that a change of the programs cannot make the test empty.
REQUIRED = [
    *(f"irq {code} from {mode}" for code in (1, 3, 5, 7, 9, 11) for mode in "USM"), "irq vectored", "irq direct", "irq with several lines",
    "irq after wfi", "irq after mret", "wfi", "steps of waiting", "exception", "access to mie", "access to mip", "access to minstret",
]  # fmt: skip


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--sail", required=True)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--programs", type=int, default=1000)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--show")
    args = parser.parse_args()
    version = subprocess.run(
        [args.sail, "--version"], capture_output=True, text=True, check=True
    ).stdout.strip()
    if version != sail.VERSION:
        print(
            f"the simulator is version {version}, and this test was written for {sail.VERSION}"
        )
        return 2
    programs = directed()
    fixed = len(programs)
    programs += [random_program(args.seed, n) for n in range(args.programs)]
    if args.show:
        _, differences = run(
            [p for p in programs if p[0].name == args.show], args.sail, show=True
        )
        print("\n".join(differences) or "no difference")
        return bool(differences)
    seen: Counter = Counter()
    differences = []
    shards = [programs[i :: 4 * args.jobs] for i in range(4 * args.jobs)]
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        for part, found in pool.map(
            run, [s for s in shards if s], [args.sail] * len(shards)
        ):
            seen += part
            differences += found
    print(
        f"{fixed} fixed programs and {args.programs} random ones (seed {args.seed}), simulator {version}"
    )
    for name, count in sorted(seen.items()):
        print(f"  {name}: {count}")
    missing = [name for name in REQUIRED if not seen[name]]
    if missing:
        print("never happened:", ", ".join(missing))
    for difference in differences[:20]:
        print("DIFFERENCE", difference)
    print(f"{len(differences)} programs differ")
    return bool(differences or missing)


if __name__ == "__main__":
    sys.exit(main())
