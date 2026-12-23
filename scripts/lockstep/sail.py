"""Runs programs on the simulator that is built from the official Sail model and returns their traces.

The simulator is a release of https://github.com/riscv/sail-riscv. It is not part of this repository;
`lockstep.py run --sail PATH` and `lockstep.py replay FILE --sail PATH` take the path of `sail_riscv_sim`.

The simulator is configured as the machine that `Stage3Isa` describes: RV64IM with Zicsr and Zifencei, M-mode, S-mode
and U-mode, Sv39, 8 PMP entries, 64 KiB of RAM, no interrupts. Where the specification leaves a choice, `configuration`
takes the one that isa/DEVIATIONS.md lists for the model, if the simulator offers it. The conversion of the
log adds and hides nothing else: a line that it does not know is an error.
"""
from __future__ import annotations

import json
import re
import struct
import subprocess
import tempfile
from collections.abc import Iterator
from pathlib import Path

import compare
from generate import DRAM, DRAM_SIZE, UART, Program
from rv64 import CSRS, MASK64, encode

VERSION = "0.17.1"  # the release that the rules in compare.py were written for

EXTENSIONS = {"M", "Zmmul", "S", "U", "Zicsr", "Zifencei", "Sv39", "Svbare", "Svade"}

# The programs expect MPP = 3, registers that are 0, and counters from which the first instruction reads 1. The simulator
# starts with MPP = 0, with the address of a device tree in x11 and with counters from which its first instruction reads 0.
# Instructions outside the RAM of the programs set the state and jump to the program. `jal` needs no register, but it
# reaches only 1 MiB.
BOOT = DRAM - 0x80000

PAGE = 0x1000
MODES = {"U": 0, "S": 1, "M": 3}


# --- configuration ---------------------------------------------------------------------------------


def read_config(text: str) -> dict:
    """JSON with `//` comments."""
    return json.loads(re.sub(r'("(?:[^"\\]|\\.)*")|//[^\n]*', lambda m: m[1] or "", text))


def region(base: int, size: int, ram: bool) -> dict:
    """RAM, or the UART, from which nothing can be fetched and which cannot hold page tables. A misaligned load or store is
    carried out as in the models. The rest is about instructions and page types that the machine does not have."""

    def number(value: int) -> dict:
        return {"len": 64, "value": hex(value)}

    attributes = {
        "mem_type": "MainMemory" if ram else "IOMemory",
        "cacheable": ram, "coherent": True, "executable": ram, "readable": True, "writable": True,
        "read_idempotent": ram, "write_idempotent": ram,
        "misaligned_exceptions": {"load_store": {"None": None}, "vector": {"None": None}, "amo": "AccessFault", "lrsc": "AccessFault"},
        "atomic_support": "AMONone", "reservability": "RsrvNone",
        "misaligned_atomicity_granule_size_exp": 0, "vector_misaligned_atomicity_granule_size_exp": 0,
        "supports_cbo_zero": False, "supports_pte_read": ram, "supports_pte_write": ram,
    }  # fmt: skip
    return {"base": number(base), "size": number(size), "attributes": attributes, "include_in_device_tree": False}


def configuration(default: dict) -> dict:
    """The default configuration of the simulator, changed into the machine of the programs."""
    config = json.loads(json.dumps(default))
    base, memory, platform, extensions = (config[key] for key in ("base", "memory", "platform", "extensions"))

    unknown = EXTENSIONS - extensions.keys()
    if unknown:
        raise ValueError(f"the simulator does not know the extensions {sorted(unknown)}")
    # Only the extensions of the models. V and the two of `Stateen` are switched off in their own way.
    for name, extension in extensions.items():
        if "supported" in extension:
            extension["supported"] = name in EXTENSIONS
        if "mutable_misa" in extension:
            extension["mutable_misa"] = False  # `misa` is read-only in the models
    extensions["V"]["support_level"] = "Disabled"
    for name in ("Smstateen", "Ssstateen"):
        extensions["Stateen"][name]["supported"] = False

    base["mstatus"] = dict.fromkeys(base["mstatus"], "ExtContext_Off")  # FS and VS are 0 without F and V
    base["privileged_isa_version"] = "Privileged_ISA_1_12"  # the version that isa/DEVIATIONS.md is about
    base["xtval_nonzero"]["software_breakpoint"] = False  # `ebreak` writes 0 to `mtval`

    # The machine has no interrupts (DEV-ISA-015). Without them `mie` and `mip` are 0. If software could set their bits, the
    # simulator would take an interrupt.
    for interrupts in (platform["interrupts"]["machine"], extensions["S"]["interrupts"]):
        for kind in interrupts.values():
            kind["supported"] = False

    # Registers that may be constant 0 and are so in the models: every trap goes to M-mode, no counter can be read below
    # M-mode or be stopped, and there are no counters for other events.
    for register in (
        base["medeleg"]["delegatable_bits"], base["mideleg"]["delegatable_bits"], base["mcounteren_writable_bits"],
        base["scounteren_writable_bits"], base["mcountinhibit"]["writable_bits"], base["writable_hpm_counters"],
    ):  # fmt: skip
        register["value"] = "0x0"

    # `mcycle` counts one cycle for each step. That includes a `wfi` that TW refuses, for which the simulator would first wait
    # some cycles.
    platform["instructions_per_tick"] = 1
    platform["max_time_to_wait"] = 0

    # The models have 8 entries for regions of 4 bytes and more, and the entries 8 to 15 read 0. The simulator can have 0, 16
    # or 64 entries; those that are not usable read 0.
    memory["pmp"] |= {"grain": 0, "count": 16, "usable_count": 8}
    # The UART of the model is one byte, but a region is at least one page. The boot code is outside the RAM of the programs.
    memory["regions"] = [region(UART, PAGE, ram=False), region(BOOT, PAGE, ram=True), region(DRAM, DRAM_SIZE, ram=True)]
    # The models have no other devices, and the simulator refuses devices outside the regions.
    platform["clint"]["supported"] = False
    platform["simple_interrupt_generator"]["supported"] = False
    return config


# --- programs --------------------------------------------------------------------------------------


def boot_code() -> list[int]:
    words = [
        encode("lui", rd=5, imm=0x2000),
        encode("addi", rd=5, rs1=5, imm=-0x800),
        encode("csrrs", rs1=5, csr=CSRS["mstatus"]),
        *(encode("addi", rd=index) for index in range(1, 31)),
        # The first instruction of the program is the fourth after the write to `mcycle` and the second after the one to
        # `minstret`. A write to `minstret` replaces the count of the instruction that writes, and one to `mcycle` does not.
        encode("addi", rd=31, imm=-3),
        encode("csrrw", rs1=31, csr=CSRS["mcycle"]),
        encode("addi", rd=31),
        encode("csrrw", csr=CSRS["minstret"]),
    ]
    return [*words, encode("jal", imm=DRAM - (BOOT + 4 * len(words)))]


def elf(segments: list[tuple[int, bytes]], entry: int) -> bytes:
    """An executable for RV64 that has only what a loader needs."""
    offset = 64 + 56 * len(segments)
    headers, data = b"", b""
    for address, content in segments:
        headers += struct.pack("<IIQQQQQQ", 1, 7, offset + len(data), address, address, len(content), len(content), 8)
        data += content
    ident = b"\x7fELF" + bytes([2, 1, 1, 0]) + bytes(8)
    header = struct.pack("<HHIQQQIHHHHHH", 2, 243, 1, entry, 64, 0, 0, 64, 56, len(segments), 64, 0, 0)
    return ident + header + headers + data


def program_elf(program: Program) -> bytes:
    image = bytearray(DRAM_SIZE)
    for address, word in program.words.items():
        struct.pack_into("<I", image, address - DRAM, word)
    code = boot_code()
    return elf([(BOOT, struct.pack(f"<{len(code)}I", *code)), (DRAM, bytes(image))], BOOT)


# --- the log of the simulator ----------------------------------------------------------------------

HEX = r"0x([0-9A-F]+)"
INSTRUCTION = re.compile(rf"\[\d+\] \[([USM])\]: {HEX} \({HEX}\) ")
REGISTER = re.compile(rf"x(\d+) <- {HEX}$")
CSR = re.compile(rf"CSR (\w+) \({HEX}\) (<-|->) {HEX}$")
WRITE = re.compile(rf"mem\[W,{HEX}\] <- {HEX}$")
TRAP = re.compile(r"trapping from ([USM]) to M to handle [\w/-]+$")
TVAL = re.compile(rf"handling exc#[\w/-]+ at priv M \| tval={HEX} \|")
OTHER = re.compile(
    r"mem\[[XR],|ret-ing from [USM] to [USM]$|(entering|remaining in|(forced|interrupt) exit from) WAIT-WFI state|"
    r"Unable to locate tohost symbol; disabling HTIF\.$|Entry point: "
)
SSTATUS = 0x80000003000DE762  # the bits of `mstatus` that `sstatus` shows
COUNTERS = {"mcycle", "minstret", "cycle", "time", "instret"}  # not part of a trace, only what a program reads from them


class Event:
    """What the log says about one step."""

    def __init__(self) -> None:
        self.pc: int | None = None
        self.word: int | None = None
        self.priv: int | None = None
        self.tval: int | None = None  # of a trap
        self.registers: dict[int, int] = {}
        self.csrs: dict[str, int] = {}
        self.writes: list[tuple[int, int, int]] = []  # address, value, number of bytes

    def add(self, line: str) -> None:
        if m := INSTRUCTION.match(line):
            self.priv, self.pc, self.word = MODES[m[1]], int(m[2], 16), int(m[3], 16)
        elif m := REGISTER.match(line):
            self.registers[int(m[1])] = int(m[2], 16)
        elif m := CSR.match(line):
            if m[3] == "<-":
                self.csrs[m[1]] = int(m[4], 16)
        elif m := WRITE.match(line):
            self.writes.append((int(m[1], 16), int(m[2], 16), len(m[2]) // 2))
        elif m := TRAP.match(line):
            self.priv = MODES[m[1]]
        elif m := TVAL.match(line):
            self.tval = int(m[1], 16)
        elif not OTHER.match(line):
            raise ValueError(f"unknown line in the log of the simulator: {line!r}")

    def finish(self) -> Event:
        if self.pc is None and self.tval is not None:
            self.pc = self.csrs.get("mepc")  # the fetch failed
        if self.pc is None or self.priv is None:
            raise ValueError("a step in the log of the simulator has no address or no mode")
        return self


def events(log: str) -> Iterator[Event]:
    """One event for each block of the log. The option `--trace-step` puts an empty line behind each step."""
    for block in log.split("\n\n"):
        lines = [line for line in block.splitlines() if line]
        if lines:
            event = Event()
            for line in lines:
                event.add(line)
            yield event.finish()


def convert(program: Program, log: str) -> tuple[list[str], str]:
    """The steps and the last line of the trace of `program`."""
    registers = [0] * 32
    csrs = {"mstatus": compare.MSTATUS_RESET, "misa": compare.MISA}
    ram = bytearray(DRAM_SIZE)
    for address, word in program.words.items():
        struct.pack_into("<I", ram, address - DRAM, word)

    found = list(events(log))
    boot = len(boot_code())
    if [e.pc for e in found[:boot]] != [BOOT + 4 * i for i in range(boot)] or {i for e in found[3:boot] for i, value in e.registers.items() if value == 0} != {*range(1, 32)}:
        raise ValueError(f"{program.name}: the start of the log is not the code at {BOOT:x}")
    if [e.csrs for e in found[:boot] if e.csrs] != [{"mstatus": compare.MSTATUS_RESET}, {"mcycle": -3 & MASK64}, {"minstret": 0}]:
        raise ValueError(f"{program.name}: the simulator does not start in the state that the programs expect")
    found = found[boot:]

    steps: list[str] = []
    for event, after in zip(found, found[1:]):
        fields = [f"{event.pc:x}", "-" if event.word is None else f"{event.word:08x}", str(event.priv)]
        if event.tval is not None:
            fields.append(f"trap={event.csrs['mcause']}:{event.tval:x}")
        wfi = event.word == encode("wfi") and event.tval is None
        if after.pc != (event.pc + 4) & MASK64 and not wfi:
            fields.append(f"pc={after.pc:x}")
        if after.priv != event.priv and not wfi:
            fields.append(f"priv={after.priv}")
        for index, value in event.registers.items():
            if value != registers[index]:
                fields.append(f"x{index}={value:x}")
            registers[index] = value
        touched = {}
        for address, value, size in event.writes:
            data = value.to_bytes(size, "little")
            if DRAM <= address and address + size <= DRAM + DRAM_SIZE:
                for dword in {address & ~7, address + size - 1 & ~7}:
                    touched.setdefault(dword, ram[dword - DRAM : dword - DRAM + 8])
                ram[address - DRAM : address - DRAM + size] = data
            elif (address, size) == (UART, 1):
                fields.append(f"uart={value:x}")
            elif UART <= address and address + size <= UART + PAGE:
                fields += [f"uart+{address - UART + i:x}={byte:x}" for i, byte in enumerate(data)]
            else:
                raise ValueError(f"{program.name}: a write to {address:x}, where the machine has no memory")
        for dword in sorted(touched):
            new = ram[dword - DRAM : dword - DRAM + 8]
            if new != touched[dword]:
                fields.append(f"[{dword:x}]={int.from_bytes(new, 'little'):x}")
        if "sstatus" in event.csrs:  # a part of `mstatus`
            event.csrs["mstatus"] = csrs["mstatus"] & ~SSTATUS | event.csrs.pop("sstatus") & SSTATUS
        for name, value in event.csrs.items():
            if name not in COUNTERS and value != csrs.get(name, 0):
                fields.append(f"{name}={value:x}")
            csrs[name] = value
        steps.append(" ".join(fields))
        if wfi:
            return steps, "end halt"
        if len(steps) == program.steps:
            return steps, "end limit"
    raise ValueError(f"{program.name}: the log ends after {len(steps)} steps")


# --- running ---------------------------------------------------------------------------------------


class Simulator:
    def __init__(self, path: str) -> None:
        self.path = path
        self.config = json.dumps(configuration(read_config(self.call("--print-default-config"))))

    def call(self, *arguments: str) -> str:
        proc = subprocess.run([self.path, *arguments], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600)
        if proc.returncode != 0:
            raise RuntimeError(f"{self.path} {' '.join(arguments)} failed: {proc.stdout.strip()[-2000:]}")
        return proc.stdout

    def version(self) -> str:
        return self.call("--version").strip()

    def trace(self, programs: list[Program], directory: Path) -> dict[str, tuple[list[str], str]]:
        """The trace of each program. `directory` is for the files that the simulator reads."""
        traces = {}
        with tempfile.TemporaryDirectory(dir=directory) as name:
            config, image = Path(name, "config.json"), Path(name, "program.elf")
            config.write_text(self.config, encoding="utf-8")
            for program in programs:
                image.write_bytes(program_elf(program))
                limit = len(boot_code()) + program.steps + 1
                options = ("--trace-instr", "--trace-gpr", "--trace-csr", "--trace-mem", "--trace-exception", "--trace-step")
                log = self.call("--config", str(config), "--disable-trap-loop-detection", "--inst-limit", str(limit), *options, str(image))
                traces[program.name] = convert(program, log)
        return traces
