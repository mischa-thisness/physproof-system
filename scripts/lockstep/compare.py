"""Compares two traces of the same program and explains the differences that are accepted.

A difference is accepted only if a rule in `RULES` covers it, and every rule names its entry in
`isa/DEVIATIONS.md`. Most rules end the comparison of that program, because the machines are in
different states from then on.
"""
from __future__ import annotations

import re
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field

from generate import MMIO, UART, VAULT, Program
from rv64 import BRANCHES, CSR_NAMES, LOADS, MASK64, STORES, Insn, decode, disassemble

TRACE_HEADER = "# lockstep trace 1 "
MSTATUS_RESET = 0xA00001800


# --- traces ----------------------------------------------------------------------------------------


def read_trace(lines: Iterator[str]) -> Iterator[tuple[str, list[str], str]]:
    """(program name, lines of its steps, last line) for every program of a trace."""
    header = next(lines, "")
    if not header.startswith(TRACE_HEADER):
        raise ValueError(f"not a trace of version 1: {header.strip()!r}")
    name, steps = None, []
    for line in lines:
        line = line.rstrip("\n")
        if line.startswith("program "):
            if name is not None:
                raise ValueError(f"program {name} has no `end` line")
            name, steps = line.split()[1], []
        elif line.startswith("end "):
            yield name, steps, line
            name = None
        elif line:
            steps.append(line)
    if name is not None:
        raise ValueError(f"the trace stops in program {name}")


@dataclass
class Step:
    """One line of a trace. `changes` has the keys pc, priv, x1.., [address], uart and CSR names."""

    pc: int
    word: int | None
    priv: int
    trap: tuple[int, int] | None  # cause, tval
    changes: dict[str, int]


def parse_step(line: str) -> Step:
    pc, word, priv, *fields = line.split()
    trap = None
    changes: dict[str, int] = {}
    for item in fields:
        key, value = item.split("=")
        if key == "trap":
            cause, tval = value.split(":")
            trap = int(cause), int(tval, 16)
        else:
            changes[key] = int(value, 16)
    return Step(int(pc, 16), None if word == "-" else int(word, 16), int(priv), trap, changes)


class State:
    """The machine state that follows from the program and the trace so far."""

    def __init__(self, program: Program) -> None:
        self.program = program
        self.values: dict[str, int] = {"mstatus": MSTATUS_RESET}

    def get(self, key: str) -> int:
        if key in self.values:
            return self.values[key]
        if key.startswith("["):
            address = int(key[1:-1], 16)
            return self.program.words.get(address, 0) | self.program.words.get(address + 4, 0) << 32
        return 0

    def reg(self, index: int) -> int:
        return self.get(f"x{index}")

    def dword(self, address: int) -> int:
        return self.get(f"[{address:x}]")

    def apply(self, step: Step) -> None:
        self.values |= {key: value for key, value in step.changes.items() if key not in ("pc", "priv", "uart")}

    def translate(self, va: int, priv: int) -> int | None:
        """Physical address under Sv39 without any permission check, None if the walk does not end."""
        satp = self.get("satp")
        if priv == 3 or satp >> 60 != 8:
            return va
        table = (satp & (1 << 44) - 1) << 12
        for level in (2, 1, 0):
            entry = self.dword(table + (va >> 12 + 9 * level & 0x1FF) * 8)
            if not entry & 1:
                return None
            table = (entry >> 10 & (1 << 44) - 1) << 12
            if entry & 0xE:
                offset = (1 << 12 + 9 * level) - 1
                return table & ~offset | va & offset
        return None


# --- rules -----------------------------------------------------------------------------------------


@dataclass
class Context:
    """A step in which the traces `a` and `b` differ. `sa` and `sb` are the states before it."""

    a: Step
    b: Step
    sa: State
    sb: State
    insn: Insn | None

    def after(self, side: str, key: str) -> int:
        step, state = (self.a, self.sa) if side == "a" else (self.b, self.sb)
        if key == "pc":
            return step.changes.get("pc", step.pc + 4 & MASK64)
        if key == "priv":
            return step.changes.get("priv", step.priv)
        return step.changes.get(key, 0 if key == "uart" else state.get(key))

    def differences(self) -> set[str]:
        a, b = self.a, self.b
        found = {key for key in {"pc", "priv", *a.changes, *b.changes} if self.after("a", key) != self.after("b", key)}
        found |= {name for name in ("word", "trap") if getattr(a, name) != getattr(b, name)}
        return found | ({"where"} if (a.pc, a.priv) != (b.pc, b.priv) else set())

    @property
    def name(self) -> str:
        return self.insn.name if self.insn else ""

    @property
    def address(self) -> int | None:
        """Virtual address of a load or store."""
        if self.name in LOADS or self.name in STORES:
            return self.sa.reg(self.insn.rs1) + self.insn.imm & MASK64
        return None

    @property
    def csr(self) -> str | None:
        return CSR_NAMES.get(self.insn.csr, "other") if self.name.startswith("csrr") else None

    def traps(self, side: str, cause: int) -> bool:
        """The step is this trap, and nothing has changed that a trap does not change."""
        step = self.a if side == "a" else self.b
        return step.trap is not None and step.trap[0] == cause and set(step.changes) <= {"pc", "priv", "mstatus", "mepc", "mcause", "mtval"}

    def illegal(self, side: str) -> bool:
        return self.traps(side, 2)

    def retires(self, side: str, *others: str | None) -> bool:
        """The instruction retires, the next one follows, and only `rd` and `others` can have changed."""
        step = self.a if side == "a" else self.b
        return step.trap is None and set(step.changes) <= {f"x{self.insn.rd}", *others}


# A rule gets the step and the names of the differing items and returns the items that it explains.
Explain = Callable[[Context, set[str]], set[str]]


@dataclass
class Rule:
    entry: str  # in isa/DEVIATIONS.md
    pairs: set[tuple[str, str]]
    explain: Explain
    stop: bool = True  # do not compare the rest of the program
    about: str = ""


ISA_SOC = ("lean-isa", "lean-soc")
SOC_TWIN = ("lean-soc", "soc-wasm")
ISA_VM = ("lean-isa", "vm-isa-rv64")
PAIRS = (ISA_SOC, SOC_TWIN, ISA_VM)
# Any other trace is compared with lean-isa. The rules with this pair say where the model is known to
# differ from the specification, so they are needed for a machine that follows it.
SPEC = ("lean-isa", "specification")

RULES: list[Rule] = []


def rule(entry: str, *pairs: tuple[str, str], stop: bool = True) -> Callable[[Explain], Explain]:
    def add(explain: Explain) -> Explain:
        RULES.append(Rule(entry, set(pairs), explain, stop, (explain.__doc__ or "").strip()))
        return explain

    return add


def when(condition: bool, diffs: set[str]) -> set[str]:
    return diffs if condition else set()


@rule("DEV-ISA-009", ISA_SOC)
def custom_0(c: Context, diffs: set[str]) -> set[str]:
    """`pp.mac61`, `pp.zeroize` and the counters 0xBC0 and 0xBC1."""
    if c.csr in ("merasure", "mtoggle"):
        return when(diffs == {f"x{c.insn.rd}"}, diffs)
    cleared = f"[{VAULT + (c.sb.reg(c.insn.rs1) & 0xFF8):x}]" if c.name == "pp.zeroize" else None
    return when(c.name.startswith("pp.") and c.illegal("a") and c.retires("b", cleared), diffs)


@rule("DEV-ISA-013", ISA_SOC, SPEC)
def rest_of_m(c: Context, diffs: set[str]) -> set[str]:
    """Nine instructions of the M extension are illegal in Stage3Isa."""
    nine = {"mulh", "mulhsu", "div", "rem", "mulw", "divw", "divuw", "remw", "remuw"}
    return when(c.name in nine and c.illegal("a") and c.retires("b"), diffs)


@rule("DEV-ISA-014", ISA_SOC, SPEC)
def supervisor_csrs(c: Context, diffs: set[str]) -> set[str]:
    """The CSRs of S-mode read 0 in Stage3Isa, and `sret` is illegal."""
    if c.name == "sret":
        return when(c.illegal("a") and c.b.trap is None and c.b.changes.keys() <= {"pc", "priv", "mstatus"}, diffs)
    csrs = {"sstatus", "stvec", "sscratch", "sepc", "scause", "stval"}
    return when(c.csr in csrs and c.retires("a") and c.retires("b", c.csr, "mstatus" if c.csr == "sstatus" else None), diffs)


@rule("DEV-ISA-022", ISA_SOC)
def devices_and_vault_gate(c: Context, diffs: set[str]) -> set[str]:
    """The MAC unit and the zeroizer in M-mode, and the vault that reads 0 below M-mode."""
    if c.address is None:
        return set()
    if c.a.priv == 3:
        return when(c.name in ("ld", "sd") and MMIO <= c.address < MMIO + 0x48 and c.a.trap in ((5, c.address), (7, c.address)), diffs)
    pa = c.sa.translate(c.address, c.a.priv)
    in_vault = pa is not None and VAULT <= pa < VAULT + 0x1000
    return when(in_vault and c.name in LOADS and diffs == {f"x{c.insn.rd}"} and c.after("b", f"x{c.insn.rd}") == 0, diffs)


@rule("DEV-ISA-002", ISA_VM, SPEC)
def reserved_pmpcfg(c: Context, diffs: set[str]) -> set[str]:
    """Stage3Isa stores the reserved bits 5 and 6 and the reserved combination R=0, W=1."""

    def legal(cfg: int) -> int:
        return cfg & 0x9D if cfg & 3 == 2 else cfg & 0x9F

    written = c.after("a", "pmpcfg0").to_bytes(8, "little")
    return when(diffs == {"pmpcfg0"} and bytes(map(legal, written)) == c.after("b", "pmpcfg0").to_bytes(8, "little"), diffs)


@rule("DEV-ISA-005b", ISA_VM, SPEC)
def misaligned_jump(c: Context, diffs: set[str]) -> set[str]:
    """In Stage3Isa a jump to an address that is not a multiple of 4 succeeds."""
    target = c.after("a", "pc")
    return when(c.name in BRANCHES | {"jal", "jalr"} and target % 4 != 0 and c.traps("b", 0) and c.b.trap[1] == target, diffs)


@rule("DEV-ISA-006", ISA_VM, SPEC)
def reserved_fence(c: Context, diffs: set[str]) -> set[str]:
    """In Stage3Isa every word with the opcode of `fence` is a `fence`."""
    return when(c.name == "misc-mem" and c.illegal("b"), diffs)


@rule("DEV-ISA-007", ISA_VM, SPEC, stop=False)
def interrupt_enable_stack(c: Context, diffs: set[str]) -> set[str]:
    """Traps and `mret` do not change MIE (bit 3) and MPIE (bit 7) in Stage3Isa."""
    before, after = c.sb.get("mstatus"), c.after("b", "mstatus")
    if c.b.trap:
        correct = after & 0x88 == (before & 0x08) << 4
    elif c.name == "mret":
        correct = after & 0x88 == 0x80 | (before & 0x80) >> 4
    else:
        correct = c.csr == "mstatus"
    return when("mstatus" in diffs and correct and (c.after("a", "mstatus") ^ after) & ~0x88 == 0, {"mstatus"})


@rule("DEV-ISA-007", ISA_VM, SPEC)
def interrupt_enable_read(c: Context, diffs: set[str]) -> set[str]:
    """`mstatus` is read after MIE or MPIE have become different."""
    reg = f"x{c.insn.rd}" if c.csr == "mstatus" else ""
    return when(reg in diffs and (c.after("a", reg) ^ c.after("b", reg)) & ~0x88 == 0, {reg})


@rule("DEV-ISA-008", ISA_VM, SPEC, stop=False)
def unmodelled_csr_write(c: Context, diffs: set[str]) -> set[str]:
    """`mscratch`, `mie` and `mip` do not exist in Stage3Isa: a write is ignored."""
    return diffs & {"mscratch", "mie", "mip"} & {c.csr}


@rule("DEV-ISA-008", ISA_VM, SPEC)
def unmodelled_csr_read(c: Context, diffs: set[str]) -> set[str]:
    """`mscratch`, `mie` and `mip` read 0 in Stage3Isa."""
    reg = f"x{c.insn.rd}" if c.csr in ("mscratch", "mie", "mip") else ""
    return when(reg in diffs and c.after("a", reg) == 0, {reg})


@rule("DEV-ISA-017", ISA_VM, SPEC)
def mepc_low_bits(c: Context, diffs: set[str]) -> set[str]:
    """Stage3Isa stores the low two bits of `mepc`."""
    return when(diffs == {"mepc"} and c.csr == "mepc" and c.after("a", "mepc") & ~3 == c.after("b", "mepc"), diffs)


@rule("DEV-ISA-017", ISA_VM, SPEC)
def mret_to_reserved_mode(c: Context, diffs: set[str]) -> set[str]:
    """`mret` with MPP = 2 enters mode 2 in Stage3Isa."""
    return when(c.name == "mret" and "priv" in diffs and c.after("a", "priv") == 2, diffs)


@rule("DEV-VM-001", ISA_VM)
def small_instruction_set(c: Context, diffs: set[str]) -> set[str]:
    """Instructions that the emulator does not have."""
    missing = {"divu", "remu", "slliw", "srliw", "sraiw", "subw", "sllw", "srlw", "sraw", "csrrsi", "csrrci", "sfence.vma"}
    return when(c.name in missing and c.illegal("b") and c.retires("a", c.csr), diffs)


@rule("DEV-VM-002", ISA_VM)
def no_supervisor_mode(c: Context, diffs: set[str]) -> set[str]:
    """`mret` with MPP = 1 enters U-mode in the emulator."""
    return when(c.name == "mret" and "priv" in diffs and c.after("a", "priv") == 1 and c.after("b", "priv") == 0, diffs)


@rule("DEV-VM-003", ISA_VM)
def no_address_translation(c: Context, diffs: set[str]) -> set[str]:
    """The emulator stores `satp` but does not translate."""
    return when(c.a.priv == 0 and c.sa.get("satp") >> 60 != 0, diffs)


@rule("DEV-VM-004", ISA_VM)
def larger_uart(c: Context, diffs: set[str]) -> set[str]:
    """The UART of the emulator is 4 KiB large, takes every width and has registers that read back."""
    if c.address is None or c.b.trap is not None:
        return set()
    width = LOADS.get(c.name) or STORES[c.name]
    return when(UART < c.address + width and c.address < UART + 0x1000, diffs)


@rule("DEV-VM-005", ISA_VM)
def csrs_that_read_0(c: Context, diffs: set[str]) -> set[str]:
    """`misa` and `minstret` read 0 in the emulator."""
    reg = f"x{c.insn.rd}" if c.csr in ("misa", "minstret") else ""
    return when(reg in diffs and c.after("b", reg) == 0, {reg})


@rule("DEV-VM-006", ISA_VM, stop=False)
def breakpoint_tval(c: Context, diffs: set[str]) -> set[str]:
    """`ebreak` puts the address of the instruction into `mtval` in the emulator, and 0 in Stage3Isa."""
    return when(c.name == "ebreak" and c.a.trap == (3, 0) and c.b.trap == (3, c.b.pc), diffs & {"trap", "mtval"})


@rule("DEV-VM-006", ISA_VM)
def breakpoint_tval_read(c: Context, diffs: set[str]) -> set[str]:
    """`mtval` is read or changed after an `ebreak`."""
    if c.csr != "mtval":
        return set()
    return when(c.sa.get("mtval") == 0 != c.sb.get("mtval"), diffs & {"mtval", f"x{c.insn.rd}"})


# --- comparison ------------------------------------------------------------------------------------


@dataclass
class Divergence:
    program: Program
    pair: tuple[str, str]
    step: int
    items: list[str]
    lines: tuple[str, str]
    before: list[str]  # the last lines of the first trace that agree

    def report(self) -> str:
        width = max(map(len, self.pair))

        def show(line: str) -> str:
            fields = line.split()
            if fields[0] == "end":
                return line
            text = disassemble(int(fields[1], 16), int(fields[0], 16)) if fields[1] != "-" else "(no instruction fetched)"
            return f"{line}    # {text}"

        lines = [f"{self.pair[0]} and {self.pair[1]} differ in program {self.program.name}, step {self.step}, in {', '.join(self.items)}:"]
        lines += [f"  {'':{width}}  {show(line)}" for line in self.before]
        lines += [f"  {name:{width}}  {show(line)}" for name, line in zip(self.pair, self.lines)]
        return "\n".join(lines)


@dataclass
class Tally:
    steps: Counter = field(default_factory=Counter)  # pair: steps in which the machines agree
    rules: Counter = field(default_factory=Counter)  # (pair, name of the rule function): uses


def compare(program: Program, pair: tuple[str, str], ta: tuple[list[str], str], tb: tuple[list[str], str], tally: Tally) -> Divergence | None:
    (lines_a, end_a), (lines_b, end_b) = ta, tb
    if pair in PAIRS:
        rules = [r for r in RULES if pair in r.pairs]
    else:
        rules = [r for r in RULES if SPEC in r.pairs]
    sa, sb = State(program), State(program)
    known = 0  # steps that `sa` and `sb` include
    for n, (a, b) in enumerate(zip(lines_a, lines_b)):
        if a == b:
            continue
        for line_a, line_b in zip(lines_a[known:n], lines_b[known:n]):
            sa.apply(parse_step(line_a))
            sb.apply(parse_step(line_b))
        known = n
        step_a, step_b = parse_step(a), parse_step(b)
        c = Context(step_a, step_b, sa, sb, None if step_a.word is None else decode(step_a.word))
        open_items = c.differences()
        used = []
        for r in rules:
            if explained := r.explain(c, open_items) & open_items:
                open_items -= explained
                used.append(r)
        if open_items:
            return Divergence(program, pair, n, sorted(open_items), (a, b), lines_a[max(0, n - 6) : n])
        tally.rules.update((pair, r.explain.__name__) for r in used)
        if any(r.stop for r in used):
            tally.steps[pair] += n
            return None
    n = min(len(lines_a), len(lines_b))
    tally.steps[pair] += n
    totals_a, totals_b = (dict(item.split("=") for item in end.split()[2:]) for end in (end_a, end_b))
    items = [key for key in totals_a if key in totals_b and totals_a[key] != totals_b[key]]
    if end_a.split()[1] != end_b.split()[1] or len(lines_a) != len(lines_b):
        items.append("the end of the program")
    if items:
        rest = [(lines[n] if len(lines) > n else end) for lines, end in (ta, tb)]
        return Divergence(program, pair, n, items, (rest[0], rest[1]), lines_a[max(0, n - 6) : n])
    return None


# --- coverage --------------------------------------------------------------------------------------


class Coverage:
    """What the programs have executed, counted in one trace."""

    def __init__(self) -> None:
        self.counts: Counter = Counter()

    def add(self, lines: list[str]) -> None:
        counts = self.counts
        for line in lines:
            fields = line.split(" ", 4)
            word, priv = fields[1], fields[2]
            insn = decode(int(word, 16)) if word != "-" else None
            name = insn.name if insn else "no instruction" if word == "-" else "illegal word"
            if len(fields) > 3 and fields[3].startswith("trap="):
                counts[f"trap {fields[3][5:].split(':')[0]} in mode {priv}"] += 1
            else:
                counts[name] += 1


_NAMED_ENTRY = re.compile(r"^\| (DEV-[A-Z]+-\w+) \|", re.MULTILINE)


def unknown_entries(deviations: str) -> list[str]:
    """Entries that a rule refers to and that the text of DEVIATIONS.md does not have."""
    return sorted({r.entry for r in RULES} - set(_NAMED_ENTRY.findall(deviations)))
