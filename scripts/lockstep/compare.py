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

from generate import DRAM, DRAM_SIZE, LOCK, MMIO, NA4, NAPOT, TOR, UART, VAULT, A, D, Program, R, U, W, X
from rv64 import BRANCHES, CSR_NAMES, LOADS, MASK64, STORES, Insn, decode, disassemble, encode, sext

TRACE_HEADER = "# lockstep trace 1 "
MSTATUS_RESET = 0xA00001800
SFENCE_VMA_ALL = encode("sfence.vma")
EXCEPTIONS = {*range(10), 11, 12, 13, 15}  # the numbers that the specification gives to exceptions of this machine
MPRV, SUM, MXR, TVM, TW, TSR = (1 << bit for bit in range(17, 23))  # fields of `mstatus`
FAULTS = {X: (0, 1, 12), R: (4, 5, 13), W: (6, 7, 15)}  # address-misaligned, access fault and page fault of each kind of access
SSTATUS = 0x2000DE122  # the bits of `mstatus` that `sstatus` reads and writes in the SoC core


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
        # Translations that were used since the last full `sfence.vma`, so that a TLB can still hold them:
        # (level, page number): leaf entries
        self.used: dict[tuple[int, int], set[int]] = {}
        self.leaves: dict[int, tuple[int, int] | None] = {}  # results of `leaf` for the present page table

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
        if self.translated(step.priv):
            insn = None if step.word is None else decode(step.word)
            self.use(step.pc)  # also if the access is refused after the translation
            if insn and (width := LOADS.get(insn.name) or STORES.get(insn.name)):
                address = self.reg(insn.rs1) + insn.imm & MASK64
                self.use(address)
                self.use(address + width - 1 & MASK64)
        self.values |= {key: value for key, value in step.changes.items() if key not in ("pc", "priv", "uart")}
        if step.word == SFENCE_VMA_ALL and step.trap is None:
            self.used.clear()
        if any(key == "satp" or key[0] == "[" for key in step.changes):
            self.leaves.clear()

    def leaf(self, va: int) -> tuple[int, int] | None:
        """Level and value of the leaf entry for `va`."""
        page = va >> 12
        if page not in self.leaves:
            walk = self.walk(va)
            entry = walk[-1][1]
            self.leaves[page] = (3 - len(walk), entry) if entry & 1 and entry & 0xE else None
        return self.leaves[page]

    def use(self, va: int) -> None:
        if leaf := self.leaf(va):
            self.used.setdefault((leaf[0], va >> 12 + 9 * leaf[0]), set()).add(leaf[1])

    def used_for(self, va: int) -> list[tuple[int, int]]:
        return [(level, entry) for level in range(3) for entry in self.used.get((level, va >> 12 + 9 * level), ())]

    def translated(self, priv: int) -> bool:
        return priv != 3 and self.get("satp") >> 60 == 8

    def walk(self, va: int) -> list[tuple[int, int]]:
        """Address and value of the page-table entries that Sv39 reads for `va`, up to an invalid one or a leaf."""
        table = (self.get("satp") & (1 << 44) - 1) << 12
        found: list[tuple[int, int]] = []
        for level in (2, 1, 0):
            address = table + (va >> 12 + 9 * level & 0x1FF) * 8
            entry = self.dword(address)
            found.append((address, entry))
            if not entry & 1 or entry & 0xE:
                break
            table = (entry >> 10 & (1 << 44) - 1) << 12
        return found

    def translate(self, va: int, priv: int) -> int | None:
        """Physical address under Sv39 without any permission check, None if the walk does not end."""
        if not self.translated(priv):
            return va
        leaf = self.leaf(va)
        return None if leaf is None else self.physical(va, leaf)

    @staticmethod
    def physical(va: int, leaf: tuple[int, int]) -> int:
        offset = (1 << 12 + 9 * leaf[0]) - 1
        return (leaf[1] >> 10 & (1 << 44) - 1) << 12 & ~offset | va & offset

    # What the Lean models have to do with an access, written down a second time. A rule about page tables, PMP or
    # devices uses it, so that it cannot accept an unrelated error of a Lean model in the same step.

    def permits(self, leaf: tuple[int, int], kind: int, priv: int, mxr: bool) -> bool:
        level, entry = leaf
        if entry & (R | W) == W or entry >> 10 & (1 << 9 * level) - 1:  # reserved, or a superpage at a wrong address
            return False
        if priv == 0 and not entry & U or priv == 1 and entry & U and (kind == X or not self.get("mstatus") & SUM):
            return False
        wanted = {R: R | X if mxr else R, W: W, X: X}[kind]
        return bool(entry & wanted and entry & A and (kind != W or entry & D))

    def pmp_entry(self, address: int) -> tuple[int, int] | None:
        """Number and configuration of the PMP entry that decides about `address`."""
        word, low = address >> 2, 0
        for index, cfg in enumerate(self.get("pmpcfg0").to_bytes(8, "little")):
            top, mode = self.get(f"pmpaddr{index}"), cfg & 0x18
            size = top ^ top + 1 if mode == NAPOT else 0
            if low <= word < top if mode == TOR else mode in (NA4, NAPOT) and word | size == top | size:
                return index, cfg
            low = top
        return None

    def pmp_allows(self, pa: int, width: int, kind: int, priv: int) -> bool:
        """Every byte may be accessed, and an aligned doubleword is not split between two entries."""
        entries = [self.pmp_entry(pa + i) for i in range(width)]
        if width == 8 and pa % 8 == 0 and entries[0] != entries[4]:
            return False
        return all(priv == 3 if e is None else priv == 3 and not e[1] & LOCK or bool(e[1] & kind >> 1) for e in entries)

    def access(self, va: int, width: int, kind: int, priv: int, mxr: bool = False, leaf: tuple[int, int] | None = None) -> tuple[int | None, int]:
        """The cause of the trap, or None, and the physical address. `leaf` replaces the walk, as a TLB does."""
        misaligned, access_fault, page_fault = FAULTS[kind]
        pa, crosses = va, False
        if self.translated(priv):
            if leaf is None:
                if va + (1 << 38) & MASK64 >= 1 << 39:
                    return page_fault, 0
                if not all(in_ram(address, 8) and self.pmp_allows(address, 8, R, 1) for address, _ in self.walk(va)):
                    return access_fault, 0
                leaf = self.leaf(va)
            if leaf is None or not self.permits(leaf, kind, priv, mxr):
                return page_fault, 0
            pa, crosses = self.physical(va, leaf), va % 0x1000 + width > 0x1000
        if crosses:
            return misaligned if self.pmp_allows(pa, 1, kind, priv) else access_fault, pa
        device = kind != X and width == 1 and UART <= pa < UART + 8
        return None if self.pmp_allows(pa, width, kind, priv) and (device or in_ram(pa, width)) else access_fault, pa

    def load(self, pa: int, width: int) -> int:
        if not in_ram(pa, width):
            return 0x60 if pa == UART + 5 else 0
        low = pa & ~7
        return (self.dword(low) | self.dword(low + 8) << 64) >> 8 * (pa - low) & (1 << 8 * width) - 1


def in_ram(pa: int, width: int) -> bool:
    return DRAM <= pa and pa + width <= DRAM + DRAM_SIZE


# --- rules -----------------------------------------------------------------------------------------


@dataclass
class Context:
    """A step in which the traces `a` and `b` differ. `sa` and `sb` are the states before it."""

    a: Step
    b: Step
    sa: State
    sb: State
    insn: Insn | None
    number: int = 0  # of the step, from 0
    core: bool = False  # `a` is a trace of the SoC core

    def flipped(self) -> Context:
        return Context(self.b, self.a, self.sb, self.sa, self.insn, self.number)

    def side(self, side: str) -> tuple[Step, State]:
        return (self.a, self.sa) if side == "a" else (self.b, self.sb)

    def after(self, side: str, key: str) -> int:
        step, state = self.side(side)
        if key == "pc":
            return step.changes.get("pc", step.pc + 4 & MASK64)
        if key == "priv":
            return step.changes.get("priv", step.priv)
        return step.changes.get(key, -1 if key == "uart" else state.get(key))  # a byte 0 is not the same as no byte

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
    def width(self) -> int:
        return LOADS.get(self.name) or STORES.get(self.name) or 0

    @property
    def csr(self) -> str | None:
        return CSR_NAMES.get(self.insn.csr, "other") if self.name.startswith("csrr") else None

    def traps(self, side: str, cause: int) -> bool:
        """The step is this trap, and nothing has changed that a trap does not change."""
        step = self.a if side == "a" else self.b
        return step.trap is not None and step.trap[0] == cause and set(step.changes) <= {"pc", "priv", "mstatus", "mepc", "mcause", "mtval"}

    def possible(self, side: str) -> bool:
        """The step changes only what its instruction can change, and a trap does what a trap has to do. No rule
        accepts anything else, neither from the Lean model (`a`) nor from the reference (`b`)."""
        step, state = self.side(side)
        insn = None if step.word is None else decode(step.word)
        name = insn.name if insn else ""
        if step.changes.get("priv", 0) not in (0, 1, 3):
            return False
        written = {key for key in step.changes if key.startswith(("[", "uart"))} if name in STORES or name == "pp.zeroize" else set()
        if step.trap is not None:
            if side == "a":
                written = set()
                if state.get("mtvec") == 0:  # DEV-ISA-016
                    return not step.changes
            # In the reference, the part of a store in front of the address that faults can be carried out.
            status = state.get("mstatus") & ~0x1800 | step.priv << 11
            if side == "b":
                status = status & ~0x88 | (status & 0x08) << 4
            cause, tval = step.trap
            entry = {"pc": state.get("mtvec") & ~3, "priv": 3, "mstatus": status, "mepc": step.pc, "mcause": cause, "mtval": tval}
            return set(step.changes) - written <= entry.keys() and all(self.after(side, key) == value for key, value in entry.items())
        if insn is None:
            return False
        allowed = {f"x{insn.rd}"} - {"x0"} if name not in STORES and name not in BRANCHES else set()
        if name in BRANCHES or name in ("jal", "jalr"):
            allowed |= {"pc"}
        elif name in ("mret", "sret"):
            allowed |= {"pc", "priv", "mstatus"}
        elif name.startswith("csrr"):
            csr = CSR_NAMES.get(insn.csr, "other")
            allowed |= {"mstatus" if csr == "sstatus" else csr}
        return set(step.changes) - written <= allowed

    def fetches(self, side: str, leaf: tuple[int, int] | None = None) -> bool:
        """The fetch does what `State.access` says."""
        step, state = self.side(side)
        cause, pa = state.access(step.pc, 4, X, step.priv, leaf=leaf)
        if cause is not None:
            return step.word is None and step.trap == (cause, step.pc)
        return step.word == state.load(pa, 4)

    def accesses(self, side: str, priv: int | None = None, mxr: bool = False, leaf: tuple[int, int] | None = None) -> bool:
        """The load or store does what `State.access` says, and nothing else."""
        step, state = self.side(side)
        va, width, store = self.address, self.width, self.name in STORES
        priv = step.priv if priv is None else priv
        cause, pa = state.access(va, width, W if store else R, priv, mxr, leaf)
        if cause is not None or step.trap is not None:
            return step.trap == (cause, va)
        if not store:
            value = 0 if self.core and side == "a" and priv != 3 and VAULT <= pa < VAULT + 0x1000 else state.load(pa, width)
            if not self.name.endswith("u"):
                value = sext(value, 8 * width) & MASK64
            return self.insn.rd == 0 or self.after(side, f"x{self.insn.rd}") == value
        data, low = state.reg(self.insn.rs2) & (1 << 8 * width) - 1, pa & ~7
        if not in_ram(pa, width):
            return set(step.changes) == ({"uart"} if pa == UART else set()) and self.after(side, "uart") in (-1, data)
        shift = 8 * (pa - low)
        new = (state.dword(low) | state.dword(low + 8) << 64) & ~((1 << 8 * width) - 1 << shift) | data << shift
        expected = {f"[{low:x}]": new & MASK64, f"[{low + 8:x}]": new >> 64}
        return set(step.changes) <= expected.keys() and all(self.after(side, key) == value for key, value in expected.items())

    def written(self, side: str) -> int:
        """What a CSR instruction writes, before the register changes it. For `sstatus` it is the value of `mstatus`."""
        _, state = self.side(side)
        name, source = self.name, self.insn.rs1
        old, mask = (state.get("mstatus"), SSTATUS) if self.csr == "sstatus" else (state.get(self.csr), MASK64)
        operand = source if name.endswith("i") else state.reg(source)
        value = operand if name.startswith("csrrw") else old & mask | operand if name.startswith("csrrs") else old & mask & ~operand
        return old & ~mask | value & mask

    def illegal(self, side: str) -> bool:
        return self.traps(side, 2) and self.side(side)[0].trap[1] == self.side(side)[0].word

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
# The rules with these pairs say where a Lean model is known to differ from the specification, so they are needed
# for a machine that follows it: the simulator of the Sail model, or any other trace, which is compared with lean-isa.
SPEC = ("lean-isa", "specification")
SPEC_SOC = ("lean-soc", "specification")
SPECS = (SPEC, SPEC_SOC)
SAIL_PAIRS = {("lean-isa", "sail"): SPEC, ("lean-soc", "sail"): SPEC_SOC}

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
    if c.csr not in ("sstatus", "stvec", "sscratch", "sepc", "scause", "stval") or c.after("a", f"x{c.insn.rd}") != 0:
        return set()
    return when(c.retires("a") and c.retires("b", c.csr, "mstatus" if c.csr == "sstatus" else None), diffs)


@rule("DEV-ISA-022", ISA_SOC)
def devices_and_vault_gate(c: Context, diffs: set[str]) -> set[str]:
    """The MAC unit and the zeroizer in M-mode, and the vault that reads 0 below M-mode."""
    if c.address is None:
        return set()
    if c.a.priv == 3:
        slot = f"[{VAULT + (c.sb.reg(c.insn.rs2) & 0xFF8):x}]" if c.address == MMIO + 0x40 else None
        changes = {f"x{c.insn.rd}"} if c.name == "ld" else {slot}
        in_window = c.name in ("ld", "sd") and MMIO <= c.address < MMIO + 0x48 and c.a.trap in ((5, c.address), (7, c.address))
        return when(in_window and c.b.trap is None and set(c.b.changes) <= changes, diffs)
    pa = c.sa.translate(c.address, c.a.priv)
    in_vault = pa is not None and VAULT <= pa < VAULT + 0x1000
    return when(in_vault and c.name in LOADS and diffs == {f"x{c.insn.rd}"} and c.after("b", f"x{c.insn.rd}") == 0, diffs)


@rule("DEV-ISA-002", ISA_VM, *SPECS)
def reserved_pmpcfg(c: Context, diffs: set[str]) -> set[str]:
    """Stage3Isa stores the reserved bits 5 and 6 and the reserved combination R=0, W=1."""

    def legal(cfg: int) -> set[int]:
        """Without R and W, and also without X in the Sail model."""
        return {cfg & 0x9D, cfg & 0x98} if cfg & 3 == 2 else {cfg & 0x9F}

    if diffs != {"pmpcfg0"} or c.csr != "pmpcfg0":
        return set()
    old, new, a, b = (v.to_bytes(8, "little") for v in (c.sa.get("pmpcfg0"), c.written("a"), c.after("a", "pmpcfg0"), c.after("b", "pmpcfg0")))
    return when(all(x == (o if o & LOCK else n) and y in legal(x) for o, n, x, y in zip(old, new, a, b)), diffs)


@rule("DEV-ISA-005b", ISA_VM, *SPECS)
def misaligned_jump(c: Context, diffs: set[str]) -> set[str]:
    """In Stage3Isa a jump to an address that is not a multiple of 4 succeeds."""
    if c.name not in BRANCHES | {"jal", "jalr"} or c.after("a", "pc") % 4 == 0:
        return set()
    link = {} if c.name in BRANCHES or c.insn.rd == 0 else {f"x{c.insn.rd}": c.a.pc + 4 & MASK64}
    jumps = c.a.trap is None and set(c.a.changes) <= {"pc", *link} and all(c.after("a", key) == value for key, value in link.items())
    return when(jumps and c.traps("b", 0) and c.b.trap[1] == c.after("a", "pc"), diffs)


@rule("DEV-ISA-006", ISA_VM, *SPECS)
def reserved_fence(c: Context, diffs: set[str]) -> set[str]:
    """In Stage3Isa every word with the opcode of `fence` is a `fence`."""
    return when(c.name == "misc-mem" and c.a.trap is None and not c.a.changes and c.illegal("b"), diffs)


@rule("DEV-ISA-007", ISA_VM, *SPECS, stop=False)
def interrupt_enable_stack(c: Context, diffs: set[str]) -> set[str]:
    """Traps and `mret` do not change MIE (bit 3) and MPIE (bit 7) in Stage3Isa."""
    if "mstatus" not in diffs:
        return set()
    old, before, a, b = c.sa.get("mstatus"), c.sb.get("mstatus"), c.after("a", "mstatus"), c.after("b", "mstatus")
    if c.b.trap:
        correct = b & 0x88 == (before & 0x08) << 4 and a & 0x88 == old & 0x88
    elif c.name == "mret":
        correct = b & 0x88 == 0x80 | (before & 0x80) >> 4 and a & 0x88 == old & 0x88
    else:
        correct = c.csr in ("mstatus", "sstatus") and all(c.after(side, "mstatus") & 0x88 == c.written(side) & 0x88 for side in "ab")
    return when(correct and (a ^ b) & ~0x88 == 0, {"mstatus"})


@rule("DEV-ISA-007", ISA_VM, *SPECS)
def interrupt_enable_read(c: Context, diffs: set[str]) -> set[str]:
    """`mstatus` is read after MIE or MPIE have become different."""
    reg = f"x{c.insn.rd}" if c.csr == "mstatus" else ""
    return when(reg in diffs and c.after("a", reg) == c.sa.get("mstatus") and (c.after("a", reg) ^ c.after("b", reg)) & ~0x88 == 0, {reg})


UNMODELLED = {"mscratch", "mie", "mip", "medeleg", "mideleg", "mcounteren", "scounteren", "menvcfg", "senvcfg"}


@rule("DEV-ISA-008", ISA_VM, *SPECS, stop=False)
def unmodelled_csr_write(c: Context, diffs: set[str]) -> set[str]:
    """`mscratch`, `mie`, `mip`, `medeleg` and five more do not exist in Stage3Isa: a write is ignored."""
    return diffs & UNMODELLED & {c.csr}


@rule("DEV-ISA-008", ISA_VM, *SPECS)
def unmodelled_csr_read(c: Context, diffs: set[str]) -> set[str]:
    """`mscratch`, `mie`, `mip`, `medeleg` and five more read 0 in Stage3Isa."""
    reg = f"x{c.insn.rd}" if c.csr in UNMODELLED else ""
    return when(reg in diffs and c.after("a", reg) == 0, {reg})


@rule("DEV-ISA-017", ISA_VM, *SPECS)
def mepc_low_bits(c: Context, diffs: set[str]) -> set[str]:
    """Stage3Isa stores the low two bits of `mepc`."""
    return when(diffs == {"mepc"} and c.csr == "mepc" and c.after("a", "mepc") == c.written("a") and c.after("b", "mepc") == c.written("a") & ~3, diffs)


@rule("DEV-ISA-017", ISA_VM)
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


@rule("DEV-ISA-009", SPEC_SOC)
def custom_0_in_the_core(c: Context, diffs: set[str]) -> set[str]:
    """`pp.mac61` and `pp.zeroize` exist only in the SoC core."""
    return custom_0(c.flipped(), diffs)


@rule("DEV-ISA-022", SPEC_SOC)
def devices_in_the_core(c: Context, diffs: set[str]) -> set[str]:
    """The MAC unit, the zeroizer and the check for the vault exist only in the SoC core."""
    return devices_and_vault_gate(c.flipped(), diffs)


@rule("DEV-ISA-007", SPEC_SOC)
def interrupt_enable_after_sret(c: Context, diffs: set[str]) -> set[str]:
    """`sret` does not change SIE (bit 1) and SPIE (bit 5) in the SoC core."""
    old, before, a, b = c.sa.get("mstatus"), c.sb.get("mstatus"), c.after("a", "mstatus"), c.after("b", "mstatus")
    correct = b & 0x22 == 0x20 | (before & 0x20) >> 4 and a & 0x22 == old & 0x22 and (a ^ b) & ~0x22 == (old ^ before) & 0x88  # MIE and MPIE differ after traps
    return when(c.name == "sret" and diffs == {"mstatus"} and correct, diffs)


@rule("DEV-ISA-007", *SPECS)
def status_bits_without_effect(c: Context, diffs: set[str]) -> set[str]:
    """MPRV, MXR, TVM, TW and TSR have no effect in the Lean models."""
    status, priv = c.sb.get("mstatus"), c.b.priv
    if c.address is not None:
        mode, mxr = status >> 11 & 3 if priv == 3 and status & MPRV else priv, bool(status & MXR)
        return when((mode != priv or mxr) and c.accesses("a") and c.accesses("b", mode, mxr), diffs)
    refused = status & TVM and (c.csr == "satp" or c.name == "sfence.vma") or status & TW and c.name == "wfi" or status & TSR and c.name == "sret"
    if c.name == "sret":
        old = c.sa.get("mstatus")
        returned = {"pc": c.sa.get("sepc"), "priv": old >> 8 & 1, "mstatus": old & ~0x100}
        refused = refused and set(c.a.changes) <= returned.keys() and all(c.after("a", key) == value for key, value in returned.items())
    if c.csr == "satp" and (c.insn.rd and c.after("a", f"x{c.insn.rd}") != c.sa.get("satp") or c.after("a", "satp") != c.written("a")):
        return set()
    return when(priv == 1 and refused and c.a.trap is None and c.illegal("b"), diffs)


def refused_entry(c: Context, wrong: Callable[[int], bool]) -> bool:
    """`b` raises a page fault for an address whose page walk reads an entry that is `wrong`, and `a` does what the
    page tables say without this check."""
    if c.b.trap is None or c.b.trap[0] not in (12, 13, 15) or not c.sb.translated(c.b.priv):
        return False
    if not (c.fetches("a") if c.b.trap[0] == 12 else c.address is not None and c.accesses("a")):
        return False
    return any(entry & 1 and wrong(entry) for _, entry in c.sb.walk(c.b.trap[1]))


@rule("DEV-ISA-003", *SPECS)
def reserved_entry_bits(c: Context, diffs: set[str]) -> set[str]:
    """Stage3Isa ignores the bits 54 to 63 of a page-table entry."""
    return when(refused_entry(c, lambda entry: entry >> 54 != 0), diffs)


@rule("DEV-ISA-004", *SPECS)
def flags_of_a_non_leaf_entry(c: Context, diffs: set[str]) -> set[str]:
    """Stage3Isa ignores D, A and U in a non-leaf page-table entry."""
    return when(refused_entry(c, lambda entry: entry & 0xE == 0 and entry & 0xD0 != 0), diffs)


@rule("DEV-ISA-005a", *SPECS)
def access_across_a_page(c: Context, diffs: set[str]) -> set[str]:
    """Stage3Isa refuses a misaligned access that crosses a page under Sv39."""
    if c.address is None or not c.sa.translated(c.a.priv) or c.address % 0x1000 + c.width <= 0x1000:
        return set()
    return when(c.traps("a", 4 if c.name in LOADS else 6) and c.accesses("a"), diffs)


@rule("DEV-ISA-008", *SPECS)
def absent_csr(c: Context, diffs: set[str]) -> set[str]:
    """An access to a CSR that does not exist is no illegal instruction in Stage3Isa. It reads 0 and writes nothing."""
    if c.csr not in ("cycle", "merasure", "mtoggle", "other") or not c.retires("a") or not c.illegal("b"):
        return set()
    allowed = c.a.priv >= c.insn.csr >> 8 & 3 and (c.insn.csr >> 10 != 3 or not c.name.startswith("csrrw") and c.insn.rs1 == 0)
    counter = c.core and c.csr in ("merasure", "mtoggle")  # DEV-ISA-009
    return when(allowed and (counter or c.after("a", f"x{c.insn.rd}") == 0 or c.insn.rd == 0), diffs)


@rule("DEV-ISA-013", *SPECS)
def m_in_misa(c: Context, diffs: set[str]) -> set[str]:
    """`misa` does not report M in Stage3Isa."""
    reg = f"x{c.insn.rd}" if c.csr == "misa" else ""
    return when(diffs == {reg} and c.after("a", reg) ^ c.after("b", reg) == 1 << 12, diffs)


@rule("DEV-ISA-016", *SPECS)
def trap_without_handler(c: Context, diffs: set[str]) -> set[str]:
    """A trap stops Stage3Isa if `mtvec` is 0."""
    return when(c.sa.get("mtvec") == 0 and c.a.trap is not None and c.a.trap == c.b.trap and not c.a.changes and c.after("b", "pc") == 0, diffs)


# The bits of `mstatus` that can be written in a machine with S-mode and without F, V and big-endian modes: SIE, MIE,
# SPIE, MPIE, SPP, MPP, MPRV, SUM, MXR, TVM, TW and TSR.
MSTATUS_FIELDS = 0x7E19AA


@rule("DEV-ISA-017", *SPECS)
def unsupported_mode(c: Context, diffs: set[str]) -> set[str]:
    """The Lean models store an unsupported mode in `satp`, `mtvec` and `stvec`."""
    if c.csr not in ("satp", "mtvec", "stvec") or diffs != {c.csr} or c.after("a", c.csr) != c.written("a"):
        return set()
    a, b, old = c.after("a", c.csr), c.after("b", c.csr), c.sb.get(c.csr)
    return when(a >> 60 not in (0, 8) and b == old if c.csr == "satp" else a & 2 != 0 and b == a & ~3 | old & 3, diffs)


@rule("DEV-ISA-017", *SPECS)
def read_only_status_bits(c: Context, diffs: set[str]) -> set[str]:
    """The Lean models store the bits of `mstatus` that a machine without F, V and big-endian modes does not have, and MPP = 2."""
    if c.csr not in ("mstatus", "sstatus") or diffs != {"mstatus"} or c.after("a", "mstatus") != c.written("a"):
        return set()
    correct = c.sb.get("mstatus") & ~MSTATUS_FIELDS | c.written("b") & MSTATUS_FIELDS
    if correct >> 11 & 3 == 2:
        correct &= ~0x1800
    return when(c.after("b", "mstatus") == correct, diffs)


@rule("DEV-ISA-017", SPEC_SOC)
def sepc_low_bits(c: Context, diffs: set[str]) -> set[str]:
    """The SoC core stores the low two bits of `sepc`."""
    return when(diffs == {"sepc"} and c.csr == "sepc" and c.after("a", "sepc") == c.written("a") and c.after("b", "sepc") == c.written("a") & ~3, diffs)


@rule("DEV-ISA-018", *SPECS)
def counters(c: Context, diffs: set[str]) -> set[str]:
    """`mcycle` and `minstret` are the same counter in Stage3Isa: the number of this step, from 1."""
    reg = f"x{c.insn.rd}" if c.csr in ("mcycle", "minstret") else ""
    return when(reg in diffs and c.after("a", reg) == c.number + 1, {reg})


@rule("DEV-ISA-019", *SPECS)
def old_translation(c: Context, diffs: set[str]) -> set[str]:
    """The Lean models have no TLB. The reference uses a translation that it has used before, and no `sfence.vma` followed."""
    if not c.sb.translated(c.b.priv):
        return set()
    if "word" in diffs:
        return when(c.fetches("a") and any(c.fetches("b", leaf) for leaf in c.sb.used_for(c.b.pc)), diffs)
    if c.address is None or not c.accesses("a"):
        return set()
    if c.address % 0x1000 + c.width > 0x1000:  # the reference translates two parts
        return when(any(c.sb.used_for(va) for va in (c.address, c.address + c.width - 1 & MASK64)), diffs)
    return when(any(c.accesses("b", leaf=leaf) for leaf in c.sb.used_for(c.address)), diffs)


@rule("DEV-ISA-024", *SPECS)
def part_that_faults(c: Context, diffs: set[str]) -> set[str]:
    """After a fault in the middle of a misaligned access, `mtval` is the start of the access in Stage3Isa."""
    if c.address is None or c.a.trap is None or c.b.trap is None or not c.accesses("a"):
        return set()
    same = c.a.trap[0] == c.b.trap[0] and c.address < c.b.trap[1] < c.address + c.width
    return when(same and diffs == {"trap", "mtval"}, diffs)


@rule("DEV-ISA-025", *SPECS)
def unsupported_cause(c: Context, diffs: set[str]) -> set[str]:
    """The Lean models store a value in `mcause` and `scause` that is not the number of a trap."""
    if c.csr not in ("mcause", "scause") or diffs != {c.csr} or c.after("a", c.csr) != c.written("a"):
        return set()
    return when(c.after("a", c.csr) not in EXCEPTIONS and c.after("b", c.csr) == c.sb.get(c.csr), diffs)


@rule("DEV-ISA-026", *SPECS)
def return_with_mprv(c: Context, diffs: set[str]) -> set[str]:
    """`mret` and `sret` to a lower mode do not clear MPRV in the Lean models."""
    if c.name not in ("mret", "sret") or diffs != {"mstatus"} or c.after("b", "priv") == 3:
        return set()
    a, b, enables = c.after("a", "mstatus"), c.after("b", "mstatus"), 0x88 if c.name == "mret" else 0xAA
    return when(a & MPRV and c.sb.get("mstatus") & MPRV and (a ^ b) & ~enables == MPRV, diffs)


@rule("DEV-SAIL-001", *SPECS)
def uart_region(c: Context, diffs: set[str]) -> set[str]:
    """In the simulator the whole page of the UART is memory."""
    if c.address is None or c.b.trap is not None or not c.accesses("a"):
        return set()
    pa = c.sb.translate(c.address, c.b.priv)
    in_page = pa is not None and UART < pa + c.width and pa < UART + 0x1000
    return when(in_page and (pa, c.name) != (UART, "sb"), diffs)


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
    rules = [r for r in RULES if (pair if pair in PAIRS else SAIL_PAIRS.get(pair, SPEC)) in r.pairs]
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
        c = Context(step_a, step_b, sa, sb, None if step_a.word is None else decode(step_a.word), n, pair[0] == "lean-soc")
        open_items = c.differences()
        used = []
        for r in rules if pair in PAIRS or not open_items or c.possible("a") and c.possible("b") else ():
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
