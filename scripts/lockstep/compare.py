"""Compares two traces of the same program and explains the differences that are accepted.

A difference is accepted only if a rule in `RULES` covers it, and every rule names its entry in
`isa/DEVIATIONS.md`. Most rules end the comparison of that program, because the machines are in
different states from then on.
"""
from __future__ import annotations

import itertools
import re
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field

from generate import DRAM, DRAM_SIZE, LOCK, MMIO, MPRV, MXR, NA4, NAPOT, PMP_R, PMP_W, SUM, TOR, UART, VAULT, A, D, Program, R, U, W, X
from rv64 import BRANCHES, CSR_NAMES, LOADS, MASK64, STORES, Insn, csr_exists, decode, disassemble, encode, sext

TRACE_HEADER = "# lockstep trace 1 "
MSTATUS_RESET = 0xA00001800
SFENCE_VMA_ALL = encode("sfence.vma")
EXCEPTIONS = {*range(10), 11, 12, 13, 15}  # the numbers that the specification gives to exceptions of this machine
FAULTS = {X: (0, 1, 12), R: (4, 5, 13), W: (6, 7, 15)}  # address-misaligned, access fault and page fault of each kind of access
SSTATUS = 0x2000DE122  # the bits of `mstatus` that `sstatus` reads and writes
MSTATUS_FIELDS = 0x7E19AA  # the bits of `mstatus` that can be written
MISA = 1 << 63 | sum(1 << ord(letter) - ord("A") for letter in "IMSU")
MODELS = ("lean-isa", "lean-soc", "soc-wasm", "vm-rv64-emu")  # a machine with another name is a reference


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
    """One line of a trace. `changes` has the keys pc, priv, x1.., [address], uart and CSR names. If the machine sends several
    bytes in one step, each of them has its own key."""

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
            while key.startswith("uart") and key in changes:
                key += " again"
            changes[key] = int(value, 16)
    return Step(int(pc, 16), None if word == "-" else int(word, 16), int(priv), trap, changes)


class State:
    """The machine state that follows from the program and the trace so far."""

    def __init__(self, program: Program, machine: str) -> None:
        self.program = program
        self.emulator = machine == "vm-rv64-emu"  # has another UART and no address translation
        self.core = machine in ("lean-soc", "soc-wasm")  # has devices and a check for the vault
        self.reference = machine not in MODELS  # `sail.py` describes it
        self.uart: dict[int, int] = {}  # what a load reads from the UART, if it is not what the UART of the models has
        # The counters are not part of a trace. Their values are the ones that the next instruction reads.
        self.values: dict[str, int] = {"mstatus": MSTATUS_RESET, "misa": 0 if self.emulator else MISA, "mcycle": 1, "minstret": 1}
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
        insn = None if step.word is None else decode(step.word)
        width = LOADS.get(insn.name) or STORES.get(insn.name) or 0 if insn else 0
        if self.emulator and insn and insn.name in STORES and step.trap is None:
            first = self.reg(insn.rs1) + insn.imm - UART & MASK64
            self.uart |= {first + i: byte for i, byte in enumerate(self.reg(insn.rs2).to_bytes(8, "little")[:width]) if 0 < first + i < 8}
        if self.reference:
            self.uart |= {int(key.split()[0][5:] or "0", 16): value for key, value in step.changes.items() if key.startswith("uart")}
        # A translation is used also if the access is refused after it.
        if self.translated(step.priv):
            self.use(step.pc)
        if width and self.translated(self.mode(step.priv)):
            address = self.reg(insn.rs1) + insn.imm & MASK64
            self.use(address)
            self.use(address + width - 1 & MASK64)
        counters = {csr: self.counted(csr, step, insn) for csr in ("mcycle", "minstret")}
        self.values |= counters | {key: value for key, value in step.changes.items() if key not in ("pc", "priv") and not key.startswith("uart")}
        if step.word == SFENCE_VMA_ALL and step.trap is None:
            self.used.clear()
        if any(key == "satp" or key[0] == "[" for key in step.changes):
            self.leaves.clear()

    def counted(self, csr: str, step: Step, insn: Insn | None) -> int:
        """The counter `csr` after the step. `mcycle` counts every step, and `minstret` those that do not trap. A write to
        `minstret` replaces the count of the instruction that writes, and one to `mcycle` does not."""
        writes = insn and step.trap is None and CSR_NAMES.get(insn.csr) == csr and (insn.name.startswith("csrrw") or insn.rs1 != 0)
        if csr == "minstret" and (writes or step.trap is not None):
            return self.written(insn) if writes else self.get(csr)
        return (self.written(insn) if writes else self.get(csr)) + 1 & MASK64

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
        return priv != 3 and self.get("satp") >> 60 == 8 and not self.emulator

    def walk(self, va: int) -> list[tuple[int, int]]:
        """Address and value of the page-table entries that Sv39 reads for `va`, up to one that is invalid or reserved, or a leaf."""
        table = (self.get("satp") & (1 << 44) - 1) << 12
        found: list[tuple[int, int]] = []
        for level in (2, 1, 0):
            address = table + (va >> 12 + 9 * level & 0x1FF) * 8
            entry = self.dword(address)
            found.append((address, entry))
            if not entry & 1 or entry & 0xE or reserved(entry):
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

    # What the models have to do with an access and with a CSR, written down a second time. A rule uses it, so that it
    # cannot accept an unrelated error of a model in the same step.

    def mode(self, priv: int) -> int:
        """The mode whose rights a load or store in the mode `priv` has."""
        status = self.get("mstatus")
        return status >> 11 & 3 if priv == 3 and status & MPRV else priv

    def permits(self, leaf: tuple[int, int], kind: int, priv: int) -> bool:
        level, entry = leaf
        if reserved(entry) or entry >> 10 & (1 << 9 * level) - 1:  # or a superpage at a wrong address
            return False
        if priv == 0 and not entry & U or priv == 1 and entry & U and (kind == X or not self.get("mstatus") & SUM):
            return False
        wanted = {R: R | X if self.get("mstatus") & MXR else R, W: W, X: X}[kind]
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
        """Every byte may be accessed, and an aligned access is not split between two entries. For the reference that includes
        the pieces of 5, 6 and 7 bytes whose address is a multiple of their width."""
        entries = [self.pmp_entry(pa + i) for i in range(width)]
        if pa % width == 0 and len(set(entries)) > 1:
            return False
        return all(priv == 3 if e is None else priv == 3 and not e[1] & LOCK or bool(e[1] & kind >> 1) for e in entries)

    def pieces(self, va: int, width: int, priv: int) -> list[tuple[int, int]]:
        """Address and width of the accesses that the machine carries out for one instruction. The reference makes two of
        one that crosses a page under Sv39, and the models refuse it."""
        first = 0x1000 - va % 0x1000
        if self.reference and self.translated(priv) and first < width:
            return [(va, first), (va + first & MASK64, width - first)]
        return [(va, width)]

    def access(self, va: int, width: int, kind: int, priv: int, leaf: tuple[int, int] | None = None) -> tuple[int | None, int, int]:
        """The cause of the trap, or None, the physical address, and the `mtval` of the trap. `leaf` replaces the walk, as a
        TLB does."""
        misaligned, access_fault, page_fault = FAULTS[kind]
        pa = va
        if self.translated(priv):
            if leaf is None:
                if va + (1 << 38) & MASK64 >= 1 << 39:
                    return page_fault, 0, va
                if not all(in_ram(address, 8) and self.pmp_allows(address, 8, R, 1) for address, _ in self.walk(va)):
                    return access_fault, 0, va
                leaf = self.leaf(va)
            if leaf is None or not self.permits(leaf, kind, priv):
                return page_fault, 0, va
            pa = self.physical(va, leaf)
            if va % 0x1000 + width > 0x1000:
                return misaligned if self.pmp_allows(pa, 1, kind, priv) else access_fault, pa, va
        memory = in_ram(pa, width) or self.reference and in_uart_page(pa, width) and kind != X
        device = kind != X and (in_uart_page(pa, width) if self.emulator else width == 1 and UART <= pa < UART + 8)
        if self.pmp_allows(pa, width, kind, priv):
            return None if memory or device else access_fault, pa, va
        # The first byte that PMP refuses. An access that is not completely in memory and an aligned one are refused as a whole.
        refused = [i for i in range(width) if not self.pmp_allows(pa + i, 1, kind, priv)] if memory and pa % width else [0]
        return access_fault, pa, va + refused[0] & MASK64

    def load(self, pa: int, width: int) -> int:
        if not in_ram(pa, width):
            ready = {} if self.reference else {5: 0x60}
            return int.from_bytes(bytes((self.uart | ready).get(i, 0) for i in range(pa - UART, pa - UART + width)), "little")
        low = pa & ~7
        return (self.dword(low) | self.dword(low + 8) << 64) >> 8 * (pa - low) & (1 << 8 * width) - 1

    def stored(self, pa: int, width: int, data: int) -> dict[str, int]:
        """What a trace shows after a store: the doublewords that it touches, also if they stay the same, or the bytes for the UART."""
        data &= (1 << 8 * width) - 1
        if in_ram(pa, width):
            low, shift = pa & ~7, 8 * (pa % 8)
            new = (self.dword(low) | self.dword(low + 8) << 64) & ~((1 << 8 * width) - 1 << shift) | data << shift
            return {f"[{low + 8 * i:x}]": new >> 64 * i & MASK64 for i in range(2 if pa % 8 + width > 8 else 1)}
        if self.reference and (pa, width) != (UART, 1):
            return {f"uart+{pa - UART + i:x}": byte for i, byte in enumerate(data.to_bytes(width, "little"))}
        return {"uart": data & 0xFF} if pa == UART else {}

    def written(self, insn: Insn) -> int:
        """What a CSR instruction writes, before the register changes it. For `sstatus` it is the value of `mstatus`."""
        csr = CSR_NAMES.get(insn.csr, "other")
        old, mask = (self.get("mstatus"), SSTATUS) if csr == "sstatus" else (self.get(csr), MASK64)
        operand = insn.rs1 if insn.name.endswith("i") else self.reg(insn.rs1)
        value = operand if insn.name.startswith("csrrw") else old & mask | operand if insn.name.startswith("csrrs") else old & mask & ~operand
        return old & ~mask | value & mask

    def legal(self, csr: str, value: int) -> int:
        """What the register holds after a write of `value`."""
        old = self.get(csr)
        if csr == "mstatus":
            new = old & ~MSTATUS_FIELDS | value & MSTATUS_FIELDS
            return new & ~0x1800 if new >> 11 & 3 == 2 else new
        if csr in ("mtvec", "stvec"):
            return value & ~3 | (old if value & 2 else value) & 3
        if csr in ("mepc", "sepc"):
            return value & ~3
        if csr == "satp":
            return value if value >> 60 in (0, 8) else old
        if csr in ("menvcfg", "senvcfg"):
            return value & 1
        locks = [*self.get("pmpcfg0").to_bytes(8, "little"), 0]
        if csr == "pmpcfg0":
            legal = [byte & (0x98 if byte & (PMP_R | PMP_W) == PMP_W else 0x9F) for byte in value.to_bytes(8, "little")]
            return int.from_bytes(bytes(lock if lock & LOCK else byte for lock, byte in zip(locks, legal)), "little")
        if csr.startswith("pmpaddr"):
            index = int(csr[7:])
            locked = locks[index] & LOCK or locks[index + 1] & (LOCK | 0x18) == LOCK | TOR
            return old if locked else value & (1 << 54) - 1
        return value


def reserved(entry: int) -> bool:
    """A page-table entry with W and without R, with one of the bits 54 to 63, or one that points to a table and has U, A or D."""
    return entry & (R | W) == W or entry >> 54 != 0 or entry & 0xE == 0 and entry & (U | A | D) != 0


def in_ram(pa: int, width: int) -> bool:
    return DRAM <= pa and pa + width <= DRAM + DRAM_SIZE


def in_vault(pa: int) -> bool:
    return VAULT <= pa < VAULT + 0x1000


def in_uart_page(pa: int, width: int) -> bool:
    return UART <= pa and pa + width <= UART + 0x1000


# --- rules -----------------------------------------------------------------------------------------


@dataclass
class Context:
    """A step in which the traces `a` and `b` differ. `sa` and `sb` are the states before it."""

    a: Step
    b: Step
    sa: State
    sb: State
    insn: Insn | None
    end: str = ""  # the word behind `end`, if `b` is the last step of its trace

    def flipped(self) -> Context:
        return Context(self.b, self.a, self.sb, self.sa, self.insn)

    def side(self, side: str) -> tuple[Step, State]:
        return (self.a, self.sa) if side == "a" else (self.b, self.sb)

    def after(self, side: str, key: str) -> int:
        step, state = self.side(side)
        if key == "pc":
            return step.changes.get("pc", step.pc + 4 & MASK64)
        if key == "priv":
            return step.changes.get("priv", step.priv)
        return step.changes.get(key, -1 if key.startswith("uart") else state.get(key))  # a byte 0 is not the same as no byte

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
    def mode(self) -> int:
        """The mode whose rights a load or store has."""
        return self.sa.mode(self.a.priv)

    @property
    def csr(self) -> str | None:
        return CSR_NAMES.get(self.insn.csr, "other") if self.name.startswith("csrr") else None

    def possible(self, side: str) -> bool:
        """The step changes only what its instruction can change, and a trap does what a trap has to do. No rule
        accepts anything else, from neither side."""
        step, state = self.side(side)
        insn = None if step.word is None else decode(step.word)
        name = insn.name if insn else ""
        if step.changes.get("priv", 0) not in (0, 1, 3):
            return False
        written = {key for key in step.changes if key.startswith(("[", "uart"))} if name in STORES or name == "pp.zeroize" else set()
        if step.trap is not None:
            if not state.reference:  # there, the first piece of a store can be carried out
                written = set()
            if state.emulator and state.get("mtvec") == 0:  # DEV-VM-009
                return not step.changes
            old = state.get("mstatus")
            status = old & ~0x1888 | step.priv << 11 | (old & 0x08) << 4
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
        cause, pa, tval = state.access(step.pc, 4, X, step.priv, leaf)
        if cause is not None:
            return step.word is None and step.trap == (cause, tval)
        return step.word == state.load(pa, 4)

    def accesses(self, side: str, leaves: tuple[tuple[int, int] | None, ...] = (None, None)) -> bool:
        """The load or store does what `State.access` says for each piece, up to one that traps, and nothing else. `leaves`
        are the entries that a TLB has for the pieces."""
        step, state = self.side(side)
        store, mode, data = self.name in STORES, state.mode(step.priv), state.reg(self.insn.rs2)
        trap, value, memory, done = None, 0, {}, 0
        for (va, width), leaf in zip(state.pieces(self.address, self.width, mode), leaves):
            cause, pa, tval = state.access(va, width, W if store else R, mode, leaf)
            if cause is not None:
                trap = cause, tval
                break
            if store:
                memory |= state.stored(pa, width, data >> 8 * done)
            elif not (state.core and step.priv != 3 and in_vault(pa)):
                value |= state.load(pa, width) << 8 * done
            done += width
        written = {key for key in step.changes if key.startswith(("[", "uart"))}
        if step.trap != trap or not written <= memory.keys() or any(self.after(side, key) != new for key, new in memory.items()):
            return False
        if not self.name.endswith("u"):
            value = sext(value, 8 * self.width) & MASK64
        return trap is not None or store or self.insn.rd == 0 or self.after(side, f"x{self.insn.rd}") == value

    def csr_access(self, side: str) -> bool:
        """The CSR instruction reads the old value, leaves what `State.legal` says, and does nothing else."""
        _, state = self.side(side)
        key, old = ("mstatus", state.get("mstatus") & SSTATUS) if self.csr == "sstatus" else (self.csr, state.get(self.csr))
        new = state.legal(key, state.written(self.insn))
        return self.retires(side, key) and self.after(side, key) == new and self.after(side, f"x{self.insn.rd}") == (old if self.insn.rd else 0)

    def reads(self, side: str) -> bool:
        """The CSR instruction reads the value that `State` has and does nothing else that a trace shows."""
        _, state = self.side(side)
        return self.retires(side) and self.after(side, f"x{self.insn.rd}") == (state.get(self.csr) if self.insn.rd else 0)

    def stage3_csr_access(self) -> bool:
        """The CSR instruction does in Stage3Isa (`a`) what the specification says."""
        allowed = csr_exists(self.insn.csr) and self.a.priv >= self.insn.csr >> 8 & 3
        write_to_a_constant = self.insn.csr >> 10 == 3 and (self.name.startswith("csrrw") or self.insn.rs1 != 0)
        return allowed and not write_to_a_constant and (self.csr_access("a") if self.csr in TRACED else self.reads("a"))

    def sret(self, side: str) -> bool:
        """`sret` goes to `sepc` in the mode SPP, with SIE = SPIE, SPIE = 1, SPP = 0 and MPRV = 0."""
        step, state = self.side(side)
        old = state.get("mstatus")
        returned = {"pc": state.get("sepc") & ~3, "priv": old >> 8 & 1, "mstatus": old & ~(MPRV | 0x122) | 0x20 | (old & 0x20) >> 4}
        return step.trap is None and step.changes.keys() <= returned.keys() and all(self.after(side, key) == value for key, value in returned.items())

    def illegal(self, side: str) -> bool:
        step, _ = self.side(side)
        return step.trap == (2, step.word)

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
ISA_VM = ("lean-isa", "vm-rv64-emu")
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


SUPERVISOR = {"sstatus", "stvec", "sscratch", "sepc", "scause", "stval"}
# The CSRs whose new values a trace shows. The others of the models are constant or counters.
TRACED = {"mstatus", "mtvec", "mepc", "mcause", "mtval", "satp", "pmpcfg0", *(f"pmpaddr{i}" for i in range(8)), "mscratch", "menvcfg", "senvcfg"} | SUPERVISOR


@rule("DEV-ISA-009", ISA_SOC)
def custom_0(c: Context, diffs: set[str]) -> set[str]:
    """`pp.mac61`, `pp.zeroize` and the counters 0xBC0 and 0xBC1 exist only in the SoC core."""
    if c.name == "pp.zeroize":
        cleared = f"[{VAULT + (c.sb.reg(c.insn.rs1) & 0xFF8):x}]"
        return when(c.illegal("a") and c.b.priv == 3 and c.retires("b", cleared) and c.after("b", cleared) == 0, diffs)
    only_here = c.name == "pp.mac61" or c.csr in ("merasure", "mtoggle") and c.b.priv == 3
    return when(only_here and c.illegal("a") and c.retires("b"), diffs)


@rule("DEV-ISA-022", ISA_SOC)
def devices_and_vault_gate(c: Context, diffs: set[str]) -> set[str]:
    """The MAC unit and the zeroizer in M-mode, and the vault that reads 0 below M-mode."""
    if c.address is None or not c.accesses("a"):
        return set()
    if c.mode != 3:
        pa = c.sa.translate(c.address, c.mode)
        return when(pa is not None and in_vault(pa) and c.a.priv != 3 and c.name in LOADS and c.accesses("b"), diffs)
    kind = {"ld": R, "sd": W}.get(c.name)
    if kind is None or not MMIO <= c.address < MMIO + 0x48 or not c.sb.pmp_allows(c.address, 8, kind, 3):
        return set()
    if kind == W and c.address == MMIO + 0x40:
        slot = f"[{VAULT + (c.sb.reg(c.insn.rs2) & 0xFF8):x}]"
        return when(c.b.trap is None and c.b.changes.keys() <= {slot} and c.after("b", slot) == 0, diffs)
    return when(c.retires("b") if kind == R else c.b.trap is None and not c.b.changes, diffs)


@rule("DEV-VM-001", ISA_VM)
def small_instruction_set(c: Context, diffs: set[str]) -> set[str]:
    """Instructions that the emulator does not have."""
    if c.name in ("csrrsi", "csrrci"):
        return when(c.stage3_csr_access() and c.illegal("b"), diffs)
    missing = {"divu", "remu", "slliw", "srliw", "sraiw", "subw", "sllw", "srlw", "sraw", "sfence.vma"}
    missing |= {"mulh", "mulhsu", "div", "rem", "mulw", "divw", "divuw", "remw", "remuw"}
    return when(c.name in missing and (c.name != "sfence.vma" or c.a.priv == 3) and c.retires("a") and c.illegal("b"), diffs)


@rule("DEV-VM-002", ISA_VM)
def no_supervisor_mode(c: Context, diffs: set[str]) -> set[str]:
    """`mret` with MPP = 1 enters U-mode in the emulator."""
    to_s_mode = c.name == "mret" and c.sa.get("mstatus") >> 11 & 3 == 1
    return when(to_s_mode and c.after("a", "priv") == 1 and c.after("b", "priv") == 0, {"priv"})


@rule("DEV-VM-002", ISA_VM)
def no_sret(c: Context, diffs: set[str]) -> set[str]:
    """`sret` is illegal in the emulator."""
    return when(c.name == "sret" and c.a.priv == 3 and c.sret("a") and c.illegal("b"), diffs)


@rule("DEV-VM-002", ISA_VM)
def no_supervisor_csrs(c: Context, diffs: set[str]) -> set[str]:
    """The CSRs of S-mode, `menvcfg` and `senvcfg` read 0 in the emulator, and a write is ignored."""
    return when(c.csr in SUPERVISOR | {"menvcfg", "senvcfg"} and c.stage3_csr_access() and c.reads("b"), diffs)


@rule("DEV-VM-003", ISA_VM)
def no_address_translation(c: Context, diffs: set[str]) -> set[str]:
    """The emulator stores `satp` but does not translate."""
    if "word" in diffs or c.a.word is None:
        return when(c.sa.translated(c.a.priv) and c.fetches("a") and c.fetches("b"), diffs)
    return when(c.address is not None and c.sa.translated(c.mode) and c.accesses("a") and c.accesses("b"), diffs)


@rule("DEV-VM-004", ISA_VM)
def larger_uart(c: Context, diffs: set[str]) -> set[str]:
    """The UART of the emulator is 4 KiB large, takes every width and has registers that read back."""
    in_page = c.address is not None and UART < c.address + c.width and c.address < UART + 0x1000
    return when(in_page and c.accesses("a") and c.accesses("b"), diffs)


@rule("DEV-VM-005", ISA_VM)
def misa_reads_0(c: Context, diffs: set[str]) -> set[str]:
    """`misa` reads 0 in the emulator."""
    return when(c.csr == "misa" and c.reads("a") and c.reads("b"), diffs)


@rule("DEV-VM-006", ISA_VM, stop=False)
def breakpoint_tval(c: Context, diffs: set[str]) -> set[str]:
    """`ebreak` puts the address of the instruction into `mtval` in the emulator, and 0 in Stage3Isa."""
    return when(c.name == "ebreak" and c.a.trap == (3, 0) and c.b.trap == (3, c.b.pc), diffs & {"trap", "mtval"})


@rule("DEV-VM-006", ISA_VM)
def breakpoint_tval_read(c: Context, diffs: set[str]) -> set[str]:
    """`mtval` is read or changed after an `ebreak`."""
    return when(c.csr == "mtval" and c.sa.get("mtval") == 0 != c.sb.get("mtval") and c.csr_access("a") and c.csr_access("b"), diffs)


@rule("DEV-VM-009", ISA_VM)
def stop_without_a_handler(c: Context, diffs: set[str]) -> set[str]:
    """A trap stops the emulator if `mtvec` is 0."""
    # `end stop` says that `mepc`, `mcause` and `mtval` hold the trap and that one more step changes nothing.
    traps = c.a.trap is not None and c.b.trap is not None and "trap" not in diffs
    return when(traps and c.sb.get("mtvec") == 0 and c.end == "stop", diffs)


@rule("DEV-ISA-009", SPEC_SOC)
def custom_0_in_the_core(c: Context, diffs: set[str]) -> set[str]:
    """`pp.mac61`, `pp.zeroize` and the two counters exist only in the SoC core."""
    return custom_0(c.flipped(), diffs)


@rule("DEV-ISA-022", SPEC_SOC)
def devices_in_the_core(c: Context, diffs: set[str]) -> set[str]:
    """The MAC unit, the zeroizer and the check for the vault exist only in the SoC core."""
    return devices_and_vault_gate(c.flipped(), diffs)


@rule("DEV-ISA-005a", *SPECS)
def access_across_a_page(c: Context, diffs: set[str]) -> set[str]:
    """The Lean models refuse a misaligned access that crosses a page under Sv39. The reference carries out two pieces."""
    crosses = c.address is not None and len(c.sb.pieces(c.address, c.width, c.mode)) == 2
    return when(crosses and c.accesses("a") and c.accesses("b"), diffs)


@rule("DEV-ISA-025", *SPECS)
def unsupported_cause(c: Context, diffs: set[str]) -> set[str]:
    """The Lean models store a value in `mcause` and `scause` that is not the number of a trap."""
    if c.csr not in ("mcause", "scause") or diffs != {c.csr} or c.after("a", c.csr) != c.sa.written(c.insn):
        return set()
    return when(c.after("a", c.csr) not in EXCEPTIONS and c.after("b", c.csr) == c.sb.get(c.csr), diffs)


@rule("DEV-SAIL-001", *SPECS)
def uart_region(c: Context, diffs: set[str]) -> set[str]:
    """In the simulator the whole page of the UART is memory."""
    pa = None if c.address is None else c.sb.translate(c.address, c.mode)
    return when(pa is not None and in_uart_page(pa, c.width) and c.accesses("a") and c.accesses("b"), diffs)


# Behind the others, because they say more about a difference that does not need an old translation.
@rule("DEV-ISA-019", *SPECS)
def old_translation(c: Context, diffs: set[str]) -> set[str]:
    """The Lean models have no TLB. The reference uses a translation that it has used before, and no `sfence.vma` followed."""
    if "word" in diffs or c.a.word is None:
        old = c.sb.translated(c.b.priv) and any(c.fetches("b", leaf) for leaf in c.sb.used_for(c.b.pc))
        return when(old and c.fetches("a"), diffs)
    if c.address is None or not c.sb.translated(c.mode) or not c.accesses("a"):
        return set()
    held = [[None, *c.sb.used_for(va)] for va, _ in c.sb.pieces(c.address, c.width, c.mode)]
    return when(any(c.accesses("b", leaves) for leaves in itertools.product(*held) if any(leaves)), diffs)


# --- comparison ------------------------------------------------------------------------------------


def instruction(line: str) -> str:
    """The instruction of a line of a trace, as text."""
    pc, word, *_ = line.split()
    return "the end" if pc == "end" else "(no instruction fetched)" if word == "-" else disassemble(int(word, 16), int(pc, 16))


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
            return line if line.startswith("end ") else f"{line}    # {instruction(line)}"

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
    sa, sb = (State(program, machine) for machine in pair)
    known = 0  # steps that `sa` and `sb` include
    for n, (a, b) in enumerate(zip(lines_a, lines_b)):
        if a == b:
            continue
        for line_a, line_b in zip(lines_a[known:n], lines_b[known:n]):
            sa.apply(parse_step(line_a))
            sb.apply(parse_step(line_b))
        known = n
        step_a, step_b = parse_step(a), parse_step(b)
        c = Context(step_a, step_b, sa, sb, None if step_a.word is None else decode(step_a.word), end_b.split()[1] if n == len(lines_b) - 1 else "")
        open_items = c.differences()
        used = []
        for r in rules if not open_items or c.possible("a") and c.possible("b") else ():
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
