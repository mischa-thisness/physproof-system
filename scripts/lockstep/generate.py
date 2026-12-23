"""Test programs for the lockstep test: a fixed list of short ones and any number of random ones.

A random program sets up PMP and, in some programs, Sv39 page tables, and then alternates between
M-mode code and code in U-mode or S-mode. Its loads and stores go to addresses next to a boundary of a
page, a PMP entry or a device. Three profiles keep the models comparable for most of a program:

- `base` uses what all three machines have: RV64I without most of the `*w` instructions, `mul`, `mulhu`,
  Zicsr, PMP, M-mode and U-mode.
- `isa` adds the rest of what `Stage3Isa` has: S-mode, Sv39, `*w`, `divu` and `remu`.
- `soc` adds what only the SoC core has: all of M, `sret`, the S-mode CSRs, `custom-0` and the devices.
"""
from __future__ import annotations

import random
from dataclasses import dataclass, field

from rv64 import CSRS, LOADS, MASK64, STORES, csr_exists, encode

DRAM = 0x80000000
DRAM_SIZE = 0x10000
HANDLER = DRAM + 0x500  # M-mode code is below
HALT = DRAM + 0x5F0  # a `wfi`, where a fetch fault ends the program as long as `enter` has not set x30
POOL = DRAM + 0x600  # constants, up to the largest offset of a load
VAULT = DRAM + 0x1000
U_CODE = DRAM + 0x2000
S_CODE = DRAM + 0x4000
DATA_PAGES = [DRAM + 0x3000, DRAM + 0x5000, DRAM + 0x6000, DRAM + 0x7000]
L2, L1, L0, L1_LOW = (DRAM + 0x8000 + 0x1000 * i for i in range(4))  # page tables
UART = 0x10000000
MMIO = 0x10001000

# Registers with a fixed use. x1 is the link register, x5..x18 hold data, x20..x27 hold addresses.
RESUME_CAUSES, COUNTER, SCRATCH, SCRATCH2, RESUME, BASE = 4, 19, 28, 29, 30, 31
DATA_REGS = range(5, 19)
POINTER_REGS = range(20, 28)

PRIV_U, PRIV_S, PRIV_M = 0, 1, 3
V, R, W, X, U, A, D = 1, 2, 4, 8, 16, 64, 128  # bits of a page-table entry
PMP_R, PMP_W, OFF, TOR, NA4, NAPOT, LOCK = 1, 2, 0, 8, 16, 24, 128  # fields of a pmpcfg byte

ALU = {
    "base": ["add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "addw", "mul", "mulhu"],
    "isa": ["subw", "sllw", "srlw", "sraw", "divu", "remu"],
    "soc": ["mulh", "mulhsu", "div", "rem", "mulw", "divw", "divuw", "remw", "remuw"],
}
ALU_IMM = ["addi", "slti", "sltiu", "xori", "ori", "andi", "addiw"]
SHIFT_IMM = {"base": ["slli", "srli", "srai"], "isa": ["slliw", "srliw", "sraiw"], "soc": []}
CSR_OPS = {"base": ["csrrw", "csrrs", "csrrc", "csrrwi"], "isa": ["csrrsi", "csrrci"], "soc": []}
SPECIAL_VALUES = [
    0, 1, 2, 7, 8, 31, 32, 63, 64, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
    0x100000000, 1 << 62, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, MASK64 - 1, MASK64, 0xFFFFFFFF80000000, 0x5555555555555555,
]  # fmt: skip


@dataclass
class Program:
    name: str
    steps: int
    words: dict[int, int] = field(default_factory=dict)  # address: 32-bit word; everything else is 0

    def text(self) -> str:
        lines = [f"program {self.name} {self.steps}"]
        run: list[str] = []
        previous = None
        for address in sorted(self.words):
            if address != previous or len(run) == 16:
                lines += [" ".join(run)] if run else []
                run = [f"@{address:x}"]
            run.append(f"{self.words[address]:08x}")
            previous = address + 4
        lines += [" ".join(run)] if run else []
        return "\n".join(lines) + "\n"


def parse(text: str) -> list[Program]:
    programs: list[Program] = []
    for line in text.splitlines():
        first, *rest = line.split() or ["#"]
        if first == "program":
            programs.append(Program(rest[0], int(rest[1])))
        elif not first.startswith("#"):
            address = int(first.removeprefix("@"), 16)
            programs[-1].words |= {address + 4 * i: int(word, 16) for i, word in enumerate(rest)}
    return programs


class Builder:
    """Writes instructions at `pc`. `li` takes constants from a pool, so it is one instruction."""

    def __init__(self) -> None:
        self.words: dict[int, int] = {}
        self.pc = DRAM
        self.pool: list[int] = []
        self.i("auipc", rd=BASE)
        self.i("addi", rd=SCRATCH2, rs1=BASE, imm=HANDLER - DRAM)
        self.i("csrrw", rs1=SCRATCH2, csr=CSRS["mtvec"])
        self.at(HANDLER, self.handler)
        self.at(HALT, lambda: self.i("wfi"))
        self.i("addi", rd=RESUME, rs1=BASE, imm=HALT - DRAM)
        self.li(RESUME_CAUSES, sum(1 << cause for cause in (1, 8, 9, 12)))

    def handler(self) -> None:
        """After a fetch fault or an `ecall` from U-mode or S-mode, go on at x30 in M-mode, else after the instruction."""
        self.i("csrrs", rd=SCRATCH, csr=CSRS["mepc"])
        self.i("addi", rd=SCRATCH, rs1=SCRATCH, imm=4)
        self.i("csrrw", rs1=SCRATCH, csr=CSRS["mepc"])
        self.i("csrrs", rd=SCRATCH, csr=CSRS["mcause"])
        self.i("srl", rd=SCRATCH, rs1=RESUME_CAUSES, rs2=SCRATCH)
        self.i("andi", rd=SCRATCH, rs1=SCRATCH, imm=1)
        self.i("bne", rs1=SCRATCH, imm=8)
        self.i("mret")
        self.i("jalr", rs1=RESUME)

    def at(self, address: int, write) -> None:
        pc, self.pc = self.pc, address
        write()
        self.pc = pc

    def word(self, w: int) -> None:
        self.words[self.pc] = w & 0xFFFFFFFF
        self.pc += 4

    def i(self, name: str, **operands: int) -> None:
        self.word(encode(name, **operands))

    def dword(self, address: int, value: int) -> None:
        self.words[address], self.words[address + 4] = value & 0xFFFFFFFF, value >> 32 & 0xFFFFFFFF

    def li(self, rd: int, value: int) -> None:
        value &= MASK64
        if value not in self.pool:
            self.pool.append(value)
            self.dword(POOL + 8 * (len(self.pool) - 1), value)
        self.i("ld", rd=rd, rs1=BASE, imm=POOL - DRAM + 8 * self.pool.index(value))

    def csrw(self, csr: str, value: int) -> None:
        self.li(SCRATCH2, value)
        self.i("csrrw", rs1=SCRATCH2, csr=CSRS[csr])

    def enter(self, priv: int, entry: int, set_bits: int = 0) -> None:
        """`mret` to `entry`. After the next `ecall` there, execution goes on behind this `mret`."""
        start = self.pc
        self.i("auipc", rd=RESUME)
        self.i("addi", rd=RESUME, rs1=RESUME)  # the offset follows below
        self.li(SCRATCH2, 0x1800)
        self.i("csrrc", rs1=SCRATCH2, csr=CSRS["mstatus"])
        if priv or set_bits:
            self.li(SCRATCH2, priv << 11 | set_bits)
            self.i("csrrs", rs1=SCRATCH2, csr=CSRS["mstatus"])
        self.csrw("mepc", entry)
        self.i("mret")
        length = self.pc - start
        self.at(start + 4, lambda: self.i("addi", rd=RESUME, rs1=RESUME, imm=length))

    def program(self, name: str, steps: int) -> Program:
        self.i("wfi")
        assert self.pc <= HANDLER, "the M-mode code runs into the handler"
        return Program(name, steps, self.words)


def napot(base: int, size: int) -> int:
    return base >> 2 | (size >> 3) - 1


ALLOW_ALL = (NAPOT | 7, (1 << 54) - 1)  # every address, every access


class RandomProgram(Builder):
    def __init__(self, rng: random.Random, profile: str) -> None:
        super().__init__()
        self.rng = rng
        self.profile = profile
        self.levels = ["base", "isa", "soc"][: ["base", "isa", "soc"].index(profile) + 1]
        self.wild = rng.random() < 0.06
        self.boundaries: list[int] = []  # addresses next to which something changes
        self.pointers: dict[int, int] = {}

    def pick(self, table: dict[str, list[str]]) -> str:
        """An entry of the profile's levels, more often one that the lower profiles do not have."""
        return self.rng.choice(table[self.rng.choice([level for level in self.levels if table[level]])])

    # --- machine configuration -------------------------------------------------------------------

    def pmp(self) -> None:
        rng = self.rng
        count = rng.choice([1, 2, 3, 4, 5, 6, 7])
        cfgs: list[int] = []
        addrs: list[int] = []
        for i in range(count):
            region = rng.choice([*DATA_PAGES, *DATA_PAGES, UART, VAULT] + ([L0, DRAM, U_CODE] if self.wild else []))
            mode = rng.choice([OFF, TOR, TOR, NA4, NAPOT, NAPOT])
            start = region + 4 * rng.choice([0, 1, 2, 3, 6, 1022, 1023, rng.randrange(1024)])
            if mode == NAPOT:
                size = 8 << rng.choice([0, 0, 1, 2, 3, 6, 8, 9])
                start &= -size
                addr, end = napot(start, size), start + size
            elif mode == TOR:
                if i == 0:  # from address 0
                    start, addr = 0, (UART >> 2) + rng.choice([0, 1, 2])
                else:
                    start = addrs[-1] << 2
                    addr = addrs[-1] + rng.choice([-1, 0, 1, 1, 2, 3, 5, 64])
                end = addr << 2
            else:
                addr, end = start >> 2, start + 4
            cfg = mode | rng.choice([0, 1, 1, 3, 3, 4, 5, 7]) | (LOCK if rng.random() < 0.35 else 0)
            if rng.random() < (0.3 if self.wild else 0.01):
                cfg = rng.randrange(256)
            cfgs.append(cfg)
            addrs.append(addr & (1 << 54) - 1)
            self.boundaries += [start, end]
        if not (self.wild and rng.random() < 0.5):
            cfgs.append(ALLOW_ALL[0])
            addrs.append(ALLOW_ALL[1])
        for i, addr in enumerate(addrs):
            self.csrw(f"pmpaddr{i}", addr)
        self.csrw("pmpcfg0", sum(cfg << 8 * i for i, cfg in enumerate(cfgs)))
        self.pmp_count = len(cfgs)

    def flags(self, wanted: int) -> int:
        """Permission bits that usually are `wanted`, with single bits dropped or added."""
        rng = self.rng
        for bit, chance in ((V, 0.03), (R, 0.04), (W, 0.12), (U, 0.15), (A, 0.08), (D, 0.12), (X, 0.1)):
            if rng.random() < chance:
                wanted ^= bit
        if rng.random() < 0.03:
            wanted |= 1 << rng.choice([5, 8, 9, 54, 60, 61, 63])
        return wanted

    def page_tables(self) -> None:
        rng = self.rng
        table = V | (rng.choice([U, A, D, 1 << 5]) if rng.random() < 0.05 else 0)
        data = V | R | W | A | D
        gigapage = DRAM >> 2
        entries = {
            L2 + 8 * 2: L1 >> 2 | table,
            L2 + 8 * 0: L1_LOW >> 2 | V,
            L2 + 8 * 1: gigapage | self.flags(data | X | U),  # VA 0x40000000
            L2 + 8 * 510: gigapage | self.flags(data | X),  # VA 0xffffffff80000000
            L1: L0 >> 2 | V,
            L1 + 8: gigapage | self.flags(data | rng.choice([0, U])) | (1 << 10 + rng.randrange(9) if rng.random() < 0.2 else 0),
            L1_LOW + 8 * 128: UART >> 2 | self.flags(data | U),
        }
        for page in range(16):
            address = DRAM + 0x1000 * page
            if address == U_CODE:
                leaf = V | R | X | A | U
            elif address in (S_CODE, DRAM):
                leaf = V | R | W | X | A | D
            else:
                leaf = self.flags(data | rng.choice([0, U, U]))
            target = address if rng.random() < 0.85 or address in (U_CODE, S_CODE) else rng.choice(DATA_PAGES)
            entries[L0 + 8 * page] = target >> 2 | leaf
        if rng.random() < 0.04:
            entries[rng.choice(list(entries))] ^= 1 << rng.randrange(64)
        for address, entry in entries.items():
            self.dword(address, entry)
        self.csrw("satp", rng.choice([8, 8, 8, 8, 8, 8, 8, 8, 8, 1]) << 60 | L2 >> 12)
        self.boundaries += [page + offset for page in DATA_PAGES for offset in (0, 0x1000)]
        self.boundaries += [0x40000000 + 0x3000, 0x80200000 + 0x3000, 0xFFFFFFFF80003000, 0x80010000, 1 << 38, L0 + 8 * 3, L0 + 8 * 5]

    def registers(self) -> None:
        rng = self.rng
        for reg in rng.sample(DATA_REGS, 7):
            self.li(reg, rng.choice([rng.choice(SPECIAL_VALUES), rng.getrandbits(64), rng.getrandbits(32)]))
        fixed = [UART, UART + 8, VAULT, VAULT + 0x1000, DRAM + DRAM_SIZE, *DATA_PAGES, U_CODE, DRAM - 8, 0, MASK64 - 7]
        if self.profile == "soc":
            fixed += [MMIO, MMIO + 0x20, MMIO + 0x40, MMIO + 0x48, VAULT + 0x10]
        for reg in rng.sample(POINTER_REGS, 6):
            near = rng.choice(self.boundaries) if self.boundaries and rng.random() < 0.65 else rng.choice(fixed)
            self.pointers[reg] = near + rng.choice([0, 0, 0, 0, -8, -4, -4, -2, -1, 1, 4, 8]) & MASK64
            self.li(reg, self.pointers[reg])

    def data(self) -> None:
        rng = self.rng
        starts = {p + offset for p in (*DATA_PAGES, VAULT) for offset in (0, 0xFE0)} | {b & -32 for b in self.boundaries}
        for start in sorted(starts):
            for address in range(start, start + 32, 4):
                if DRAM + 0x1000 <= address < DRAM + DRAM_SIZE and address not in self.words:
                    self.words[address] = rng.getrandbits(32)

    # --- instructions ----------------------------------------------------------------------------

    def source(self) -> int:
        return self.rng.choice([0, 1, *DATA_REGS, *DATA_REGS, *POINTER_REGS])

    def dest(self) -> int:
        return self.rng.choice([0, 1, *DATA_REGS, *DATA_REGS])

    def alu(self) -> None:
        rng = self.rng
        kind = rng.random()
        if kind < 0.55:
            self.i(self.pick(ALU), rd=self.dest(), rs1=self.source(), rs2=self.source())
        elif kind < 0.75:
            imm = rng.choice([0, 1, -1, 2047, -2048, rng.randrange(-2048, 2048)])
            self.i(rng.choice(ALU_IMM), rd=self.dest(), rs1=self.source(), imm=imm)
        elif kind < 0.92:
            name = self.pick(SHIFT_IMM)
            self.i(name, rd=self.dest(), rs1=self.source(), imm=rng.randrange(32 if name.endswith("w") else 64))
        else:
            self.i(rng.choice(["lui", "auipc"]), rd=self.dest(), imm=rng.randrange(-(1 << 19), 1 << 19) << 12)

    def byte_access(self, name: str, pointer: int, imm: int) -> None:
        if name.startswith("s"):
            self.i("sb", rs1=pointer, rs2=self.source(), imm=imm)
        else:
            self.i(self.rng.choice(["lb", "lbu"]), rd=self.dest(), rs1=pointer, imm=imm)

    def memory(self) -> None:
        rng = self.rng
        name = rng.choice(["lb", "lbu", "lh", "lhu", "lw", "lwu", "ld", "ld", "ld", "sb", "sh", "sw", "sd", "sd", "sd"])
        width = {"b": 1, "h": 2, "w": 4, "d": 8}[name[1]]
        pointer = rng.choice(list(self.pointers))
        if UART - 8 <= self.pointers[pointer] <= UART + 16 and rng.random() < 0.9:
            # Only byte accesses to the 8 registers mean the same in all models.
            offset = rng.choice([0, 0, 0, 5]) if name.startswith("s") else rng.choice([0, 1, 2, 5, 5, 6, 7])
            return self.byte_access(name, pointer, UART + offset - self.pointers[pointer])
        imm = rng.randrange(-24, 25)
        if rng.random() < 0.75:
            imm -= (self.pointers[pointer] + imm) % width
        if name.startswith("l"):
            self.i(name, rd=self.dest(), rs1=pointer, imm=imm)
        else:
            self.i(name, rs1=pointer, rs2=self.source(), imm=imm)

    def csr_access(self, priv: int) -> None:
        rng = self.rng
        name = self.pick(CSR_OPS)
        pmpaddr = f"pmpaddr{rng.randrange(8)}"
        names = ["mepc", "mcause", "mtval", pmpaddr, pmpaddr, "pmpcfg0", "satp"]
        if priv != PRIV_M:
            names += ["satp", "mstatus", "cycle", "mcycle"]
        elif rng.random() < 0.4:  # read only, because the later code depends on them or the models do not have them
            csr = rng.choice(["mstatus", "mtvec", "mcycle", "mhartid", "cycle", "satp"])
            return self.i(name if name in ("csrrs", "csrrc") else "csrrs", rd=self.dest(), csr=CSRS[csr])
        if self.profile == "soc" and rng.random() < 0.6:
            names = ["sstatus", "stvec", "sscratch", "sepc", "scause", "stval", "merasure", "mtoggle", "minstret", "misa"]
        csr = rng.choice(names)
        if csr == "satp" and priv == PRIV_M:
            csr = "mtval"
        source = self.source()
        if csr == "pmpcfg0" and priv == PRIV_M:
            # Change only the bytes of the last entries, which the program does not need, and of locked ones.
            name, source = rng.choice(["csrrs", "csrrc"]), SCRATCH2
            byte = rng.randrange(8)
            self.li(SCRATCH2, (rng.choice([1, 2, 4, 8, 16, 0x9F]) if byte < self.pmp_count - 1 or self.wild else 0) << 8 * byte)
        elif csr.startswith("pmpaddr") and priv == PRIV_M and csr == f"pmpaddr{self.pmp_count - 1}" and not self.wild:
            name, source = "csrrs", 0
        self.i(name, rd=self.dest(), rs1=source, csr=CSRS[csr])

    def jump(self) -> None:
        rng = self.rng
        kind = rng.random()
        skip = rng.randrange(1, 4)
        off = 2 if rng.random() < 0.06 else 0  # 2 makes a taken jump trap, and the handler goes on behind it
        if kind < 0.6:
            self.i(rng.choice(["beq", "bne", "blt", "bge", "bltu", "bgeu"]), rs1=self.source(), rs2=self.source(), imm=4 + 4 * skip + off)
        elif kind < 0.75:
            self.i("jal", rd=rng.choice([0, 1]), imm=4 + 4 * skip + off)
        elif kind < 0.9:
            self.i("auipc", rd=1)
            self.i("jalr", rd=rng.choice([0, 1]), rs1=1, imm=8 + 4 * skip + rng.choice([0, 1]) + off)
        else:  # a loop
            self.i("addi", rd=COUNTER, imm=rng.randrange(1, 4))
            for _ in range(skip):
                self.alu()
            self.i("addi", rd=COUNTER, rs1=COUNTER, imm=-1)
            return self.i("bne", rs1=COUNTER, imm=-4 * (skip + 1))
        for _ in range(skip):
            self.alu()

    def special(self, priv: int) -> None:
        rng = self.rng
        names = ["fence", "fence.i", "ebreak", "word"]
        if priv != PRIV_M:
            names += ["wfi" if priv == PRIV_U else "word", "mret"]
        if self.profile != "base":
            names += ["sfence.vma", "sfence.vma"]
        if self.profile == "soc":
            names += ["pp.mac61"] * 2 + ["pp.zeroize"] * 2 + (["sret"] * 2 if priv == PRIV_S else ["word"])
        name = rng.choice(names)
        if name == "word":
            self.word(rng.choice([0, 0xFFFFFFFF, rng.getrandbits(32) | 3, rng.getrandbits(25) << 7 | 0x33, rng.getrandbits(25) << 7 | 0x0F]))
        elif name == "sret":  # to the instruction after it
            self.i("auipc", rd=SCRATCH2)
            self.i("addi", rd=SCRATCH2, rs1=SCRATCH2, imm=16)
            self.i("csrrw", rs1=SCRATCH2, csr=CSRS["sepc"])
            self.i("sret")
        elif name.startswith("pp."):
            rs2 = self.source() if name == "pp.mac61" else 0
            self.i(name, rd=self.dest(), rs1=self.source(), rs2=rs2, rs3=self.source())
        else:
            self.i(name)

    def block(self, count: int, priv: int) -> None:
        for _ in range(count):
            kind = self.rng.random()
            if kind < 0.42:
                self.memory()
            elif kind < 0.78:
                self.alu()
            elif kind < 0.88:
                self.jump()
            elif kind < (0.96 if priv == PRIV_M else 0.91):
                self.csr_access(priv)
            else:
                self.special(priv)

    def build(self, name: str) -> Program:
        rng = self.rng
        self.pmp()
        translated = self.profile != "base" and rng.random() < 0.7
        if translated:
            self.page_tables()
        self.registers()
        self.data()
        code = {PRIV_U: U_CODE, PRIV_S: S_CODE}
        for _ in range(rng.choice([1, 2, 2, 3])):
            self.block(rng.randrange(2, 9), PRIV_M)
            priv = PRIV_U if self.profile == "base" else rng.choice([PRIV_U, PRIV_S])
            alias = rng.choice([0x40000000, 0xFFFFFFFF80000000]) - DRAM if translated and rng.random() < 0.15 else 0
            self.enter(priv, code[priv] + alias & MASK64, rng.choice([0, 1 << 18]) if translated else 0)

            def low() -> None:
                self.block(rng.randrange(8, 20), priv)
                self.i("ecall")
                code[priv] = self.pc

            self.at(code[priv], low)
        self.block(rng.randrange(0, 5), PRIV_M)
        return self.program(name, 300)


def random_programs(seed: int, numbers: range) -> list[Program]:
    programs = []
    for n in numbers:
        profile = ("base", "isa", "soc", "base", "isa")[n % 5]
        rng = random.Random(f"{seed}/{n}")
        programs.append(RandomProgram(rng, profile).build(f"{profile}-{seed}-{n}"))
    return programs


# --- the fixed programs --------------------------------------------------------------------------


def user_program(name: str, body, entries: tuple[tuple[int, int], ...] = (), before=lambda b: None) -> Program:
    """`body` in U-mode, under the given (pmpcfg byte, pmpaddr) entries followed by one that allows everything."""
    b = Builder()
    for i, (_, addr) in enumerate((*entries, ALLOW_ALL)):
        b.csrw(f"pmpaddr{i}", addr)
    b.csrw("pmpcfg0", sum(cfg << 8 * i for i, (cfg, _) in enumerate((*entries, ALLOW_ALL))))
    before(b)
    b.enter(PRIV_U, U_CODE)

    def low() -> None:
        body(b)
        b.i("ecall")

    b.at(U_CODE, low)
    return b.program(name, 400)


def machine_program(name: str, body) -> Program:
    b = Builder()
    body(b)
    return b.program(name, 400)


def pointer(b: Builder, rd: int, value: int) -> None:
    """Puts an address into `rd` without a load, for code that must not depend on PMP or `satp`."""
    b.i("lui", rd=rd, imm=(value + 0x800 & 0xFFFFF000 ^ 1 << 31) - (1 << 31))
    b.i("slli", rd=rd, rs1=rd, imm=32)
    b.i("srli", rd=rd, rs1=rd, imm=32)
    b.i("addi", rd=rd, rs1=rd, imm=(value & 0xFFF ^ 0x800) - 0x800)


def directed_programs() -> list[Program]:
    """Short programs for single rules, and one for every difference that `compare.py` accepts."""
    page = DATA_PAGES[0]
    programs: list[Program] = []

    def split(b: Builder) -> None:
        pointer(b, 20, page)
        b.i("addi", rd=5, rs1=0, imm=-1)
        for offset in (0, 8, 16, 24, 2, 4):  # 2 and 4 are misaligned
            b.i("ld", rd=6, rs1=20, imm=offset)
            b.i("sd", rs1=20, rs2=5, imm=offset)
        b.i("lw", rd=6, rs1=20, imm=4)
        b.i("sw", rs1=20, rs2=5, imm=4)

    # An aligned doubleword of which two entries decide one half each: NA4, TOR, and a hole.
    half = page + 4 >> 2
    for name, entries in {
        "na4": ((NA4 | PMP_R | PMP_W, half),),
        "tor": ((OFF, half), (TOR | PMP_R | PMP_W, half + 3)),
        "napot": ((NA4, half + 2), (NAPOT | PMP_R | PMP_W, napot(page + 16, 8))),
    }.items():
        programs.append(user_program(f"pmp-split-{name}", split, entries))

    # A region of 32 PiB far above DRAM: all bits of its pmpaddr but one are 1.
    programs.append(user_program("pmp-napot-large", split, ((NAPOT, 1 << 53 | (1 << 52) - 1),)))

    def split_locked(b: Builder) -> None:
        b.csrw("pmpaddr0", half)
        b.csrw("pmpcfg0", LOCK | NA4 | PMP_R | PMP_W)
        split(b)

    programs.append(machine_program("pmp-split-machine-mode", split_locked))

    def locks(b: Builder) -> None:
        b.csrw("pmpaddr0", page >> 2)
        b.csrw("pmpaddr1", page + 0x100 >> 2)
        b.csrw("pmpaddr2", page + 0x200 >> 2)
        b.csrw("pmpcfg0", (LOCK | TOR | PMP_R) << 8)
        for i in range(3):  # 1 is locked, and 0 is the lower bound of a locked TOR entry
            b.csrw(f"pmpaddr{i}", 0x123)
            b.i("csrrs", rd=5 + i, csr=CSRS[f"pmpaddr{i}"])
        b.csrw("pmpcfg0", 0x0F0F0F)
        b.csrw("pmpcfg0", 0)
        pointer(b, 20, page)
        for offset in (-4, 0, 0xFC, 0x100):
            b.i("lw", rd=8, rs1=20, imm=offset)
            b.i("sw", rs1=20, rs2=8, imm=offset)

    programs.append(machine_program("pmp-locks", locks))

    def pmpaddr_width(b: Builder) -> None:
        for i in range(8):
            b.csrw(f"pmpaddr{i}", MASK64)
            b.i("csrrs", rd=5, csr=CSRS[f"pmpaddr{i}"])

    programs.append(machine_program("pmpaddr-has-54-bits", pmpaddr_width))

    def read_only_csrs(b: Builder) -> None:
        for csr in ("cycle", "mhartid"):
            for name, source in (("csrrw", 0), ("csrrs", 5), ("csrrc", 5), ("csrrwi", 1), ("csrrs", 0), ("csrrc", 0)):
                b.i(name, rd=6, rs1=source, csr=CSRS[csr])
        for source in (1, 0):  # the emulator does not have these two instructions, so they come last
            for name in CSR_OPS["isa"]:
                b.i(name, rd=6, rs1=source, csr=CSRS["mhartid"])

    programs.append(machine_program("read-only-csrs", read_only_csrs))

    def across(address: int):
        def body(b: Builder) -> None:
            b.li(20, address)
            b.li(5, 0x8182838485868788)
            for offset in (-8, -7, -4, -3, -2, -1):
                for load, store in (("ld", "sd"), ("lw", "sw"), ("lh", "sh"), ("lb", "sb")):
                    b.i("addi", rd=5, rs1=5, imm=1)  # a new value, so that every store shows
                    b.i(store, rs1=20, rs2=5, imm=offset)
                    b.i(load, rd=6, rs1=20, imm=offset)

        return body

    programs.append(machine_program("end-of-dram", across(DRAM + DRAM_SIZE)))
    programs.append(machine_program("start-of-dram", across(DRAM)))

    def address_space_end(b: Builder) -> None:
        b.li(20, MASK64)
        for load, store in (("ld", "sd"), ("lw", "sw"), ("lh", "sh")):
            b.i(load, rd=5, rs1=20)
            b.i(store, rs1=20, rs2=5)

    programs.append(machine_program("end-of-address-space", address_space_end))

    def trap_state(mie_mpie: int):
        def body(b: Builder) -> None:
            b.csrw("mstatus", 0xA00001800 | mie_mpie)
            b.i("ecall")
            b.i("csrrs", rd=6, csr=CSRS["mstatus"])

        return body

    programs += [machine_program(f"mstatus-after-a-trap-{bits:x}", trap_state(bits)) for bits in (0x88, 0x08, 0x80)]
    programs.append(Program("trap-without-handler", 5, {DRAM: encode("addi", rd=5, imm=1), DRAM + 4: 0xFFFFFFFF}))
    programs.append(Program("ecall-without-handler", 5, {DRAM: encode("ecall")}))

    def misaligned_jumps(kind: str):
        def body(b: Builder) -> None:
            if kind == "jalr":
                b.i("auipc", rd=1)
                b.i("jalr", rd=1, rs1=1, imm=10)
            elif kind == "jal":
                b.i("jal", rd=1, imm=6)
            else:
                b.i("bne", rs1=1, imm=6)  # not taken, so nothing is wrong
                b.i("beq", imm=6)
            b.i("addi", rd=5, imm=1)

        return body

    programs += [machine_program(f"misaligned-{kind}", misaligned_jumps(kind)) for kind in ("jalr", "jal", "beq")]

    def return_to(mpp: int, low_bits: int = 0):
        def body(b: Builder) -> None:
            b.csrw("pmpaddr0", ALLOW_ALL[1])
            b.csrw("pmpcfg0", ALLOW_ALL[0])
            b.li(5, 0x1800)
            b.i("csrrc", rs1=5, csr=CSRS["mstatus"])
            b.li(5, mpp << 11)
            b.i("csrrs", rs1=5, csr=CSRS["mstatus"])
            b.csrw("mepc", U_CODE | low_bits)
            b.i("mret")
            b.at(U_CODE, lambda: [b.i("csrrs", rd=6, csr=CSRS["satp"]), b.i("addi", rd=7, imm=1), b.i("ecall")])
            b.words[HANDLER] = encode("wfi")

        return body

    programs += [machine_program(f"mret-to-mode-{mpp}", return_to(mpp)) for mpp in range(4)]
    programs.append(machine_program("mret-with-low-bits-in-mepc", return_to(3, 2)))

    def supervisor(*instructions: str):
        """The instructions in S-mode, after an `mret`."""

        def body(b: Builder) -> None:
            return_to(1)(b)
            b.at(U_CODE, lambda: [b.i(name) for name in instructions])

        return body

    programs.append(machine_program("supervisor-wfi", supervisor("wfi")))
    programs.append(machine_program("supervisor-ecall", supervisor("ecall")))

    def sret_twice(b: Builder) -> None:
        """To S-mode with SPP = 1, and from there to U-mode, because the first `sret` clears SPP."""
        b.csrw("pmpaddr0", ALLOW_ALL[1])
        b.csrw("pmpcfg0", ALLOW_ALL[0])
        b.li(5, 0x100)
        b.i("csrrs", rs1=5, csr=CSRS["mstatus"])
        b.csrw("sepc", U_CODE)
        b.i("sret")
        b.at(U_CODE, lambda: [b.i("csrrs", rd=6, csr=CSRS["satp"]), b.i("sret")])

    programs.append(machine_program("sret-twice", sret_twice))

    def mstatus_bit(bit: int, *instructions: tuple[str, dict[str, int]]):
        """The instructions in S-mode with one of the bits MXR, TVM, TW and TSR set. x20 points to their page,
        which can only be executed."""

        def body(b: Builder) -> None:
            b.csrw("pmpaddr0", ALLOW_ALL[1])
            b.csrw("pmpcfg0", ALLOW_ALL[0])
            b.dword(L2 + 8 * 2, L1 >> 2 | V)
            b.dword(L1, L0 >> 2 | V)
            b.dword(L0 + 8 * 4, S_CODE >> 2 | V | X | A)
            b.csrw("satp", 8 << 60 | L2 >> 12)
            b.li(20, S_CODE)
            b.enter(PRIV_S, S_CODE, 1 << bit)
            b.at(S_CODE, lambda: [b.i(name, **operands) for name, operands in instructions])

        return body

    programs.append(machine_program("mxr", mstatus_bit(19, ("lw", {"rd": 6, "rs1": 20}))))
    programs.append(machine_program("tvm-satp", mstatus_bit(20, ("csrrs", {"rd": 6, "csr": CSRS["satp"]}))))
    programs.append(machine_program("tvm-sfence.vma", mstatus_bit(20, ("sfence.vma", {}))))
    programs.append(machine_program("tw", mstatus_bit(21, ("wfi", {}))))
    programs.append(machine_program("tsr", mstatus_bit(22, ("sret", {}))))

    def tables_without_pmp(b: Builder) -> None:
        """PMP refuses the page tables after a translation has used them, and no `sfence.vma` follows."""
        b.csrw("pmpaddr0", napot(L2, 0x1000))
        b.csrw("pmpaddr1", ALLOW_ALL[1])
        b.csrw("pmpcfg0", ALLOW_ALL[0] << 8)
        b.dword(L2 + 8 * 2, L1 >> 2 | V)
        b.dword(L1, L0 >> 2 | V)
        b.dword(L0 + 8 * 4, S_CODE >> 2 | V | X | A)
        b.csrw("satp", 8 << 60 | L2 >> 12)
        b.at(S_CODE, lambda: b.i("ecall"))
        b.enter(PRIV_S, S_CODE)
        b.csrw("pmpcfg0", ALLOW_ALL[0] << 8 | NAPOT)
        b.enter(PRIV_S, S_CODE)

    programs.append(machine_program("pmp-without-sfence.vma", tables_without_pmp))

    def mprv(b: Builder) -> None:
        """A store in M-mode with the rights of U-mode, which PMP refuses."""
        b.li(20, page)
        b.li(5, 0xA00000000 | 1 << 17)
        b.i("csrrw", rs1=5, csr=CSRS["mstatus"])
        b.i("sd", rs1=20, rs2=5)

    programs.append(machine_program("mprv", mprv))

    def return_with_mprv(name: str, mstatus: int):
        """MPIE and SPIE are set as well."""

        def body(b: Builder) -> None:
            b.csrw("pmpaddr0", ALLOW_ALL[1])
            b.csrw("pmpcfg0", ALLOW_ALL[0])
            b.csrw(name[0] + "epc", U_CODE)
            b.csrw("mstatus", 0xA00000000 | 1 << 17 | 0xA0 | mstatus)
            b.i(name)
            b.at(U_CODE, lambda: b.i("ecall"))

        return body

    programs += [machine_program(f"mret-with-mprv-to-mode-{mode}", return_with_mprv("mret", mode << 11)) for mode in (0, 1, 3)]
    programs.append(machine_program("sret-with-mprv", return_with_mprv("sret", 1 << 8)))

    def uart(b: Builder) -> None:
        b.li(20, UART)
        b.i("addi", rd=5, imm=0x5A)
        for offset in (0, 1, 5, 7):
            b.i("lbu", rd=6, rs1=20, imm=offset)
        b.i("sb", rs1=20, rs2=5)
        b.i("sb", rs1=20, rs2=5, imm=3)

    programs.append(machine_program("uart", uart))
    programs.append(machine_program("uart-register-reads-back", lambda b: [uart(b), b.i("lbu", rd=7, rs1=20, imm=3)]))
    programs.append(machine_program("uart-wide-access", lambda b: [uart(b), b.i("sw", rs1=20, rs2=5)]))
    programs.append(machine_program("uart-window", lambda b: [uart(b), b.i("lb", rd=7, rs1=20, imm=8)]))

    def uart_from_user_mode(b: Builder) -> None:
        pointer(b, 20, UART)
        b.i("sb", rs1=20, rs2=20, imm=0)
        b.i("lbu", rd=6, rs1=20, imm=5)

    programs.append(user_program("uart-behind-pmp", uart_from_user_mode, ((NAPOT, napot(UART, 0x1000)),)))

    def many_bytes(b: Builder) -> None:
        """More bytes than a small buffer holds."""
        b.li(20, UART)
        b.i("addi", rd=COUNTER, imm=20)
        for _ in range(16):
            b.i("sb", rs1=20, rs2=COUNTER)
        b.i("addi", rd=COUNTER, rs1=COUNTER, imm=-1)
        b.i("bne", rs1=COUNTER, imm=-4 * 17)

    programs.append(machine_program("uart-320-bytes", many_bytes))

    def one(name: str, *instructions: tuple[str, dict[str, int]]) -> None:
        programs.append(machine_program(name, lambda b: [b.li(5, MASK64), b.li(6, 12345), *(b.i(n, **o) for n, o in instructions)]))

    one("unknown-csr", ("csrrw", {"rs1": 5, "csr": CSRS["mscratch"]}), ("csrrs", {"rd": 7, "csr": CSRS["mscratch"]}))
    unmodelled = [CSRS[name] for name in ("mcounteren", "scounteren", "menvcfg", "senvcfg", "medeleg", "mideleg")]
    one("other-unmodelled-csrs", *(("csrrw", {"rs1": 5, "csr": csr}) for csr in unmodelled), ("csrrs", {"rd": 7, "csr": unmodelled[-1]}))
    one("interrupt-csrs", *(("csrrw", {"rs1": 5, "csr": CSRS[name]}) for name in ("mie", "mip")), ("csrrs", {"rd": 7, "csr": CSRS["mip"]}), ("csrrs", {"rd": 7, "csr": CSRS["mie"]}))
    one("misa", ("csrrs", {"rd": 7, "csr": CSRS["misa"]}))
    one("minstret", ("csrrs", {"rd": 7, "csr": CSRS["minstret"]}))
    one("mcycle", ("csrrs", {"rd": 7, "csr": CSRS["mcycle"]}), ("csrrw", {"rs1": 5, "csr": CSRS["mcycle"]}), ("csrrs", {"rd": 7, "csr": CSRS["mcycle"]}))
    one("ebreak", ("ebreak", {}), ("csrrs", {"rd": 7, "csr": CSRS["mtval"]}))
    one("reserved-pmpcfg", ("csrrwi", {"rs1": PMP_W, "csr": CSRS["pmpcfg0"]}))
    one("csrrsi-reserved-pmpcfg", ("csrrsi", {"rs1": PMP_W, "csr": CSRS["pmpcfg0"]}))
    one("csrrsi-mtvec-mode", ("csrrsi", {"rs1": 2, "csr": CSRS["mtvec"]}))
    one("mstatus-fields", ("csrrw", {"rs1": 5, "csr": CSRS["mstatus"]}))
    one("mtvec-mode", ("csrrwi", {"rd": 7, "rs1": 0, "csr": CSRS["mtvec"]}), ("addi", {"rd": 7, "rs1": 7, "imm": 3}), ("csrrw", {"rs1": 7, "csr": CSRS["mtvec"]}), ("ecall", {}))
    programs.append(machine_program("reserved-fence", lambda b: [b.word(encode("fence") | funct3 << 12) for funct3 in range(8)]))

    def short_handler(b: Builder) -> None:
        for name, operands in (("csrrs", {"rd": 5, "csr": CSRS["mepc"]}), ("addi", {"rd": 5, "rs1": 5, "imm": 4}), ("csrrw", {"rs1": 5, "csr": CSRS["mepc"]}), ("mret", {})):
            b.i(name, **operands)

    # Every CSR instruction has its own check in the Lean models. These addresses are next to a CSR that exists, and
    # none of them is read-only, so that only the check whether the CSR exists can refuse the access.
    gaps = [csr for csr in range(0xC00) if not csr_exists(csr) and (csr_exists(csr - 1) or csr_exists(csr + 1))]
    absent = [*gaps, 0x000, 0x7C0, CSRS["merasure"] - 1, CSRS["mtoggle"] + 1]

    def absent_csrs(name: str):
        return lambda b: [b.at(HANDLER, lambda: short_handler(b)), *(b.i(name, rd=6, rs1=1, csr=csr) for csr in absent)]

    programs += [machine_program(f"{name}-of-csrs-that-do-not-exist", absent_csrs(name)) for names in CSR_OPS.values() for name in names]

    def csr_sweep(first: int) -> Program:
        """Reads 256 CSR addresses, except the few that a rule of `compare.py` is about. Longer programs are slow in Lean."""
        skip = {CSRS[name] for name in ("sstatus", "misa", "mcycle", "minstret", "merasure", "mtoggle")}
        start = DRAM + 0x8000

        def body(b: Builder) -> None:
            b.at(start, lambda: [*(b.i("csrrs", rd=6, csr=csr) for csr in range(first, first + 256) if csr not in skip), b.i("wfi")])
            b.at(HANDLER, lambda: short_handler(b))
            b.i("jal", imm=start - b.pc)

        program = machine_program(f"csr-sweep-from-{first:03x}", body)
        program.steps = 1500
        return program

    programs += [csr_sweep(first) for first in range(0, 1 << 12, 256)]

    def csr_values(csr: str, values: list[int]):
        """Writes each value and reads what the machine made of it. No other memory access is between the writes."""

        def body(b: Builder) -> None:
            for start in range(0, len(values), len(DATA_REGS)):
                pairs = list(zip(DATA_REGS, values[start:]))
                for reg, value in pairs:
                    b.li(reg, value)
                for reg, _ in pairs:
                    b.i("csrrw", rd=20, rs1=reg, csr=CSRS[csr])
            b.i("csrrs", rd=20, csr=CSRS[csr])

        return body

    patterns = [MASK64, 0, 0x5555555555555555, 0xAAAAAAAAAAAAAAAA, 1, 2, 3, 0x1000, 0x800, 0x1800]
    modes = [mode << 60 | L2 >> 12 for mode in (0, 8, 1, 9, 10, 8, 15)]
    bytes_without_lock = [sum((8 * i + j) << 8 * j for j in range(8)) for i in range(16)]
    for csr, values in {
        **dict.fromkeys(("mstatus", "sstatus"), patterns),
        **dict.fromkeys(("mtvec", "stvec", "mepc", "sepc"), [DRAM + low for low in (1, 2, 0, 3, 5, 6, 4, 7)]),
        "satp": modes,
        "pmpcfg0": bytes_without_lock,
    }.items():
        programs.append(machine_program(f"values-of-{csr}", csr_values(csr, values)))

    def operand_pairs(name: str):
        def body(b: Builder) -> None:
            b.li(5, MASK64)
            b.li(6, 12345)
            b.li(7, 1 << 63)
            b.li(8, 0xFFFFFFFF80000000)
            for rs1, rs2 in ((5, 6), (6, 5), (6, 0), (7, 5), (8, 5), (7, 0), (8, 0)):  # the last four are the special cases of the divisions
                b.i(name, rd=9, rs1=rs1, rs2=rs2)

        return body

    for names in ALU.values():
        programs += [machine_program(f"op-{name}", operand_pairs(name)) for name in names]
    for name in SHIFT_IMM["isa"]:
        one(f"op-{name}", (name, {"rd": 7, "rs1": 5, "imm": 31}))
    for name in CSR_OPS["isa"]:
        one(f"op-{name}", (name, {"rd": 7, "rs1": 9, "csr": CSRS["mtval"]}))
    one("op-sfence.vma", ("sfence.vma", {}))

    def reserved_system_words(b: Builder) -> None:
        for name in ("ecall", "ebreak", "sret", "wfi", "mret", "sfence.vma"):
            b.word(encode(name) | 1 << 7)  # rd = 1
        for name in ("ecall", "ebreak", "sret", "wfi", "mret"):
            b.word(encode(name) | 1 << 15)  # rs1 = 1

    programs.append(machine_program("reserved-system-words", reserved_system_words))
    one("op-pp.mac61", ("pp.mac61", {"rd": 7, "rs1": 5, "rs2": 6, "rs3": 6}))
    one("op-pp.zeroize", ("pp.zeroize", {"rd": 7, "rs1": 6}))
    one("erasure-counter", ("csrrs", {"rd": 7, "csr": CSRS["merasure"]}))
    for csr in ("sstatus", "stvec", "sscratch", "sepc", "scause", "stval"):
        one(f"csr-{csr}", ("csrrw", {"rs1": 5, "csr": CSRS[csr]}), ("csrrs", {"rd": 7, "csr": CSRS[csr]}))
    one("op-sret", ("sret", {}))
    one("sret-with-every-bit-of-mstatus", ("csrrw", {"rs1": 5, "csr": CSRS["mstatus"]}), ("sret", {}))

    def mac_unit(b: Builder) -> None:
        b.li(20, MMIO)
        for i, value in ((0, 0x1234567890ABCDEF), (1, MASK64), (2, 0x0FEDCBA987654321), (4, 5), (8, 0x18)):
            b.li(5, value)
            b.i("sd", rs1=20, rs2=5, imm=8 * i)
        for i in range(10):
            b.i("ld", rd=6, rs1=20, imm=8 * i)

    programs.append(machine_program("mac-unit", mac_unit))

    # The first access to the devices, because the comparison with `Stage3Isa` ends there.
    program = machine_program("zeroizer", lambda b: [b.li(20, MMIO), b.i("addi", rd=5, imm=0x18), b.i("sd", rs1=20, rs2=5, imm=0x40)])
    program.words |= {VAULT + 0x18: 0x89ABCDEF, VAULT + 0x1C: 0x01234567}
    programs.append(program)

    def locked_mac_unit(b: Builder) -> None:
        """A locked PMP entry forbids M-mode first every access to the devices and then the stores."""
        for i, permissions in enumerate((0, PMP_R)):
            b.csrw(f"pmpaddr{i}", napot(MMIO + 0x40 * (1 - i), 0x40))
            b.csrw("pmpcfg0", (LOCK | NAPOT | permissions) << 8 * i)
        b.li(20, MMIO)
        for offset in (0x40, 0, 0x20):
            b.i("sd", rs1=20, rs2=5, imm=offset)
        b.i("ld", rd=6, rs1=20, imm=0x40)
        b.i("ld", rd=6, rs1=20)

    programs.append(machine_program("mac-unit-behind-pmp", locked_mac_unit))

    def vault(b: Builder) -> None:
        pointer(b, 20, VAULT)
        b.i("ld", rd=6, rs1=20, imm=-4)  # starts below the vault, so the check for the vault does not apply
        for name in ("ld", "lwu", "lhu", "lbu"):
            b.i(name, rd=6, rs1=20)
        b.i("sd", rs1=20, rs2=20, imm=8)

    program = user_program("vault-from-user-mode", vault)
    program.words |= {VAULT: 0x89ABCDEF, VAULT + 4: 0x01234567}
    programs.append(program)

    def tables(b: Builder) -> None:
        leaf = V | R | W | X | U | A | D
        b.dword(L2 + 8 * 2, L1 >> 2 | V)
        b.dword(L1, L0 >> 2 | V)
        b.dword(L0 + 8 * 2, U_CODE >> 2 | leaf)
        b.dword(L0 + 8 * 3, DATA_PAGES[1] >> 2 | leaf)
        b.dword(DATA_PAGES[1], 0x1122334455667788)
        b.csrw("satp", 8 << 60 | L2 >> 12)

    def translated(b: Builder) -> None:
        pointer(b, 20, page)
        b.i("add", rd=7, rs1=20, rs2=20)
        b.i("ld", rd=6, rs1=20)
        b.i("sd", rs1=20, rs2=20, imm=8)
        pointer(b, 20, page + 0x1000)  # is not mapped
        for name, width in (*LOADS.items(), *STORES.items()):
            for offset in sorted({-width, 1 - width, -1, 0}):  # the first ends with the page, the next two cross its end
                b.i(name, rs1=20, imm=offset, **({"rs2": 20} if name in STORES else {"rd": 6}))

    programs.append(user_program("user-mode-under-sv39", translated, before=tables))

    def reserved_entries(level: int, bits: list[int]):
        """Entries at `level` with one of the `bits`, each of them behind a correct one of the same kind."""
        table, first, size = {0: (L0, 16, 0x1000), 1: (L1, 2, 0x200000), 2: (L2, 3, 0x40000000)}[level]
        entry = {0: DATA_PAGES[1] >> 2 | V | R | W | U | A | D, 1: L0 >> 2 | V, 2: L1 >> 2 | V}[level]

        def before(b: Builder) -> None:
            tables(b)
            for i, bit in enumerate([None, *bits]):
                b.dword(table + 8 * (first + i), entry | (0 if bit is None else 1 << bit))
            b.li(20, (DRAM if level < 2 else 0) + first * size + (page - DRAM if level else 0))
            b.li(21, size)

        def body(b: Builder) -> None:
            for _ in range(len(bits) + 1):
                b.i("ld", rd=6, rs1=20)
                b.i("add", rd=20, rs1=20, rs2=21)

        return user_program(f"reserved-bits-at-level-{level}-from-{bits[0]}", body, before=before)

    high = list(range(54, 64))
    programs += [reserved_entries(level, bits) for level, bits in ((0, high), (1, high), (2, high), (1, [4, 6, 7]), (2, [4, 6, 7]))]

    def jump_over_a_page_end(kind: str):
        def body(b: Builder) -> None:
            if kind == "jalr":
                b.i("auipc", rd=1, imm=0x1000)
                b.i("jalr", rd=1, rs1=1, imm=-2)
            else:
                b.i("bgeu", imm=0xFFE)

        return body

    for kind in ("jalr", "bgeu"):
        programs.append(user_program(f"misaligned-{kind}-to-the-end-of-a-page", jump_over_a_page_end(kind), before=tables))

    # Two superpages whose physical address is not a multiple of their size, and two addresses that are not canonical.
    bad_addresses = dict(zip(POINTER_REGS, (0x40000000, 0x80200000, page | 1 << 39, page | 1 << 63)))

    def bad_superpages(b: Builder) -> None:
        tables(b)
        for entry in (L2 + 8 * 1, L1 + 8 * 1):
            b.dword(entry, DATA_PAGES[1] >> 2 | V | R | W | U | A | D)
        for reg, address in bad_addresses.items():
            b.li(reg, address)

    def stopped_by_a_trap(b: Builder) -> None:
        tables(b)
        b.i("csrrw", csr=CSRS["mtvec"])

    # The step that stops the machine counts its page-table walk too.
    programs.append(user_program("trap-without-handler-under-sv39", lambda b: None, before=stopped_by_a_trap))

    def use_bad_addresses(b: Builder) -> None:
        for reg in bad_addresses:
            b.i("ld", rd=6, rs1=reg)
            b.i("sd", rs1=reg, rs2=5)

    programs.append(user_program("addresses-that-sv39-refuses", use_bad_addresses, before=bad_superpages))

    # The page tables themselves are under PMP: a walk needs read permission for each of them.
    for name, table in {"l2": L2, "l1": L1, "l0": L0}.items():
        for access, cfg in {"no": 0, "read": PMP_R}.items():
            programs.append(user_program(f"page-table-{name}-{access}-access", translated, ((NAPOT | cfg, napot(table, 0x1000)),), before=tables))
    return programs
