"""Test programs for the lockstep test: a fixed list of short ones and any number of random ones.

A random program sets up PMP and, in some programs, Sv39 page tables, and then alternates between
M-mode code and code in U-mode or S-mode. Its loads and stores go to addresses next to a boundary of a
page, a PMP entry or a device. Three profiles keep the models comparable for most of a program:

- `base` uses what all three machines have: RV64I without most of the `*w` instructions, `mul`, `mulhu`,
  Zicsr, PMP, M-mode with MPRV, and U-mode.
- `isa` adds the rest of what `Stage3Isa` has: S-mode with its CSRs and `sret`, Sv39, MXR, TVM, TW, TSR, `*w` and all of M.
- `soc` adds what only the SoC core has: `custom-0` and the devices.
"""
from __future__ import annotations

import random
from dataclasses import dataclass, field

from rv64 import CSR_RANGES, CSRS, LOADS, MASK64, STORES, TABLE, WORDS, csr_exists, decode, encode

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
SPP, MPRV, SUM, MXR, TVM, TW, TSR = (1 << bit for bit in (8, *range(17, 23)))  # fields of `mstatus`
PMP_R, PMP_W, OFF, TOR, NA4, NAPOT, LOCK = 1, 2, 0, 8, 16, 24, 128  # fields of a pmpcfg byte

ALU = {
    "base": ["add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "addw", "mul", "mulhu"],
    "isa": ["subw", "sllw", "srlw", "sraw", "divu", "remu", "mulh", "mulhsu", "div", "rem", "mulw", "divw", "divuw", "remw", "remuw"],
    "soc": [],
}
MULTIPLICATIONS = ["mul", "mulh", "mulhsu", "mulhu", "mulw", "div", "divu", "rem", "remu", "divw", "divuw", "remw", "remuw"]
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
        """`mret` to `entry`, with only the `set_bits` of the fields of `mstatus` that act on S-mode and U-mode. After the
        next `ecall` there, execution goes on behind this `mret`."""
        start = self.pc
        self.i("auipc", rd=RESUME)
        self.i("addi", rd=RESUME, rs1=RESUME)  # the offset follows below
        self.li(SCRATCH2, 0x1800 | SUM | MXR | TVM | TW | TSR)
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
        self.status = 0  # the fields of `mstatus` that the present S-mode or U-mode code runs with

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
                only_execute = rng.random() < 0.08  # a load needs MXR
                leaf = self.flags((V | X | A | D if only_execute else data) | rng.choice([0, U, U]))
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
        names = ["mepc", "mcause", "mtval", pmpaddr, pmpaddr, "pmpcfg0", "satp", "mscratch", "mcycle", "minstret"]
        if priv != PRIV_M:
            names += ["satp", "mstatus", "cycle"]
        elif rng.random() < 0.4:  # only read, because the code that follows depends on most of them
            csr = rng.choice(["mstatus", "mtvec", "mcycle", "minstret", "mhartid", "cycle", "satp", "mie", "mip"])
            return self.i(name if name in ("csrrs", "csrrc") else "csrrs", rd=self.dest(), csr=CSRS[csr])
        if self.profile != "base" and rng.random() < 0.6:
            names = ["sstatus", "stvec", "sscratch", "sepc", "scause", "stval", "misa", "menvcfg", "senvcfg", "mie", "medeleg", "scounteren"]
            names += ["merasure", "mtoggle"] * 2 if self.profile == "soc" else []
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
            names += ["wfi" if priv == PRIV_U or self.status & TW else "word", "mret"]
        if self.profile != "base":
            names += ["sfence.vma", "sfence.vma"] + (["sret"] * 2 if priv == PRIV_S else ["word"])
        if self.profile == "soc":
            names += ["pp.mac61"] * 2 + ["pp.zeroize"] * 2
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

    def borrowed_rights(self) -> None:
        """Loads and stores in M-mode with MPRV. The `mret` of the handler leaves MPP = 0, so that after a trap the rights are
        those of U-mode. `li` is a load, so it cannot be used before MPRV is 0 again."""
        rng = self.rng
        self.li(SCRATCH2, 0x1800 | SUM | MXR)
        self.i("csrrc", rs1=SCRATCH2, csr=CSRS["mstatus"])
        self.li(SCRATCH2, MPRV | rng.choice([PRIV_U, PRIV_S, PRIV_S, PRIV_M]) << 11 | rng.choice([0, SUM]) | rng.choice([0, MXR]))
        self.i("csrrs", rs1=SCRATCH2, csr=CSRS["mstatus"])
        for _ in range(rng.randrange(2, 7)):
            self.memory()
        self.i("lui", rd=SCRATCH2, imm=MPRV)
        self.i("csrrc", rs1=SCRATCH2, csr=CSRS["mstatus"])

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
            if rng.random() < 0.4:
                self.borrowed_rights()
            priv = PRIV_U if self.profile == "base" else rng.choice([PRIV_U, PRIV_S])
            alias = rng.choice([0x40000000, 0xFFFFFFFF80000000]) - DRAM if translated and rng.random() < 0.15 else 0
            self.status = rng.choice([0, SUM]) if translated else 0
            if self.profile != "base":
                self.status |= sum(bit for bit in (MXR, TVM, TW, TSR) if rng.random() < 0.25)
            self.enter(priv, code[priv] + alias & MASK64, self.status)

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

SATP = 8 << 60 | 0xA5A5 << 44 | L2 >> 12  # Sv39 with an ASID, which changes no translation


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


def short_handler(b: Builder) -> None:
    """Goes on after the instruction that trapped, whatever the cause was. It changes x5."""
    forms = (("csrrs", {"rd": 5, "csr": CSRS["mepc"]}), ("addi", {"rd": 5, "rs1": 5, "imm": 4}), ("csrrw", {"rs1": 5, "csr": CSRS["mepc"]}), ("mret", {}))
    b.at(HANDLER, lambda: [b.i(name, **operands) for name, operands in forms])


def pointer(b: Builder, rd: int, value: int) -> None:
    """Puts an address into `rd` without a load, for code that must not depend on PMP or `satp`."""
    b.i("lui", rd=rd, imm=(value + 0x800 & 0xFFFFF000 ^ 1 << 31) - (1 << 31))
    b.i("slli", rd=rd, rs1=rd, imm=32)
    b.i("srli", rd=rd, rs1=rd, imm=32)
    b.i("addi", rd=rd, rs1=rd, imm=(value & 0xFFF ^ 0x800) - 0x800)


def directed_programs() -> list[Program]:
    """Short programs for single rules, and one for every difference that `compare.py` accepts."""
    return [
        *basic_programs(), *partial_access_programs(), *mstatus_programs(), *superpage_programs(), *walk_programs(), *csr_programs(),
        *privilege_programs(), *pmp_programs(), *address_programs(), *reserved_word_programs(), *multiplication_programs(),
    ]  # fmt: skip


def basic_programs() -> list[Program]:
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

    # A trap without a handler goes to address 0, where the fetch fails, so that the machine traps there again and again.
    programs.append(Program("trap-without-handler", 5, {DRAM: encode("addi", rd=5, imm=1), DRAM + 4: 0xFFFFFFFF}))
    for name in ("ecall", "ebreak"):
        programs.append(Program(f"{name}-without-handler", 5, {DRAM: encode(name)}))

    def handler_at_0(mtvec: int, name: str, **operands: int):
        def body(b: Builder) -> None:
            b.csrw("mstatus", 0xA00001888)
            b.csrw("mtvec", mtvec)
            b.i(name, **operands)

        return body

    programs.append(machine_program("load-without-handler", handler_at_0(0, "ld", rd=6)))
    programs.append(machine_program("handler-at-0-in-vectored-mode", handler_at_0(1, "ecall")))  # `mtvec` is not 0
    for program in programs[-2:]:
        program.steps = 14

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

    def tables_without_pmp(b: Builder) -> None:
        """PMP refuses the page tables after a translation has used them, and no `sfence.vma` follows."""
        b.csrw("pmpaddr0", napot(L2, 0x1000))
        b.csrw("pmpaddr1", ALLOW_ALL[1])
        b.csrw("pmpcfg0", ALLOW_ALL[0] << 8)
        b.dword(L2 + 8 * 2, L1 >> 2 | V)
        b.dword(L1, L0 >> 2 | V)
        b.dword(L0 + 8 * 4, S_CODE >> 2 | V | X | A)
        b.csrw("satp", SATP)
        b.at(S_CODE, lambda: b.i("ecall"))
        b.enter(PRIV_S, S_CODE)
        b.csrw("pmpcfg0", ALLOW_ALL[0] << 8 | NAPOT)
        b.enter(PRIV_S, S_CODE)

    programs.append(machine_program("pmp-without-sfence.vma", tables_without_pmp))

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

    one("misa", ("csrrs", {"rd": 7, "csr": CSRS["misa"]}))
    one("ebreak", ("ebreak", {}), ("csrrs", {"rd": 7, "csr": CSRS["mtval"]}))
    one("reserved-pmpcfg", ("csrrwi", {"rs1": PMP_W, "csr": CSRS["pmpcfg0"]}))
    one("csrrsi-reserved-pmpcfg", ("csrrsi", {"rs1": PMP_W, "csr": CSRS["pmpcfg0"]}))
    one("csrrsi-mtvec-mode", ("csrrsi", {"rs1": 2, "csr": CSRS["mtvec"]}))
    one("mstatus-fields", ("csrrw", {"rs1": 5, "csr": CSRS["mstatus"]}))
    for csr in ("mcause", "scause"):
        one(f"{csr}-that-no-trap-has", ("csrrwi", {"rs1": 10, "csr": CSRS[csr]}))
    one("mtvec-mode", ("csrrwi", {"rd": 7, "rs1": 0, "csr": CSRS["mtvec"]}), ("addi", {"rd": 7, "rs1": 7, "imm": 3}), ("csrrw", {"rs1": 7, "csr": CSRS["mtvec"]}), ("ecall", {}))
    programs.append(machine_program("reserved-fence", lambda b: [b.word(encode("fence") | funct3 << 12) for funct3 in range(8)]))

    # Every CSR instruction has its own check in the Lean models. These addresses are next to a CSR that exists, and
    # none of them is read-only, so that only the check whether the CSR exists can refuse the access.
    gaps = [csr for csr in range(0xC00) if not csr_exists(csr) and (csr_exists(csr - 1) or csr_exists(csr + 1))]
    absent = [*gaps, 0x000, 0x7C0, CSRS["merasure"] - 1, CSRS["mtoggle"] + 1]

    def absent_csrs(name: str):
        return lambda b: [short_handler(b), *(b.i(name, rd=6, rs1=1, csr=csr) for csr in absent)]

    programs += [machine_program(f"{name}-of-csrs-that-do-not-exist", absent_csrs(name)) for names in CSR_OPS.values() for name in names]

    def csr_sweep(first: int) -> Program:
        """Reads 256 CSR addresses, except the few that a rule of `compare.py` is about. Longer programs are slow in Lean."""
        skip = {CSRS[name] for name in ("sstatus", "misa", "merasure", "mtoggle")}
        start = DRAM + 0x8000

        def body(b: Builder) -> None:
            b.at(start, lambda: [*(b.i("csrrs", rd=6, csr=csr) for csr in range(first, first + 256) if csr not in skip), b.i("wfi")])
            short_handler(b)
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
    modes = [mode << 60 | L2 >> 12 for mode in (0, 8, 1, 9, 10, 8, 15)] + [8 << 60 | 0xFFFF << 44 | L2 >> 12, SATP]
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
            for rs1, rs2 in ((5, 6), (6, 5), (6, 0)):
                b.i(name, rd=9, rs1=rs1, rs2=rs2)

        return body

    for names in ALU.values():
        programs += [machine_program(f"op-{name}", operand_pairs(name)) for name in names if name not in MULTIPLICATIONS]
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

    # Without the C extension a word with other low bits than 11 is illegal, and `mtval` holds all its 32 bits.
    words = [high | low for high in (0, 0x4500, 0xFFFC, 0xABCD0000, 0x12345678, 0xFFFFFFFC) for low in range(3)]
    programs.append(machine_program("compressed-words", lambda b: [b.word(w) for w in words]))
    one("op-pp.mac61", ("pp.mac61", {"rd": 7, "rs1": 5, "rs2": 6, "rs3": 6}))
    one("op-pp.zeroize", ("pp.zeroize", {"rd": 7, "rs1": 6}))
    one("erasure-counter", ("csrrs", {"rd": 7, "csr": CSRS["merasure"]}))
    one("op-sret", ("sret", {}))
    one("sret-with-every-bit-of-mstatus", ("csrrw", {"rs1": 5, "csr": CSRS["mstatus"]}), ("sret", {}))

    def mac_unit(b: Builder) -> None:
        b.li(20, MMIO)
        for i, value in ((0, 0x1234567890ABCDEF), (1, MASK64), (2, 0x0FEDCBA987654321), (4, 5), (3, 9), (5, 10), (6, 11), (7, 12), (8, 0x18)):
            b.li(5, value)
            b.i("sd", rs1=20, rs2=5, imm=8 * i)
        for i in range(10):
            b.i("ld", rd=6, rs1=20, imm=8 * i)

    programs.append(machine_program("mac-unit", mac_unit))

    # The first access to the devices, because the comparison with `Stage3Isa` ends there.
    program = machine_program("zeroizer", lambda b: [b.li(20, MMIO), b.i("addi", rd=5, imm=0x18), b.i("sd", rs1=20, rs2=5, imm=0x40)])
    program.words |= {VAULT + 0x18: 0x89ABCDEF, VAULT + 0x1C: 0x01234567}
    programs.append(program)

    # The bits 3 to 11 of the operand select the doubleword that becomes 0.
    slots = (0xFFF, 0x800, 0x7F8, MASK64 ^ 0xFF0)

    def zeroize(name: str):
        def body(b: Builder) -> None:
            b.li(20, MMIO)
            for i, slot in enumerate(slots):
                b.li(5 + i, slot)
            for reg in range(5, 5 + len(slots)):
                b.i(name, **({"rs1": 20, "rs2": reg, "imm": 0x40} if name == "sd" else {"rd": 9, "rs1": reg}))

        return body

    for name in ("sd", "pp.zeroize"):
        program = machine_program(f"slots-of-the-vault-{name}", zeroize(name))
        program.words |= {VAULT + (slot & 0xFF8) + i: 0x01234567 + slot % 0x1000 for slot in slots for i in (0, 4)}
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
        b.csrw("satp", SATP)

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

    def no_handler(b: Builder) -> None:
        tables(b)
        b.i("csrrw", csr=CSRS["mtvec"])

    program = user_program("trap-without-handler-under-sv39", lambda b: None, before=no_handler)
    program.steps = 40
    programs.append(program)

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


# What the pages from virtual address 0x80000000 on are for S-mode and U-mode: (physical address, rights). The pages 3 and 5
# are exchanged, so that a virtual address is not taken for a physical one. M-mode code runs in page 0 and U-mode code in page 2.
PAGES = {
    0: (DRAM, R | W | X), 2: (U_CODE, R | W | X | U), 3: (DATA_PAGES[1], R | W | U), 4: (S_CODE, R | W | X), 5: (DATA_PAGES[0], R | W | U),
    6: (DATA_PAGES[2], R | W), 7: (DATA_PAGES[3], X), 8: (DATA_PAGES[3], X | U), 9: (MMIO, R | W), 10: (UART, R | W | U), 11: (VAULT, R | W | U),
}  # fmt: skip


def map_pages(b: Builder) -> None:
    b.dword(L2 + 8 * 2, L1 >> 2 | V)
    b.dword(L1, L0 >> 2 | V)
    for page, (address, rights) in PAGES.items():
        b.dword(L0 + 8 * page, address >> 2 | rights | V | A | D)
    b.csrw("satp", SATP)


def allow_everything(b: Builder) -> None:
    b.csrw("pmpaddr0", ALLOW_ALL[1])
    b.csrw("pmpcfg0", ALLOW_ALL[0])


def fill_data(program: Program) -> Program:
    """Puts a different word at the start of each doubleword that the programs below read."""
    for number, address in enumerate((*DATA_PAGES, VAULT)):
        program.words |= {address + i: 0x11111111 * (number + 1) + i for i in range(0, 64, 4)}
    return program


def access(name: str, pointer: int, imm: int = 0) -> tuple[str, dict[str, int]]:
    """A load into x6 or a store of x5."""
    return name, {"rs1": pointer, "imm": imm, **({"rs2": 5} if name in STORES else {"rd": 6})}


def set_mstatus(b: Builder, clear: int, bits: int) -> None:
    """`clear` and `bits` are registers. Nothing is loaded, so it can be used while MPRV is set."""
    b.i("csrrc", rs1=clear, csr=CSRS["mstatus"])
    b.i("csrrs", rs1=bits, csr=CSRS["mstatus"])


def partial_access_programs() -> list[Program]:
    """Accesses of which PMP refuses a part. `mtval` is the address of the first refused byte, but the one of the access if
    that is aligned or leaves RAM."""
    page = DATA_PAGES[0]
    programs = []

    def around_a_word(b: Builder) -> None:
        for name, width in (("lh", 2), ("lw", 4), ("ld", 8), ("sh", 2), ("sw", 4), ("sd", 8)):
            for offset in range(9 - width, 12):  # every access that touches the word at offset 8
                b.i("addi", rd=5, rs1=5, imm=1)
                b.i(name, **access(name, 20, offset)[1])
        for offset in (0x20, 0x28):  # aligned, and the entry decides about the upper or the lower half only
            for name in ("ld", "sd"):
                b.i(name, **access(name, 20, offset)[1])

    def registers(address: int, mapped: bool):
        def before(b: Builder) -> None:
            if mapped:
                map_pages(b)
            b.li(20, address)
            b.li(5, 0x1122334455667788)

        return before

    for kind, rights in (("refused", 0), ("read-only", PMP_R)):
        entries = tuple((NA4 | rights, page + offset >> 2) for offset in (8, 0x24, 0x28))
        for where, address in (("", page), ("-under-sv39", 0x80005000)):
            program = user_program(f"accesses-around-a-{kind}-word{where}", around_a_word, entries, before=registers(address, bool(where)))
            program.steps = 800
            programs.append(fill_data(program))

    def end_of_ram(b: Builder) -> None:
        for name, width in (("lw", 4), ("ld", 8), ("sw", 4), ("sd", 8)):
            for offset in range(1 - width, 0):
                b.i(name, **access(name, 20, offset)[1])
        b.i("ld", rd=6, rs1=20, imm=-11)  # ends in the last word, which PMP refuses

    end = DRAM + DRAM_SIZE
    programs.append(user_program("accesses-over-the-end-of-ram-behind-pmp", end_of_ram, ((NA4, end - 4 >> 2),), before=registers(end, False)))

    def pages_in_a_row(b: Builder) -> None:
        """Maps the page after 0x80005000, so that U-mode may use it, to a page whose address is a multiple of 6."""
        registers(0x80006000, True)(b)
        b.dword(L0 + 8 * 6, DATA_PAGES[3] >> 2 | V | R | W | U | A | D)

    # An access across a page has two pieces in the Sail model. A piece of 6 bytes at a multiple of 6 counts as aligned there,
    # so that no two PMP entries may decide about it, also if both allow it.
    for name in ("ld", "sd"):
        for piece, imm, word in (("first", -6, page + 0xFFC), ("second", -2, DATA_PAGES[3] + 4)):
            use = access(name, 20, imm)
            program = user_program(f"{name}-across-a-page-with-two-entries-for-the-{piece}-piece", lambda b: b.i(use[0], **use[1]), ((NA4 | 7, word >> 2),), before=pages_in_a_row)
            programs.append(fill_data(program))

    def with_mprv(address: int, mapped: bool):
        """No PMP entry decides about the word at offset 8, so that M-mode may use it and the other modes may not."""

        def body(b: Builder) -> None:
            for i, bound in enumerate((page + 8 >> 2, page + 12 >> 2, (1 << 54) - 1)):
                b.csrw(f"pmpaddr{i}", bound)
            b.csrw("pmpcfg0", TOR | 7 | (TOR | 7) << 16)
            registers(address, mapped)(b)
            b.li(6, 0x1800)
            for i, mode in enumerate((PRIV_U, PRIV_S, PRIV_M)):
                b.li(7 + i, MPRV | SUM | mode << 11)
            for i in range(3):
                for name in ("ld", "sd", "lw", "sw"):
                    set_mstatus(b, 6, 7 + i)
                    b.i(name, rs1=20, imm=6, **({"rs2": 5} if name in STORES else {"rd": 10}))

        return body

    for where, address in (("", page), ("-under-sv39", 0x80005000)):
        programs.append(fill_data(machine_program(f"accesses-around-a-word-with-mprv{where}", with_mprv(address, bool(where)))))
    return programs


def mstatus_programs() -> list[Program]:
    """MPRV, MXR, TVM, TW and TSR."""
    programs = []

    def with_mprv(name: str, mode: int, bits: int, mapped: bool, addresses: list[int], names: tuple[str, ...] = ("ld", "sd")) -> None:
        """The accesses in M-mode with MPP = `mode`."""

        def body(b: Builder) -> None:
            allow_everything(b)
            if mapped:
                map_pages(b)
            b.li(5, 0x18)
            b.li(7, 0x1800 | MPRV | SUM | MXR)
            b.li(8, MPRV | mode << 11 | bits)
            for i, address in enumerate(addresses):
                b.li(20 + i, address)
            for i in range(len(addresses)):
                for access_name in names:
                    set_mstatus(b, 7, 8)  # each time, because the `mret` of the handler changes MPP
                    b.i(access_name, **access(access_name, 20 + i)[1])
            b.i("csrrs", rd=9, csr=CSRS["mstatus"])

        programs.append(fill_data(machine_program(f"mprv-to-mode-{mode}-{name}", body)))

    pages = [0x80003000, 0x80004000, 0x80006000, 0x80007000, 0x80008000]
    for mode in (PRIV_U, PRIV_S, PRIV_M):
        with_mprv("bare", mode, 0, False, pages[:2])
        for bits, name in ((0, "sv39"), (SUM, "sv39-sum"), (MXR, "sv39-mxr"), (SUM | MXR, "sv39-sum-mxr")):
            with_mprv(name, mode, bits, True, pages)
        # The comparison with one machine or another ends at each of these accesses, so they are alone in a program.
        for name in ("ld", "sd"):
            with_mprv(f"{name}-across-a-page", mode, SUM, True, [0x80005FFD], (name,))
            with_mprv(f"{name}-device", mode, SUM, False, [MMIO + 0x40], (name,))
            with_mprv(f"{name}-mapped-device", mode, SUM, True, [0x80009040], (name,))
        with_mprv("vault", mode, SUM, False, [VAULT], ("ld", "lw", "sd", "ld"))
        with_mprv("mapped-vault", mode, SUM, True, [0x8000B000], ("ld", "lw", "sd", "ld"))
        with_mprv("mapped-uart", mode, SUM, True, [0x8000A000], ("sb",))

    def in_mode(mode: int, bits: int, *instructions: tuple[str, dict[str, int]]):
        """The instructions with the `bits` of `mstatus`. x5 holds `satp`, and x20 to x24 point to the `pages`."""

        def body(b: Builder) -> None:
            allow_everything(b)
            map_pages(b)
            for i, address in enumerate(pages):
                b.li(20 + i, address)
            b.li(5, 8 << 60 | L2 >> 12)
            start = {PRIV_U: U_CODE, PRIV_S: S_CODE}.get(mode, b.pc)
            b.csrw("sepc", start + 4 * len(instructions) if mode != PRIV_M else S_CODE)  # for a `sret` that is not refused
            if mode == PRIV_M:
                b.csrw("mstatus", 0xA00000000 | bits)
                for name, operands in instructions:
                    b.i(name, **operands)
            else:
                b.at(start, lambda: [*(b.i(name, **operands) for name, operands in instructions), b.i("ecall")])
                b.enter(mode, start, bits)

        return body

    accesses = [access(name, 20 + i) for name in ("ld", "sd") for i in range(len(pages))]
    others = [("csrrs", {"rd": 6, "csr": CSRS[name]}) for name in ("sstatus", "stvec", "mcycle")]
    for mode in (PRIV_U, PRIV_S, PRIV_M):
        for name, bits, instructions in (
            ("mxr", MXR, accesses),
            ("tvm-satp", TVM, [*every_csr_form(CSRS["satp"], 5, 0), *others]),
            ("tvm-sfence.vma", TVM, [("sfence.vma", {"rs1": rs1, "rs2": rs2}) for rs1, rs2 in ((0, 0), (20, 0), (0, 20), (20, 21))] + others),
            ("tw", TW, [("wfi", {}), *others]),
            ("tsr", TSR, [("sret", {}), *others]),
            ("tsr-spp", TSR | SPP, [("sret", {}), *others]),
            ("spp", SPP, [("sret", {}), *others]),
        ):
            programs.append(fill_data(machine_program(f"{name}-in-mode-{mode}", in_mode(mode, bits, *instructions))))

    def fetch_with_mxr(b: Builder) -> None:
        """MXR changes nothing for a fetch from a page that can only be read and for one from a page that can only be executed,
        and SUM changes nothing for a fetch from a page of U-mode."""
        allow_everything(b)
        map_pages(b)
        b.at(DATA_PAGES[3], lambda: b.i("ecall"))
        for address in (0x80006000, 0x80007000, 0x80008000):
            b.enter(PRIV_S, address, SUM | MXR)

    programs.append(machine_program("mxr-fetch", fetch_with_mxr))

    def mprv_and(*instructions: tuple[str, dict[str, int]], bits: int = 0):
        """The instructions in M-mode with MPRV and MPP = 0. MPRV is only for loads and stores."""

        def body(b: Builder) -> None:
            b.li(5, VAULT + 0x18)
            b.csrw("mstatus", 0xA00000000 | MPRV | bits)
            for name, operands in instructions:
                b.i(name, **operands)

        return body

    programs.append(machine_program("mprv-sfence.vma", mprv_and(("sfence.vma", {}), ("sfence.vma", {"rs1": 5, "rs2": 5}), bits=TVM | TW)))
    # The comparison with one machine or another ends at each of these instructions, so they are alone in a program.
    for name, operands in (("pp.zeroize", {"rd": 6, "rs1": 5}), ("pp.mac61", {"rd": 6, "rs1": 5, "rs2": 5, "rs3": 5})):
        programs.append(fill_data(machine_program(f"mprv-{name}", mprv_and((name, operands)))))

    return programs


def superpage_programs() -> list[Program]:
    """Pages of 2 MiB and of 1 GiB. The models check the rights of a page at each level of the walk on their own."""
    programs = []
    full = V | A | D
    leaves = [full | rights | user for user in (0, U) for rights in (R, R | W, X, R | X)] + [V | R | W | X | user | bit for user in (0, U) for bit in (0, A, D)]
    first, sizes = 8, (0x200000, 0x40000000)  # the number of the first of these leaves in its table, and the size of a page

    def tables(b: Builder) -> None:
        """All leaves are for RAM. x20 and x21 point to the first page of each size, and x22 and x23 hold the sizes."""
        allow_everything(b)
        map_pages(b)
        for i, leaf in enumerate(leaves):
            for table in (L1, L2):
                b.dword(table + 8 * (first + i), DRAM >> 2 | leaf)
        for i, (start, size) in enumerate(zip((DRAM, 0), sizes)):
            b.li(20 + i, start + first * size + DATA_PAGES[0] - DRAM)
            b.li(22 + i, size)

    def loads_and_stores(mode: int, bits: int):
        def body(b: Builder) -> None:
            tables(b)
            b.li(7, 0x1800)
            b.li(8, MPRV | mode << 11 | bits)
            for pointer in (20, 21):
                for _ in leaves:
                    for name in ("ld", "sd"):
                        set_mstatus(b, 7, 8)
                        b.i(name, **access(name, pointer)[1])
                    b.i("addi", rd=5, rs1=5, imm=1)
                    b.i("add", rd=pointer, rs1=pointer, rs2=pointer + 2)

        return body

    for mode in (PRIV_U, PRIV_S):
        for bits, name in ((0, "none"), (SUM, "sum"), (MXR, "mxr"), (SUM | MXR, "sum-mxr")):
            program = fill_data(machine_program(f"superpages-in-mode-{mode}-{name}", loads_and_stores(mode, bits)))
            program.steps = 800
            programs.append(program)

    def fetches(mode: int, start: int, size: int):
        """SUM and MXR change nothing for a fetch."""

        def body(b: Builder) -> None:
            tables(b)
            b.at(U_CODE, lambda: b.i("ecall"))
            for i in range(len(leaves)):
                b.enter(mode, start + (first + i) * size + U_CODE - DRAM, SUM | MXR)

        return body

    for mode in (PRIV_U, PRIV_S):
        for start, size in zip((DRAM, 0), sizes):
            programs.append(machine_program(f"fetches-from-pages-of-{size:x}-in-mode-{mode}", fetches(mode, start, size)))
    return programs


def walk_programs() -> list[Program]:
    """Page-table entries and values of `satp` that end a walk early or that no other program has, for a load, a store and a
    fetch of U-mode and S-mode."""
    return [program for mode in (PRIV_U, PRIV_S) for program in walks_in_mode(mode)]


def walks_in_mode(mode: int) -> list[Program]:
    outside, high = DRAM + (1 << 28), 1 << 34  # no RAM is there, but there would be if the high bits of an address were lost
    leaf = V | R | W | X | A | D | (U if mode == PRIV_U else 0)
    first = 16  # the number of the first of these entries in its table

    def variants(address: int, pointer: bool) -> list[int]:
        """Two entries that are right, with one of the bits that are for software, and entries that are right except for one bit:
        V is 0, W is set without R, or a reserved bit is set."""
        good = address >> 2 | (V if pointer else leaf)
        return [good | 1 << 8, good | 1 << 9, good ^ V, good ^ (W if pointer else R), good | 1 << 54, good | 1 << 63, *(good | bit for bit in (U, A, D) if pointer)]

    entries = {
        L2: [outside >> 2 | V, L1 + high >> 2 | V, VAULT >> 2 | V, DRAM + high >> 2 | leaf, *(DRAM + (1 << bit) >> 2 | leaf for bit in (12, 20, 21, 29)), *variants(L1, True)],
        L1: [outside >> 2 | V, L0 + high >> 2 | V, VAULT >> 2 | V, DRAM + high >> 2 | leaf, *(DRAM + (1 << bit) >> 2 | leaf for bit in (12, 20)), *variants(L0, True)],
        L0: [S_CODE >> 2 | V, S_CODE + high >> 2 | leaf, *(S_CODE >> 2 | bits for bits in (leaf ^ D, leaf ^ A, leaf ^ R ^ W ^ A, leaf ^ W, leaf ^ R ^ W, leaf ^ X, leaf ^ U)), *variants(S_CODE, False)],
    }  # fmt: skip
    sizes = {L2: 1 << 30, L1: 1 << 21, L0: 1 << 12}
    offset = S_CODE - DRAM  # inside each page
    starts = {L2: (first << 30) + offset, L1: DRAM + (first << 21) + offset, L0: DRAM + (first << 12)}

    def tables(b: Builder) -> None:
        """x5 is stored, x7 and x8 are for `set_mstatus`. The vault holds three entries: one for its use as a table of
        each level."""
        allow_everything(b)
        map_pages(b)
        for table, values in entries.items():
            for i, value in enumerate(values):
                b.dword(table + 8 * (first + i), value)
        b.dword(VAULT, DRAM >> 2 | leaf)
        b.dword(VAULT + 8 * 4, S_CODE >> 2 | leaf)
        b.dword(VAULT + 8 * 2, L1 >> 2 | V)
        b.dword(L0 + 8 * 4, S_CODE >> 2 | leaf)
        b.at(S_CODE, lambda: b.i("ecall"))
        b.li(5, 0x0102030405060708)
        b.li(7, 0x1800 | MPRV)

    def use(b: Builder, fetch: bool) -> None:
        """A load and a store at offset 64 of x20, or a fetch from x20. The handler goes on behind the `mret`."""
        if fetch:
            b.i("auipc", rd=RESUME)
            b.i("addi", rd=RESUME, rs1=RESUME, imm=4 * 6)
            b.i("csrrw", rs1=20, csr=CSRS["mepc"])
            set_mstatus(b, 7, 8)
            b.i("mret")
        else:
            for name in ("ld", "sd"):
                set_mstatus(b, 7, 8)
                b.i(name, **access(name, 20, 64)[1])

    def every_entry(level: int, fetch: bool):
        def body(b: Builder) -> None:
            tables(b)
            b.li(8, mode << 11 | (0 if fetch else MPRV))
            b.li(20, starts[level])
            b.li(21, sizes[level])
            b.i("addi", rd=COUNTER, imm=len(entries[level]))
            start = b.pc
            use(b, fetch)
            b.i("add", rd=20, rs1=20, rs2=21)
            b.i("addi", rd=COUNTER, rs1=COUNTER, imm=-1)
            b.i("bne", rs1=COUNTER, imm=start - b.pc)

        return body

    def every_root(fetch: bool):
        roots = [root >> 12 | 8 << 60 for root in (outside, L2 + high, VAULT, L2)]

        def body(b: Builder) -> None:
            tables(b)
            b.li(8, mode << 11 | (0 if fetch else MPRV))
            b.li(20, S_CODE)
            for i, root in enumerate(roots):
                b.li(9 + i, root)
            for i in range(len(roots)):
                b.i("csrrw", rs1=9 + i, csr=CSRS["satp"])
                use(b, fetch)

        return body

    def tables_behind_pmp(fetch: bool):
        """An entry that is not locked refuses one table after the other. It does not restrict M-mode. Then an entry allows
        the upper half of the page-table entry that the walk needs, so that no single entry decides about all its bytes."""

        def body(b: Builder) -> None:
            tables(b)
            b.csrw("pmpaddr1", ALLOW_ALL[1])
            b.csrw("pmpcfg0", ALLOW_ALL[0] << 8 | NAPOT)
            b.li(8, mode << 11 | (0 if fetch else MPRV))
            b.li(20, S_CODE)
            for i, table in enumerate((L0, L1, L2)):
                b.li(10 + i, napot(table, 0x1000))
                b.li(13 + i, table + 8 * (S_CODE >> 12 + 9 * i & 0x1FF) + 4 >> 2)
            b.li(16, ALLOW_ALL[0] << 8 | NA4 | 7)
            for i in range(6):
                if i == 3:
                    b.i("csrrw", rs1=16, csr=CSRS["pmpcfg0"])
                b.i("csrrw", rs1=10 + i, csr=CSRS["pmpaddr0"])
                use(b, fetch)

        return body

    programs = []
    for fetch, name in ((False, "accesses"), (True, "fetches")):
        for i, level in enumerate(entries):
            programs.append(machine_program(f"{name}-in-mode-{mode}-with-every-entry-of-level-{2 - i}", every_entry(level, fetch)))
            programs[-1].steps = 600
        programs.append(machine_program(f"{name}-in-mode-{mode}-with-every-root-table", every_root(fetch)))
        programs.append(machine_program(f"{name}-in-mode-{mode}-with-tables-behind-pmp", tables_behind_pmp(fetch)))
    return programs


def every_csr_form(csr: int, source: int, immediate: int, rd: int = 6) -> list[tuple[str, dict[str, int]]]:
    """A read and the six CSR instructions, with the register `source` or the 5 bits `immediate`."""
    names = [*CSR_OPS["base"], *CSR_OPS["isa"]]
    return [("csrrs", {"rd": rd, "csr": csr}), *((name, {"rd": rd, "rs1": immediate if name.endswith("i") else source, "csr": csr}) for name in names)]


def csr_programs() -> list[Program]:
    """Every CSR instruction with every register that holds a value, and with some of those that are constant. For `merasure`
    and `mtoggle` only the SoC core and its Rust version are compared."""
    programs = []

    def forms(csr: int, sources: list[int], immediates: list[int], *others: int):
        """Every form of access with different operands. After each one the register and the `others` are read."""

        def body(b: Builder) -> None:
            for i, value in enumerate(sources):
                b.li(5 + i, value)
            for part in (slice(5), slice(5, 7)):  # the last two are illegal in the emulator
                for i, immediate in enumerate(immediates):
                    for name, operands in every_csr_form(csr, 5 + i % len(sources), immediate, rd=20)[part]:
                        if name == "csrrs" and operands.get("rs1"):  # another value than the one that `csrrw` has written
                            operands["rs1"] = 5 + (i + 1) % len(sources)
                        b.i(name, **operands)
                        for other in (csr, *others):
                            b.i("csrrs", rd=21, csr=other)

        return body

    wide = [MASK64, 0x5555555555555555, 0x123456789ABCDEF2, 0xFFF]
    names = ["mscratch", "menvcfg", "senvcfg", "mstatus", "sstatus", "mtvec", "stvec", "sscratch", "mepc", "sepc", "mtval", "stval", "misa"]
    for name in [*names, *(f"pmpaddr{i}" for i in range(8))]:
        programs.append(machine_program(f"every-access-to-{name}", forms(CSRS[name], wide, [31, 1, 21, 10])))
    # The registers hold the number of an exception after every one of these writes, because of DEV-ISA-025.
    for name in ("mcause", "scause"):
        programs.append(machine_program(f"every-access-to-{name}", forms(CSRS[name], [5, 8], [5, 2, 7])))
    # No entry is locked, and the mode of `satp` is one that exists.
    programs.append(machine_program("every-access-to-pmpcfg0", forms(CSRS["pmpcfg0"], [0x1F0F171B1D190F18, 0x7F01020304050607], [31, 1, 21, 10])))
    programs.append(machine_program("every-access-to-satp", forms(CSRS["satp"], [SATP, 8 << 60 | 0x5555555555555], [31, 1, 21, 10])))
    for name, other in (("mcycle", "minstret"), ("minstret", "mcycle")):
        programs.append(machine_program(f"every-access-to-{name}", forms(CSRS[name], [1000, MASK64, 0], [9, 31, 0], CSRS[other])))

    def writes_to_telemetry(b: Builder) -> None:
        """`merasure` and `mtoggle` go on counting, whatever is written."""
        b.li(5, MASK64)
        b.li(6, 0x123456789ABCDEF0)
        for csr in (CSRS["merasure"], CSRS["mtoggle"]):
            for name, operands in every_csr_form(csr, 6, 21, rd=7):
                b.i(name, **operands)
                b.i("csrrs", rd=8, csr=csr)

    programs.append(machine_program("every-access-to-merasure-and-mtoggle", writes_to_telemetry))

    def steps_that_trap(b: Builder) -> None:
        """They count in `mcycle` and not in `minstret`. The handler has no part in it."""
        b.at(HANDLER, lambda: [b.i("csrrw", rs1=RESUME, csr=CSRS["mepc"]), b.i("mret")])
        for name, operands in (("ecall", {}), ("ebreak", {}), ("csrrs", {"rs1": 5, "csr": CSRS["mhartid"]}), ("ld", {}), ("jal", {"imm": 6}), ("fence", {})):
            b.i("auipc", rd=RESUME)
            b.i("addi", rd=RESUME, rs1=RESUME, imm=12)
            b.i(name, **operands)
            for counter in ("mcycle", "minstret"):
                b.i("csrrs", rd=6, csr=CSRS[counter])

    programs.append(machine_program("counters-and-traps", steps_that_trap))

    # sie, sip, `mcountinhibit`, three event counters, three selectors of events, and registers of the PMP entries 8 to 63 that
    # do not exist here. They have no name in rv64.py.
    constant = [CSRS[name] for name in ("mie", "mip", "medeleg", "mideleg", "mcounteren", "scounteren")]
    constant += [0x104, 0x144, 0x320, 0xB03, 0xB04, 0xB1F, 0x323, 0x330, 0x33F, 0x3A2, 0x3B8, 0x3BF]

    def writes_to_constants(b: Builder) -> None:
        for name in ("mscratch", "mcause", "mtval"):  # so that reading one of them instead of a constant shows
            b.csrw(name, 7)
        b.li(5, MASK64)
        for part in (slice(5), slice(5, 7)):
            for csr in constant:
                for name, operands in every_csr_form(csr, 5, 31)[part]:
                    b.i(name, **operands)
                b.i("csrrs", rd=7, csr=csr)

    programs.append(machine_program("writes-to-registers-that-stay-0", writes_to_constants))

    def writes_to_read_only(b: Builder) -> None:
        """`mvendorid` to `mconfigptr`. A write traps, and `csrrs` or `csrrc` with x0 is only a read."""
        short_handler(b)
        b.li(7, MASK64)
        for part in (slice(5), slice(5, 7)):
            for csr in range(0xF11, 0xF16):
                for name, operands in every_csr_form(csr, 7, 31)[part] + every_csr_form(csr, 0, 0)[part]:
                    b.i(name, **operands)

    programs.append(machine_program("writes-to-read-only-registers", writes_to_read_only))
    return programs


def privilege_programs() -> list[Program]:
    """What each mode may do with CSRs, and the fields of `mstatus` that a trap, `mret` and `sret` move or keep."""
    programs = []
    # Every CSR, and the addresses next to one. The last ones are those that end the comparison with one machine or another.
    known = {csr for first, last in CSR_RANGES for csr in range(first - 1, last + 2)}
    ends = {csr: 1 + (csr != CSRS["misa"]) + (csr >= CSRS["merasure"]) for csr in (CSRS["misa"], *range(0x100, 0x200), CSRS["merasure"], CSRS["mtoggle"])}
    csrs = sorted({*CSRS.values(), *known, 0x001, 0xC01, 0xC02} - {CSRS["satp"]}, key=lambda csr: (ends.get(csr, 0), csr))

    def in_mode(name: str, mode: int, *instructions: tuple[str, dict[str, int]], before=lambda b: None, status: int = 0) -> None:
        """The instructions with a handler that goes on after each trap, and then a loop."""
        code = U_CODE if mode == PRIV_U else S_CODE

        def body(b: Builder) -> None:
            short_handler(b)
            allow_everything(b)
            before(b)
            b.enter(mode, code, status)
            b.at(code, lambda: [*(b.i(insn, **operands) for insn, operands in instructions), b.i("jal")])

        program = machine_program(name, body)
        program.steps = 5 * len(instructions) + 60
        programs.append(program)

    for mode in (PRIV_U, PRIV_S):
        forms = [(name, {"rd": 6, "rs1": 2 * (name == "csrrwi"), "csr": csr}) for csr in csrs for name in ("csrrs", "csrrwi")]
        in_mode(f"csrs-from-mode-{mode}", mode, *forms)
    in_mode(f"csrs-from-mode-{PRIV_M}", PRIV_M, *(("csrrs", {"rd": 6, "csr": csr}) for csr in csrs))

    # x7 is 3, so that `scause` holds the number of an exception after each write.
    supervisor = [CSRS[name] for name in ("sstatus", "stvec", "sscratch", "sepc", "scause", "stval", "scounteren", "senvcfg")] + [0x104, 0x144]
    forms = [form for csr in supervisor for used in every_csr_form(csr, 7, 2) for form in (used, ("csrrs", {"rd": 21, "csr": csr}))]
    in_mode("csrs-of-supervisor-mode", PRIV_S, *forms, before=lambda b: b.li(7, 3))

    def satp_values(b: Builder) -> None:
        map_pages(b)
        b.i("csrrw", csr=CSRS["satp"])
        b.li(7, SATP ^ 0xFFFF << 44)

    forms = [("csrrw", {"rd": 6, "rs1": reg, "csr": CSRS["satp"]}) for reg in (7, 0, 7)] + [("csrrci", {"rd": 6, "rs1": 1, "csr": CSRS["satp"]})]
    in_mode("satp-from-supervisor-mode", PRIV_S, *forms, before=satp_values)

    def stacks(b: Builder) -> None:
        """`mret` from M-mode to M-mode with each value of MIE and MPIE, and `sret` from S-mode to S-mode with each value of SIE
        and SPIE. `mret` sees SPP, SPIE and SIE set if MPIE is 0. `sret` sees SUM and MXR set if SPIE is 0, and MIE and MPIE
        are 1 each time."""

        def returns(name: str, status: str, ie: int, pie: int, others: int, fixed: int) -> None:
            for bits in (0, ie, pie, ie | pie):
                b.i("auipc", rd=SCRATCH)
                b.i("addi", rd=SCRATCH, rs1=SCRATCH, imm=24)
                b.i("csrrw", rs1=SCRATCH, csr=CSRS[name[0] + "epc"])
                b.csrw(status, fixed | bits | (others if not bits & pie else 0))
                b.i(name)
                b.i("csrrs", rd=6, csr=CSRS["mstatus"])

        allow_everything(b)
        returns("mret", "mstatus", 0x08, 0x80, SPP | 0x22, 0xA00000000 | 0x1800)
        b.enter(PRIV_S, S_CODE)
        b.at(S_CODE, lambda: [returns("sret", "sstatus", 0x02, 0x20, SUM | MXR, SPP), b.i("ecall")])

    programs.append(machine_program("mret-and-sret-with-every-stack", stacks))

    def other_handler(vectored: int):
        def before(b: Builder) -> None:
            """The registers for traps to S-mode hold values that no trap may use or change, and `medeleg` stays 0."""
            for csr, value in (("stvec", S_CODE + 0x800), ("sepc", S_CODE + 0x40), ("scause", 13), ("stval", 0x77), ("medeleg", MASK64), ("mideleg", MASK64)):
                b.csrw(csr, value)
            b.i("csrrsi", rs1=vectored, csr=CSRS["mtvec"])
            b.li(20, DRAM + DRAM_SIZE)

        return before

    traps = [("ecall", {}), ("ebreak", {}), ("mret", {}), ("ld", {"rs1": 20}), ("sd", {"rs1": 20}), ("jal", {"imm": 6}), ("csrrs", {"rd": 6, "csr": CSRS["mstatus"]})]
    for mode in (PRIV_U, PRIV_S):
        for vectored, name in ((0, "direct"), (1, "vectored")):
            for status in (SPP | 0x22, 0x20 | SUM | MXR | TVM | TW | TSR):
                in_mode(f"traps-from-mode-{mode}-{name}-{status:x}", mode, *traps, before=other_handler(vectored), status=status)

    return programs


def pmp_programs() -> list[Program]:
    """Every kind of PMP entry, locked or not, for each kind of access in each mode, and at each of the eight places."""
    page, kinds = DATA_PAGES[0], {"tor": TOR, "na4": NA4, "napot": NAPOT}
    programs = []

    def load_store_and_fetch(mode: int, lock: int):
        """Two regions of each kind: one for loads and stores and one for fetches. The word in each region returns to x1. The
        first entry is the lower bound of the second one, and the last one allows everything that is not in a region. A trap
        goes on at x30 in the same mode."""
        regions = [kind | rights for kind in kinds.values() for rights in (PMP_R | PMP_W, 4)]
        ends = [page, page + 16, page + 32, *(page + 16 * i for i in (2, 3)), *(napot(page + 16 * i, 16) << 2 for i in (4, 5))]

        def body(b: Builder) -> None:
            b.at(HANDLER, lambda: [b.i("csrrw", rs1=RESUME, csr=CSRS["mepc"]), b.i("mret")])
            for i, end in enumerate(ends):
                b.csrw(f"pmpaddr{i}", end >> 2)
            b.csrw("pmpaddr7", ALLOW_ALL[1])
            b.csrw("pmpcfg0", sum((lock | cfg) << 8 * (i + 1) for i, cfg in enumerate(regions)) | ALLOW_ALL[0] << 56)
            for i in range(len(regions)):
                b.at(page + 16 * i, lambda: b.i("jalr", rs1=1))
            b.li(5, encode("jalr", rs1=1))
            b.li(20, page)

            def use() -> None:
                for i in range(len(regions)):
                    for name, operands in (access("lw", 20, 16 * i), access("sw", 20, 16 * i), ("jalr", {"rd": 1, "rs1": 20, "imm": 16 * i})):
                        b.i("auipc", rd=RESUME)
                        b.i("addi", rd=RESUME, rs1=RESUME, imm=12)
                        b.i(name, **operands)
                b.i("jal")

            if mode == PRIV_M:
                return use()
            b.enter(mode, U_CODE)
            b.at(U_CODE, use)

        return body

    for mode in (PRIV_U, PRIV_S, PRIV_M):
        for lock, name in ((0, "open"), (LOCK, "locked")):
            programs.append(machine_program(f"{name}-pmp-entries-in-mode-{mode}", load_store_and_fetch(mode, lock)))
            programs[-1].steps = 150

    def address(kind: int, i: int) -> int:
        """The entry with the number `i` begins at offset 16 * i of the page if a TOR entry has the one before as its bound."""
        return {OFF: page + 16 * (i + 1) >> 2, TOR: page + 16 * i + 4 >> 2, NA4: page + 16 * i >> 2, NAPOT: napot(page + 16 * i, 8)}[kind]

    def with_every_entry(kind: int):
        """The rights of the mode in MPP. No entry allows anything else."""

        def body(b: Builder) -> None:
            for i in range(8):
                b.csrw(f"pmpaddr{i}", address(OFF if kind == TOR else kind, i))
            b.li(7, 0x1800)
            b.li(8, MPRV)
            b.li(9, MPRV | PRIV_S << 11)
            b.li(20, page)
            for reg, rights in ((10, PMP_R | PMP_W), (11, 4)):
                b.li(reg, sum((kind | rights) << 8 * i for i in range(8)))
            for reg in (10, 11):
                b.i("csrrw", rs1=reg, csr=CSRS["pmpcfg0"])
                for i in range(16):
                    set_mstatus(b, 7, 8 + i % 2)
                    b.i("lw", rd=6, rs1=20, imm=16 * (i // 2))

        return body

    def with_locks(kind: int, place: int):
        """Every second entry is locked and refuses stores. Nothing can change such an entry, and a locked TOR entry also keeps
        the address of the entry before it. An aligned doubleword of which an entry decides about one half is refused."""

        def body(b: Builder) -> None:
            for i in range(8):
                b.csrw(f"pmpaddr{i}", address(kind if i % 2 == place else OFF, i))
            b.csrw("pmpcfg0", sum((LOCK | kind | PMP_R | 4) << 8 * i for i in range(place, 8, 2)))
            b.li(20, page)
            b.li(21, DRAM + (1 << 28) >> 2)  # no RAM is there
            for i in range(8):
                b.i("csrrw", rd=5, rs1=21, csr=CSRS[f"pmpaddr{i}"])
                b.i("csrrs", rd=5, csr=CSRS[f"pmpaddr{i}"])
            for value in (0x0F0F0F0F0F0F0F0F, 0):
                b.csrw("pmpcfg0", value)
                b.i("csrrs", rd=5, csr=CSRS["pmpcfg0"])
            for i in range(8):
                for name in ("ld", "sw"):
                    b.i(name, **access(name, 20, 16 * i)[1])

        return body

    for name, kind in kinds.items():
        programs.append(fill_data(machine_program(f"eight-pmp-entries-of-kind-{name}", with_every_entry(kind))))
    for name, kind in {"off": OFF, **kinds}.items():
        programs += [fill_data(machine_program(f"locked-pmp-entries-of-kind-{name}-from-{place}", with_locks(kind, place))) for place in (0, 1)]
    return programs


def address_programs() -> list[Program]:
    """Fetches from places without RAM and from the vault, every register of the UART, and accesses across a page."""
    programs = []
    last = DRAM + DRAM_SIZE - 4

    def fetches(mode: int, mapped: bool):
        places = [UART, MMIO, VAULT, last, 1 << 39 | S_CODE, MASK64 ^ 0xFFF, 0x1000, 0x100]
        if mapped:
            places = [1 << 39 | S_CODE, 1 << 38 | S_CODE, 1 << 63 | S_CODE, 0x80009000, 0x8000A000, 0x8000B000]

        def body(b: Builder) -> None:
            allow_everything(b)
            if mapped:
                map_pages(b)
                for page, address in ((9, MMIO), (10, UART), (11, VAULT)):
                    b.dword(L0 + 8 * page, address >> 2 | V | X | A | (U if mode == PRIV_U else 0))
            b.at(VAULT, lambda: [b.i("addi", rd=6, rs1=6, imm=1), b.i("ecall")])
            b.at(last, lambda: b.i("addi", rd=6, rs1=6, imm=2))
            for place in places:
                b.enter(mode, place)

        return body

    for mode in (PRIV_U, PRIV_S):
        for mapped, name in ((False, "bare"), (True, "sv39")):
            programs.append(machine_program(f"fetches-from-everywhere-in-mode-{mode}-{name}", fetches(mode, mapped)))

    def uart(b: Builder) -> None:
        """Every register in every mode, but no load after a store."""
        b.li(20, UART)
        b.li(5, 0x5A)
        for name in ("lb", "lbu", "sb"):
            for offset in range(8):
                b.i("addi", rd=5, rs1=5, imm=1)
                b.i(name, **access(name, 20, offset)[1])
        b.i("ecall")

    def uart_in_mode(mode: int):
        def body(b: Builder) -> None:
            allow_everything(b)
            if mode == PRIV_M:
                return uart(b)
            b.enter(mode, S_CODE)
            b.at(S_CODE, lambda: uart(b))

        return body

    programs += [machine_program(f"uart-registers-in-mode-{mode}", uart_in_mode(mode)) for mode in (PRIV_U, PRIV_S, PRIV_M)]

    accesses = [access(name, 20, -1) for name in ("lh", "ld", "sw", "sd")]

    def across_pages(b: Builder, mprv: bool) -> None:
        """The first page is not mapped, is outside RAM, is refused by PMP, or is read-only for PMP. The accesses are in S-mode
        or in M-mode with MPRV."""
        b.csrw("pmpaddr0", napot(DATA_PAGES[2], 0x1000))
        b.csrw("pmpaddr1", napot(DATA_PAGES[3], 0x1000))
        b.csrw("pmpaddr2", ALLOW_ALL[1])
        b.csrw("pmpcfg0", NAPOT | (NAPOT | PMP_R) << 8 | ALLOW_ALL[0] << 16)
        map_pages(b)
        rights = V | R | W | A | D
        for page, address in ((13, DRAM + (1 << 28)), (14, DATA_PAGES[2]), (15, DATA_PAGES[3]), (16, DATA_PAGES[0])):
            b.dword(L0 + 8 * page, address >> 2 | rights)
        b.li(20, 0x8000D000)
        b.li(21, 0x1000)
        b.li(7, 0x1800)
        b.li(8, MPRV | PRIV_S << 11)

        def body() -> None:
            for _ in range(5):
                for name, operands in accesses:
                    if mprv:
                        set_mstatus(b, 7, 8)
                    b.i(name, **operands)
                b.i("add", rd=20, rs1=20, rs2=21)
            b.i("ecall")

        if mprv:
            return body()
        b.enter(PRIV_S, S_CODE)
        b.at(S_CODE, body)

    for mprv, name in ((False, ""), (True, "-with-mprv")):
        programs.append(machine_program(f"accesses-across-pages{name}", lambda b: across_pages(b, mprv)))
    return programs


def reserved_word_programs() -> list[Program]:
    """Words that are no instruction. Most of them differ from one in a single bit."""
    fields = 6 << 7 | 7 << 15 | 9 << 20  # rd, rs1 and rs2
    known = [*WORDS.values(), encode("sfence.vma"), *(op | f3 << 12 | f7 << 25 | fields for _, op, f3, f7 in TABLE.values())]
    words = {word ^ 1 << bit for word in known for bit in (*range(2, 7), 12, 13, 14, *range(20, 32))}
    words |= {op << 2 | 3 | f3 << 12 | fields for op in range(32) for f3 in range(8)}
    words |= {word << 20 | 0x73 for word in (0x002, 0x00D, 0x01D, 0x7B2, 0x702, 0x180, 0x181)}  # `uret`, `wrs.nto`, `wrs.sto`, `dret` and others
    invalid = sorted(word for word in words if decode(word) is None)
    start, size = DRAM + 0xC000, 200
    programs = []

    def part(chosen: list[int]):
        return lambda b: [short_handler(b), b.i("jal", imm=start - b.pc), b.at(start, lambda: [*(b.word(word) for word in chosen), b.i("wfi")])]

    for first in range(0, len(invalid), size):
        program = machine_program(f"words-that-are-no-instruction-{first // size}", part(invalid[first : first + size]))
        program.steps = 5 * size + 20
        programs.append(program)
    return programs


def multiplication_programs() -> list[Program]:
    """All pairs of special values for the 13 instructions of the M extension."""
    values = [
        0, 1, 2, 3, 7, MASK64, MASK64 - 1, MASK64 - 6, 1 << 63, (1 << 63) - 1, 0x80000000, 0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF80000000,
        0x1234567880000000, 0xDEADBEEFFFFFFFFF, 1 << 32, 0x5555555555555555,
    ]  # fmt: skip
    registers = range(5, 5 + len(values))
    start = DRAM + 0xC000  # there is more room than below the handler
    programs = []

    def all_pairs(name: str):
        def body(b: Builder) -> None:
            for register, value in zip(registers, values):
                b.li(register, value)
            b.i("jal", imm=start - b.pc)
            pairs = [(name, {"rd": SCRATCH, "rs1": rs1, "rs2": rs2}) for rs1 in registers for rs2 in registers]
            same = [(name, {"rd": register, "rs1": register, "rs2": register}) for register in (0, 8)]
            b.at(start, lambda: [*(b.i(insn, **operands) for insn, operands in (*pairs, *same)), b.i("wfi")])

        return body

    for name in MULTIPLICATIONS:
        programs.append(machine_program(f"all-pairs-{name}", all_pairs(name)))
    return programs
