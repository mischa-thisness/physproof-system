"""Encoder, decoder and disassembler for the instructions that the lockstep test uses.

One table describes every instruction, so the generator, the comparer and the listings cannot
disagree. `decode` returns None for a word that no model has to execute.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

MASK64 = (1 << 64) - 1

CSRS = {
    "sstatus": 0x100, "stvec": 0x105, "sscratch": 0x140, "sepc": 0x141, "scause": 0x142, "stval": 0x143,
    "scounteren": 0x106, "senvcfg": 0x10A, "medeleg": 0x302, "mideleg": 0x303, "mcounteren": 0x306, "menvcfg": 0x30A,
    "satp": 0x180, "mstatus": 0x300, "misa": 0x301, "mie": 0x304, "mtvec": 0x305, "mscratch": 0x340,
    "mepc": 0x341, "mcause": 0x342, "mtval": 0x343, "mip": 0x344, "pmpcfg0": 0x3A0,
    **{f"pmpaddr{i}": 0x3B0 + i for i in range(8)},
    "mcycle": 0xB00, "minstret": 0xB02, "merasure": 0xBC0, "mtoggle": 0xBC1,
    "cycle": 0xC00, "mhartid": 0xF14,
}  # fmt: skip
CSR_NAMES = {number: name for name, number in CSRS.items()}
# The CSRs of `Stage3Isa`: first and last address of each range. The SoC core has `merasure` and `mtoggle` as well.
CSR_RANGES = [
    (0x100, 0x100), (0x104, 0x106), (0x10A, 0x10A), (0x140, 0x144), (0x180, 0x180), (0x300, 0x306), (0x30A, 0x30A), (0x320, 0x320),
    (0x323, 0x344), (0x3A0, 0x3A0), (0x3A2, 0x3A2), (0x3B0, 0x3BF), (0xB00, 0xB00), (0xB02, 0xB1F), (0xF11, 0xF15),
]  # fmt: skip

# name: (format, opcode, funct3, funct7 or None)
TABLE: dict[str, tuple[str, int, int, int]] = {
    "lui": ("U", 0x37, 0, 0), "auipc": ("U", 0x17, 0, 0), "jal": ("J", 0x6F, 0, 0), "jalr": ("I", 0x67, 0, 0),
    **{n: ("B", 0x63, f3, 0) for n, f3 in {"beq": 0, "bne": 1, "blt": 4, "bge": 5, "bltu": 6, "bgeu": 7}.items()},
    **{n: ("I", 0x03, f3, 0) for n, f3 in {"lb": 0, "lh": 1, "lw": 2, "ld": 3, "lbu": 4, "lhu": 5, "lwu": 6}.items()},
    **{n: ("S", 0x23, f3, 0) for n, f3 in {"sb": 0, "sh": 1, "sw": 2, "sd": 3}.items()},
    **{n: ("I", 0x13, f3, 0) for n, f3 in {"addi": 0, "slti": 2, "sltiu": 3, "xori": 4, "ori": 6, "andi": 7}.items()},
    "slli": ("SH6", 0x13, 1, 0x00), "srli": ("SH6", 0x13, 5, 0x00), "srai": ("SH6", 0x13, 5, 0x20),
    "add": ("R", 0x33, 0, 0x00), "sub": ("R", 0x33, 0, 0x20), "sll": ("R", 0x33, 1, 0x00), "slt": ("R", 0x33, 2, 0x00),
    "sltu": ("R", 0x33, 3, 0x00), "xor": ("R", 0x33, 4, 0x00), "srl": ("R", 0x33, 5, 0x00), "sra": ("R", 0x33, 5, 0x20),
    "or": ("R", 0x33, 6, 0x00), "and": ("R", 0x33, 7, 0x00),
    **{n: ("R", 0x33, f3, 1) for f3, n in enumerate(("mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu"))},
    "addiw": ("I", 0x1B, 0, 0), "slliw": ("SH5", 0x1B, 1, 0x00), "srliw": ("SH5", 0x1B, 5, 0x00), "sraiw": ("SH5", 0x1B, 5, 0x20),
    "addw": ("R", 0x3B, 0, 0x00), "subw": ("R", 0x3B, 0, 0x20), "sllw": ("R", 0x3B, 1, 0x00), "srlw": ("R", 0x3B, 5, 0x00),
    "sraw": ("R", 0x3B, 5, 0x20),
    "mulw": ("R", 0x3B, 0, 1), "divw": ("R", 0x3B, 4, 1), "divuw": ("R", 0x3B, 5, 1), "remw": ("R", 0x3B, 6, 1),
    "remuw": ("R", 0x3B, 7, 1),
    **{n: ("CSR", 0x73, f3, 0) for n, f3 in {"csrrw": 1, "csrrs": 2, "csrrc": 3, "csrrwi": 5, "csrrsi": 6, "csrrci": 7}.items()},
    "pp.mac61": ("R4", 0x0B, 0, 0), "pp.zeroize": ("R", 0x0B, 1, 0),
}  # fmt: skip
WORDS = {"ecall": 0x00000073, "ebreak": 0x00100073, "sret": 0x10200073, "wfi": 0x10500073, "mret": 0x30200073}

LOADS = {"lb": 1, "lh": 2, "lw": 4, "ld": 8, "lbu": 1, "lhu": 2, "lwu": 4}
STORES = {"sb": 1, "sh": 2, "sw": 4, "sd": 8}
BRANCHES = {"beq", "bne", "blt", "bge", "bltu", "bgeu"}


@dataclass(frozen=True)
class Insn:
    name: str
    rd: int = 0
    rs1: int = 0
    rs2: int = 0
    rs3: int = 0
    imm: int = 0  # sign-extended; the zimm of csrr*i is in rs1
    csr: int = 0


def encode(name: str, rd: int = 0, rs1: int = 0, rs2: int = 0, imm: int = 0, csr: int = 0, rs3: int = 0) -> int:
    if name in WORDS:
        return WORDS[name]
    if name in ("fence", "fence.i"):
        return (imm & 0xFFF) << 20 | (name == "fence.i") << 12 | 0x0F
    if name == "sfence.vma":
        return 0x09 << 25 | rs2 << 20 | rs1 << 15 | 0x73
    fmt, op, f3, f7 = TABLE[name]
    low = f3 << 12 | op
    if fmt == "U":
        assert imm % (1 << 12) == 0 and -(1 << 31) <= imm < 1 << 31, (name, imm)
        return imm & 0xFFFFF000 | rd << 7 | op
    if fmt == "J":
        assert imm % 2 == 0 and -(1 << 20) <= imm < 1 << 20, (name, imm)
        return (imm >> 20 & 1) << 31 | (imm >> 1 & 0x3FF) << 21 | (imm >> 11 & 1) << 20 | (imm >> 12 & 0xFF) << 12 | rd << 7 | op
    if fmt == "B":
        assert imm % 2 == 0 and -(1 << 12) <= imm < 1 << 12, (name, imm)
        return (imm >> 12 & 1) << 31 | (imm >> 5 & 0x3F) << 25 | rs2 << 20 | rs1 << 15 | (imm >> 1 & 0xF) << 8 | (imm >> 11 & 1) << 7 | low
    if fmt == "CSR":
        return csr << 20 | rs1 << 15 | rd << 7 | low
    if fmt == "R4":
        return rs3 << 27 | rs2 << 20 | rs1 << 15 | rd << 7 | low
    if fmt == "R":
        return f7 << 25 | rs2 << 20 | rs1 << 15 | rd << 7 | low
    if fmt in ("SH5", "SH6"):
        assert 0 <= imm < (32 if fmt == "SH5" else 64), (name, imm)
        return f7 << 25 | imm << 20 | rs1 << 15 | rd << 7 | low
    assert -2048 <= imm < 2048, (name, imm)
    if fmt == "S":
        return (imm >> 5 & 0x7F) << 25 | rs2 << 20 | rs1 << 15 | (imm & 0x1F) << 7 | low
    return (imm & 0xFFF) << 20 | rs1 << 15 | rd << 7 | low


def csr_exists(number: int) -> bool:
    return any(first <= number <= last for first, last in CSR_RANGES)


_BY_OPCODE: dict[tuple[int, int, int], str] = {}
for _name, (_fmt, _op, _f3, _f7) in TABLE.items():
    for _f in (_f7, _f7 | 1) if _fmt == "SH6" else (_f7,) if _fmt in ("R", "SH5") else range(128):
        if _fmt == "R4" and _f & 3:
            continue
        for _g in range(8) if _fmt in ("U", "J") else (_f3,):
            assert (_op, _g, _f) not in _BY_OPCODE, _name
            _BY_OPCODE[_op, _g, _f] = _name
_WORD_NAMES = {word: name for name, word in WORDS.items()}


def sext(value: int, bits: int) -> int:
    return (value & (1 << bits) - 1 ^ 1 << bits - 1) - (1 << bits - 1)


@lru_cache(maxsize=None)
def decode(w: int) -> Insn | None:
    if w in _WORD_NAMES:
        return Insn(_WORD_NAMES[w])
    op, rd, f3, rs1, rs2, f7 = w & 0x7F, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
    if op == 0x0F:
        return Insn({0: "fence", 1: "fence.i"}.get(f3, "misc-mem"))
    if op == 0x73 and f3 == 0 and f7 == 0x09 and rd == 0:
        return Insn("sfence.vma", rs1=rs1, rs2=rs2)
    name = _BY_OPCODE.get((op, f3, f7))
    if name is None or name == "pp.zeroize" and rs2:
        return None
    fmt = TABLE[name][0]
    if fmt == "U":
        return Insn(name, rd=rd, imm=sext(w & 0xFFFFF000, 32))
    if fmt == "J":
        return Insn(name, rd=rd, imm=sext((w >> 31) << 20 | (w >> 12 & 0xFF) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 0x3FF) << 1, 21))
    if fmt == "B":
        return Insn(name, rs1=rs1, rs2=rs2, imm=sext((w >> 31) << 12 | (w >> 7 & 1) << 11 | (f7 & 0x3F) << 5 | (w >> 8 & 0xF) << 1, 13))
    if fmt == "S":
        return Insn(name, rs1=rs1, rs2=rs2, imm=sext(f7 << 5 | rd, 12))
    if fmt == "CSR":
        return Insn(name, rd=rd, rs1=rs1, csr=w >> 20)
    if fmt == "R4":
        return Insn(name, rd=rd, rs1=rs1, rs2=rs2, rs3=w >> 27)
    if fmt == "R":
        return Insn(name, rd=rd, rs1=rs1, rs2=rs2)
    if fmt in ("SH5", "SH6"):
        return Insn(name, rd=rd, rs1=rs1, imm=w >> 20 & (31 if fmt == "SH5" else 63))
    return Insn(name, rd=rd, rs1=rs1, imm=sext(w >> 20, 12))


def disassemble(w: int, pc: int | None = None) -> str:
    i = decode(w)
    if i is None:
        return f".word 0x{w:08x}"
    if i.name in WORDS or i.name in ("fence", "fence.i", "misc-mem"):
        return i.name
    if i.name == "sfence.vma":
        return f"sfence.vma x{i.rs1}, x{i.rs2}"
    fmt = TABLE[i.name][0]
    target = f"{i.imm:+d}" if pc is None else f"0x{pc + i.imm & MASK64:x}"
    csr = CSR_NAMES.get(i.csr, f"0x{i.csr:03x}")
    if i.name in LOADS or i.name == "jalr":
        return f"{i.name} x{i.rd}, {i.imm}(x{i.rs1})"
    return {
        "U": f"{i.name} x{i.rd}, 0x{i.imm >> 12 & 0xFFFFF:x}",
        "J": f"{i.name} x{i.rd}, {target}",
        "B": f"{i.name} x{i.rs1}, x{i.rs2}, {target}",
        "S": f"{i.name} x{i.rs2}, {i.imm}(x{i.rs1})",
        "CSR": f"{i.name} x{i.rd}, {csr}, {'' if i.name.endswith('i') else 'x'}{i.rs1}",
        "R4": f"{i.name} x{i.rd}, x{i.rs1}, x{i.rs2}, x{i.rs3}",
        "R": f"{i.name} x{i.rd}, x{i.rs1}, x{i.rs2}",
    }.get(fmt, f"{i.name} x{i.rd}, x{i.rs1}, {i.imm}")
