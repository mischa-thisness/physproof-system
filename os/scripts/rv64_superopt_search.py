#!/usr/bin/env python3
"""Deterministic offline RV64IM superoptimizer & pure-Lean 4 kernel proof-certificate loop.

Tacit Research-inspired generate-and-verify architecture with ZERO LLM dependency and ZERO
untrusted solver in the Lean 4 kernel:

1. Parses live `rustc 1.100.0` machine-word definitions directly from
   `os/PhysProofOS/RustcValidation.lean`.
2. Sweeps the constants of a few hand-written program templates per kernel, in order of
   instruction count (`L < len(rustc)`), with concrete fingerprint pruning, `ConstTime` taint
   filtering, C-ABI callee-saved & memory-frame filtering, and exhaustive + seeded-PRNG
   differential verification against the live `rustc` binary oracle.
3. Emits a standalone pure-Lean 4 kernel certificate module (`os/PhysProofOS/SuperoptCerts.lean`)
   proving strengthened `LeafFuncAbiCtEquiv` (exact `a0` equality across all 2^64 / 2^72 inputs,
   `pc = RET_ADDR`, `trapped = false`, `halted = false`, callee-saved `ra/sp/s0..s11` invariance,
   exact memory invariance, static `checkBlockCtOk`, and dynamic `collectCtTrace` noninterference)
   plus kernel-verified negative-control rejected mutants (`0 sorryAx`, `0 ofReduceBool`,
   `0 bv_decide`).
4. Optionally compiles & axiom-checks the emitted module (`--verify-lean`) and emits a bare-metal
   RV64I QEMU `virt` regression ELF (`--emit-qemu-elf`) testing every synthesized binary side by
   side against the live `rustc` reference binary and asserting callee-saved sentinel preservation.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import os
import pathlib
import re
import struct
import subprocess
import sys
import time
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
OS_DIR = SCRIPT_DIR.parent
REPO_ROOT = OS_DIR.parent
RUSTC_VALIDATION_LEAN = OS_DIR / "PhysProofOS" / "RustcValidation.lean"
DEFAULT_LEAN_OUT = OS_DIR / "PhysProofOS" / "SuperoptCerts.lean"
DEFAULT_ELF_OUT = OS_DIR / "build" / "boot_superopt_certs.elf"

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
RET_ADDR = 0x80000F00
MROM_BASE = 0x80000000
UART0_BASE = 0x10000000
RET_WORD = 0x00008067

# RISC-V LP64 psABI preserved registers: ra, sp, gp, tp, s0..s11 (mirrors SuperoptEquiv.isCalleeSavedReg)
CALLEE_SAVED_REGS: Set[int] = {1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27}
REG_NAMES = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2",
    "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5",
    "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7",
    "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6",
]


def sanitized_subprocess_env() -> Dict[str, str]:
    """Strip host credentials before invoking Lake/Lean subprocesses."""
    drop = ("TOKEN", "SECRET", "KEY", "PASSWORD", "AUTH", "COOKIE")
    return {
        k: v
        for k, v in os.environ.items()
        if not any(tok in k.upper() for tok in drop)
    }


def sext(val: int, bits: int) -> int:
    sign = 1 << (bits - 1)
    val &= (1 << bits) - 1
    return (val - (1 << bits)) if (val & sign) else val


def u64(x: int) -> int:
    return x & MASK64


def s64(x: int) -> int:
    x &= MASK64
    return x - (1 << 64) if (x & (1 << 63)) else x


def u32(x: int) -> int:
    return x & MASK32


# ---------------------------------------------------------------------------
# RV64IM / RV64W Encoder
# ---------------------------------------------------------------------------

def enc_r(opcode: int, rd: int, funct3: int, rs1: int, rs2: int, funct7: int) -> int:
    return (
        ((funct7 & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_i(opcode: int, rd: int, funct3: int, rs1: int, imm12: int) -> int:
    return (
        ((imm12 & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_s(opcode: int, funct3: int, rs1: int, rs2: int, imm12: int) -> int:
    imm = imm12 & 0xFFF
    return (
        (((imm >> 5) & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((imm & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_b(funct3: int, rs1: int, rs2: int, off: int) -> int:
    assert off % 2 == 0 and -4096 <= off <= 4094, f"B-imm out of range: {off}"
    imm = off & 0x1FFF
    b12 = (imm >> 12) & 1
    b11 = (imm >> 11) & 1
    b10_5 = (imm >> 5) & 0x3F
    b4_1 = (imm >> 1) & 0xF
    return (
        (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
    )


def enc_u(opcode: int, rd: int, imm20: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def enc_j(rd: int, off: int) -> int:
    assert off % 2 == 0 and -(1 << 20) <= off <= (1 << 20) - 2, f"J-imm out of range: {off}"
    imm = off & 0x1FFFFF
    b20 = (imm >> 20) & 1
    b10_1 = (imm >> 1) & 0x3FF
    b11 = (imm >> 11) & 1
    b19_12 = (imm >> 12) & 0xFF
    return (
        (b20 << 31)
        | (b10_1 << 21)
        | (b11 << 20)
        | (b19_12 << 12)
        | ((rd & 0x1F) << 7)
        | 0x6F
    )


def enc_lui(rd: int, imm20: int) -> int:
    return enc_u(0x37, rd, imm20)


def enc_auipc(rd: int, imm20: int) -> int:
    return enc_u(0x17, rd, imm20)


def enc_addi(rd: int, rs1: int, imm12: int) -> int:
    return enc_i(0x13, rd, 0, rs1, imm12)


def enc_sltiu(rd: int, rs1: int, imm12: int) -> int:
    return enc_i(0x13, rd, 3, rs1, imm12)


def enc_xori(rd: int, rs1: int, imm12: int) -> int:
    return enc_i(0x13, rd, 4, rs1, imm12)


def enc_ori(rd: int, rs1: int, imm12: int) -> int:
    return enc_i(0x13, rd, 6, rs1, imm12)


def enc_andi(rd: int, rs1: int, imm12: int) -> int:
    return enc_i(0x13, rd, 7, rs1, imm12)


def enc_slli(rd: int, rs1: int, shamt: int) -> int:
    assert 0 <= shamt < 64
    return enc_i(0x13, rd, 1, rs1, shamt)


def enc_srli(rd: int, rs1: int, shamt: int) -> int:
    assert 0 <= shamt < 64
    return enc_i(0x13, rd, 5, rs1, shamt)


def enc_add(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 0, rs1, rs2, 0x00)


def enc_sub(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 0, rs1, rs2, 0x20)


def enc_sll(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 1, rs1, rs2, 0x00)


def enc_sltu(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 3, rs1, rs2, 0x00)


def enc_xor(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 4, rs1, rs2, 0x00)


def enc_srl(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 5, rs1, rs2, 0x00)


def enc_or(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 6, rs1, rs2, 0x00)


def enc_and(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 7, rs1, rs2, 0x00)


def enc_sb(rs1: int, rs2: int, imm12: int) -> int:
    return enc_s(0x23, 0, rs1, rs2, imm12)


def enc_beq(rs1: int, rs2: int, off: int) -> int:
    return enc_b(0, rs1, rs2, off)


def enc_bne(rs1: int, rs2: int, off: int) -> int:
    return enc_b(1, rs1, rs2, off)


def enc_jal(rd: int, off: int) -> int:
    return enc_j(rd, off)


def enc_jalr(rd: int, rs1: int, imm12: int = 0) -> int:
    return enc_i(0x67, rd, 0, rs1, imm12)


WFI_WORD = 0x10500073


# ---------------------------------------------------------------------------
# RV64IM / RV64W Decoder & Disassembler
# ---------------------------------------------------------------------------

def decode_rv64(w: int) -> Tuple:
    """Decode a 32-bit RV64IM/W word into a canonical tuple matching Stage3Isa.decodeStage3."""
    op = w & 0x7F
    rd = (w >> 7) & 0x1F
    f3 = (w >> 12) & 0x7
    rs1 = (w >> 15) & 0x1F
    rs2 = (w >> 20) & 0x1F
    f7 = (w >> 25) & 0x7F
    imm_i = sext(w >> 20, 12)
    imm_u = (w >> 12) & 0xFFFFF

    if w == WFI_WORD:
        return ("wfi",)
    if op == 0x37:
        return ("lui", rd, imm_u)
    if op == 0x17:
        return ("auipc", rd, imm_u)
    if op == 0x6F:
        b20 = (w >> 31) & 1
        b10_1 = (w >> 21) & 0x3FF
        b11 = (w >> 20) & 1
        b19_12 = (w >> 12) & 0xFF
        off = sext((b20 << 20) | (b19_12 << 12) | (b11 << 11) | (b10_1 << 1), 21)
        return ("jal", rd, off)
    if op == 0x67 and f3 == 0:
        return ("jalr", rd, rs1, imm_i)
    if op == 0x63:
        b12 = (w >> 31) & 1
        b10_5 = (w >> 25) & 0x3F
        b4_1 = (w >> 8) & 0xF
        b11 = (w >> 7) & 1
        off = sext((b12 << 12) | (b11 << 11) | (b10_5 << 5) | (b4_1 << 1), 13)
        bmap = {0: "beq", 1: "bne", 4: "blt", 5: "bge", 6: "bltu", 7: "bgeu"}
        if f3 in bmap:
            return (bmap[f3], rs1, rs2, off)
    if op == 0x23 and f3 == 0:
        imm_s = sext(((w >> 25) << 5) | ((w >> 7) & 0x1F), 12)
        return ("sb", rs1, rs2, imm_s)
    if op == 0x13:
        sh6 = (w >> 20) & 0x3F
        top6 = (w >> 26) & 0x3F
        if f3 == 0:
            return ("addi", rd, rs1, imm_i)
        if f3 == 2:
            return ("slti", rd, rs1, imm_i)
        if f3 == 3:
            return ("sltiu", rd, rs1, imm_i)
        if f3 == 4:
            return ("xori", rd, rs1, imm_i)
        if f3 == 6:
            return ("ori", rd, rs1, imm_i)
        if f3 == 7:
            return ("andi", rd, rs1, imm_i)
        if f3 == 1 and top6 == 0:
            return ("slli", rd, rs1, sh6)
        if f3 == 5 and top6 == 0:
            return ("srli", rd, rs1, sh6)
        if f3 == 5 and top6 == 0x10:
            return ("srai", rd, rs1, sh6)
    if op == 0x33:
        if f7 == 0x01:
            mmap = {0: "mul", 3: "mulhu", 5: "divu", 7: "remu"}
            if f3 in mmap:
                return (mmap[f3], rd, rs1, rs2)
        if f7 == 0x00:
            rmap = {0: "add", 1: "sll", 2: "slt", 3: "sltu", 4: "xor", 5: "srl", 6: "or", 7: "and"}
            if f3 in rmap:
                return (rmap[f3], rd, rs1, rs2)
        if f7 == 0x20:
            if f3 == 0:
                return ("sub", rd, rs1, rs2)
            if f3 == 5:
                return ("sra", rd, rs1, rs2)
    if op == 0x3B and f7 == 0x00 and f3 == 5:
        return ("srlw", rd, rs1, rs2)
    if op == 0x1B and f3 == 0:
        return ("addiw", rd, rs1, imm_i)
    return ("illegal", w)


def disasm_rv64(w: int) -> str:
    if w == RET_WORD:
        return "ret"
    d = decode_rv64(w)
    op = d[0]
    if op in ("lui", "auipc"):
        return f"{op} {REG_NAMES[d[1]]}, 0x{d[2]:x}"
    if op in ("addi", "slti", "sltiu", "xori", "ori", "andi", "slli", "srli", "srai", "addiw"):
        return f"{op} {REG_NAMES[d[1]]}, {REG_NAMES[d[2]]}, {d[3]}"
    if op in ("add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "srlw", "mul", "mulhu"):
        return f"{op} {REG_NAMES[d[1]]}, {REG_NAMES[d[2]]}, {REG_NAMES[d[3]]}"
    if op in ("beq", "bne", "blt", "bge", "bltu", "bgeu"):
        return f"{op} {REG_NAMES[d[1]]}, {REG_NAMES[d[2]]}, {d[3]:+d}"
    if op == "jal":
        return f"jal {REG_NAMES[d[1]]}, {d[2]:+d}"
    if op == "jalr":
        return f"jalr {REG_NAMES[d[1]]}, {REG_NAMES[d[2]]}, {d[3]}"
    if op == "sb":
        return f"sb {REG_NAMES[d[2]]}, {d[3]}({REG_NAMES[d[1]]})"
    if op == "wfi":
        return "wfi"
    return f".word 0x{w:08x}"


# ---------------------------------------------------------------------------
# Bit-Exact RV64 Leaf Emulator + CT Checker + C-ABI Frame Checker
# ---------------------------------------------------------------------------

def emulate_leaf(
    words: Sequence[int],
    regs_in: Dict[int, int],
    max_steps: int = 64,
) -> Tuple[bool, List[int], int]:
    """Execute a bare-metal RV64 leaf function loaded at MROM_BASE until pc == RET_ADDR."""
    regs = [0] * 32
    for r, v in regs_in.items():
        if r != 0:
            regs[r] = u64(v)
    regs[1] = RET_ADDR
    pc = MROM_BASE
    n = len(words)
    steps = 0
    while steps < max_steps and pc != RET_ADDR:
        if pc < MROM_BASE or (pc - MROM_BASE) % 4 != 0:
            return False, regs, steps
        idx = (pc - MROM_BASE) // 4
        if idx >= n:
            return False, regs, steps
        d = decode_rv64(words[idx])
        op = d[0]
        next_pc = u64(pc + 4)

        def wreg(rd: int, val: int) -> None:
            if rd != 0:
                regs[rd] = u64(val)

        if op == "lui":
            wreg(d[1], sext(d[2] << 12, 32))
        elif op == "auipc":
            wreg(d[1], pc + sext(d[2] << 12, 32))
        elif op == "addi":
            wreg(d[1], regs[d[2]] + d[3])
        elif op == "slti":
            wreg(d[1], 1 if s64(regs[d[2]]) < d[3] else 0)
        elif op == "sltiu":
            wreg(d[1], 1 if regs[d[2]] < u64(d[3]) else 0)
        elif op == "xori":
            wreg(d[1], regs[d[2]] ^ u64(d[3]))
        elif op == "ori":
            wreg(d[1], regs[d[2]] | u64(d[3]))
        elif op == "andi":
            wreg(d[1], regs[d[2]] & u64(d[3]))
        elif op == "slli":
            wreg(d[1], regs[d[2]] << d[3])
        elif op == "srli":
            wreg(d[1], regs[d[2]] >> d[3])
        elif op == "srai":
            wreg(d[1], s64(regs[d[2]]) >> d[3])
        elif op == "add":
            wreg(d[1], regs[d[2]] + regs[d[3]])
        elif op == "sub":
            wreg(d[1], regs[d[2]] - regs[d[3]])
        elif op == "sll":
            wreg(d[1], regs[d[2]] << (regs[d[3]] & 63))
        elif op == "slt":
            wreg(d[1], 1 if s64(regs[d[2]]) < s64(regs[d[3]]) else 0)
        elif op == "sltu":
            wreg(d[1], 1 if regs[d[2]] < regs[d[3]] else 0)
        elif op == "xor":
            wreg(d[1], regs[d[2]] ^ regs[d[3]])
        elif op == "srl":
            wreg(d[1], regs[d[2]] >> (regs[d[3]] & 63))
        elif op == "sra":
            wreg(d[1], s64(regs[d[2]]) >> (regs[d[3]] & 63))
        elif op == "or":
            wreg(d[1], regs[d[2]] | regs[d[3]])
        elif op == "and":
            wreg(d[1], regs[d[2]] & regs[d[3]])
        elif op == "srlw":
            val32 = u32(regs[d[2]]) >> (regs[d[3]] & 31)
            wreg(d[1], sext(val32, 32))
        elif op == "mul":
            wreg(d[1], regs[d[2]] * regs[d[3]])
        elif op == "mulhu":
            wreg(d[1], (regs[d[2]] * regs[d[3]]) >> 64)
        elif op == "beq":
            if regs[d[1]] == regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "bne":
            if regs[d[1]] != regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "blt":
            if s64(regs[d[1]]) < s64(regs[d[2]]):
                next_pc = u64(pc + d[3])
        elif op == "bge":
            if s64(regs[d[1]]) >= s64(regs[d[2]]):
                next_pc = u64(pc + d[3])
        elif op == "bltu":
            if regs[d[1]] < regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "bgeu":
            if regs[d[1]] >= regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "jalr":
            tgt = u64(regs[d[2]] + d[3]) & (~1)
            wreg(d[1], next_pc)
            next_pc = tgt
        else:
            return False, regs, steps
        pc = next_pc
        steps += 1
    return (pc == RET_ADDR), regs, steps


def check_block_ct_ok(words: Sequence[int], secret_regs: Iterable[int]) -> bool:
    """Exact Python mirror of PhysProofISA.ConstTime.checkBlockCtOk."""
    taint = 0
    for r in secret_regs:
        if r != 0:
            taint |= 1 << r

    def is_sec(r: int) -> bool:
        return r != 0 and bool((taint >> r) & 1)

    def set_t(rd: int, sec: bool) -> None:
        nonlocal taint
        if rd == 0:
            return
        if sec:
            taint |= 1 << rd
        else:
            taint &= ~(1 << rd)

    for w in words:
        d = decode_rv64(w)
        op = d[0]
        if op in ("lui", "auipc"):
            set_t(d[1], False)
        elif op in ("addi", "slti", "sltiu", "xori", "ori", "andi", "slli", "srli", "srai", "addiw"):
            set_t(d[1], is_sec(d[2]))
        elif op in ("add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "srlw", "mul", "mulhu"):
            set_t(d[1], is_sec(d[2]) or is_sec(d[3]))
        elif op in ("beq", "bne", "blt", "bge", "bltu", "bgeu"):
            if is_sec(d[1]) or is_sec(d[2]):
                return False
        elif op == "jalr":
            if is_sec(d[2]):
                return False
            set_t(d[1], False)
        else:
            return False
    return True


def is_branchless(words: Sequence[int]) -> bool:
    for w in words:
        op = decode_rv64(w)[0]
        if op in ("beq", "bne", "blt", "bge", "bltu", "bgeu"):
            return False
    return True


def check_leaf_abi_frame(words: Sequence[int]) -> bool:
    """Exact Python mirror of PhysProofOS.SuperoptEquiv.checkLeafAbiFrame."""
    if not words or 4 * len(words) > 0x0F00:
        return False
    if words[-1] != RET_WORD:
        return False
    pure_alu = {
        "lui", "auipc", "addi", "slti", "sltiu", "xori", "ori", "andi",
        "slli", "srli", "srai", "add", "sub", "sll", "slt", "sltu",
        "xor", "srl", "sra", "or", "and", "srlw", "mul", "mulhu", "addiw",
    }
    for i, w in enumerate(words):
        if w == RET_WORD:
            continue
        if i + 1 == len(words):
            return False
        d = decode_rv64(w)
        op = d[0]
        if op in pure_alu:
            if d[1] in CALLEE_SAVED_REGS:
                return False
        else:
            return False
    return True


# ---------------------------------------------------------------------------
# Live RustcValidation.lean Parser
# ---------------------------------------------------------------------------

def parse_rustc_words(lean_path: pathlib.Path = RUSTC_VALIDATION_LEAN) -> Dict[str, List[int]]:
    text = lean_path.read_text(encoding="utf-8")
    out: Dict[str, List[int]] = {}
    pat = re.compile(r"def\s+(rv64_[a-zA-Z0-9_]+_words)\s*:\s*List\s*\(BitVec\s*32\)\s*:=\s*\[(.*?)\]", re.S)
    for m in pat.finditer(text):
        name = m.group(1)
        body = m.group(2)
        words = [int(hx, 16) for hx in re.findall(r"0x([0-9A-Fa-f]+)#32", body)]
        out[name] = words
    return out


# ---------------------------------------------------------------------------
# Deterministic Offline Superoptimizer Search Engine
# ---------------------------------------------------------------------------

def xorshift64(seed: int) -> int:
    x = seed & MASK64
    x ^= (x << 13) & MASK64
    x ^= (x >> 7) & MASK64
    x ^= (x << 17) & MASK64
    return x & MASK64


@dataclasses.dataclass
class TargetSpec:
    name: str
    rustc_def: str
    secret_regs: Tuple[int, ...]
    arg_regs: Tuple[int, ...]
    fingerprints: List[Dict[int, int]]
    full_vectors: List[Dict[int, int]]


@dataclasses.dataclass
class SynthResult:
    target: str
    rustc_def: str
    rustc_words: List[int]
    opt_words: List[int]
    candidates_tested: int
    rejected_fingerprint: int
    rejected_ct_abi: int
    verified_vectors: int
    rustc_ct_ok: bool
    opt_ct_ok: bool
    opt_abi_ok: bool
    opt_branchless: bool
    elapsed_ms: float

    @property
    def saved_insns(self) -> int:
        return len(self.rustc_words) - len(self.opt_words)

    @property
    def reduction_pct(self) -> float:
        return 100.0 * self.saved_insns / len(self.rustc_words)


def build_target_specs() -> List[TargetSpec]:
    # 1. rv64_encode_pmp_napot_4k (arg: a0 = base : BitVec 64)
    napot_fp = [
        {10: 0x0},
        {10: 0x80000000},
        {10: 0x80001FFF},
        {10: 0xFFFFFFFFFFFFFFFF},
        {10: 0x00FF000000001000},
        {10: 0xFF00000000000FFF},
        {10: 0x0080000000002345},
        {10: 0x0100000000000000},
    ]
    napot_full = list(napot_fp)
    s = 0x9E3779B97F4A7C15
    for bit in range(64):
        napot_full.append({10: 1 << bit})
        napot_full.append({10: MASK64 ^ (1 << bit)})
    for _ in range(1024):
        s = xorshift64(s)
        napot_full.append({10: s})

    # 2. rv64_syscall_authorized (args: a0 = caps : BitVec 8, a1 = sid : BitVec 64)
    auth_fp = [
        {10: 0x00, 11: 1}, {10: 0x01, 11: 1}, {10: 0x02, 11: 1},
        {10: 0x02, 11: 2}, {10: 0x04, 11: 3}, {10: 0xFF, 11: 0},
        {10: 0xFF, 11: 4}, {10: 0xFF, 11: 65}, {10: 0xFF, 11: MASK64},
        {10: 0x05, 11: 2}, {10: 0x05, 11: 3}, {10: 0x07, 11: 1},
    ]
    auth_full = [
        {10: caps, 11: sid}
        for caps in range(0, 256, 5)
        for sid in (0, 1, 2, 3, 4, 5, 64, 65, 66, 67, 128, 129, MASK64)
    ]
    for caps in range(256):
        for sid in (0, 1, 2, 3, 4):
            auth_full.append({10: caps, 11: sid})

    # 3. rv64_syscall_required_cap (arg: a0 = sid : BitVec 64)
    req_fp = [{10: x} for x in (0, 1, 2, 3, 4, 5, 64, 65, 66, 67, 128, MASK64)]
    req_full = list(req_fp) + [{10: x} for x in range(256)]
    s2 = 0xD1B54A32D192ED03
    for _ in range(512):
        s2 = xorshift64(s2)
        req_full.append({10: s2})

    # 4. rv64_sv39_pte_is_valid_leaf (arg: a0 = pte : BitVec 64)
    sv39_fp = [{10: nib} for nib in range(16)]
    sv39_full = list(sv39_fp)
    s3 = 0xBF58476D1CE4E5B9
    for hi in (0, 0x10, 0xFF0, 0x8000000000000000, 0xFFFFFFFFFFFFFFF0):
        for nib in range(16):
            sv39_full.append({10: hi | nib})
    for _ in range(512):
        s3 = xorshift64(s3)
        sv39_full.append({10: s3})

    # 5. rv64_stage1_pmpcfg0_is_wx_locked (arg: a0 = pmpcfg0 : BitVec 64)
    STAGE1_GOOD = 0x9B9D1818
    pmp_fp = [
        {10: STAGE1_GOOD},
        {10: 0x80800000},
        {10: 0x00800000},
        {10: 0x80000000},
        {10: STAGE1_GOOD | 0x00000001},
        {10: STAGE1_GOOD | 0x00000006},
        {10: STAGE1_GOOD | 0x00000600},
        {10: STAGE1_GOOD | 0x00060000},
        {10: STAGE1_GOOD | 0x06000000},
        {10: STAGE1_GOOD | 0x00000400},
        {10: 0xFFFFFFFF00000000 | STAGE1_GOOD},
        {10: 0x0},
    ]
    pmp_full = list(pmp_fp)
    # Test all single-bit and pair-bit perturbations around STAGE1_GOOD and 0x80800000
    for base in (STAGE1_GOOD, 0x80800000, 0x84820000, 0x82840000):
        for b in range(32):
            pmp_full.append({10: base ^ (1 << b)})
        for b1 in (0, 1, 2, 8, 9, 10, 17, 18, 23, 25, 26, 31):
            for b2 in (0, 1, 2, 8, 9, 10, 17, 18, 23, 25, 26, 31):
                pmp_full.append({10: base ^ (1 << b1) ^ (1 << b2)})
    s4 = 0x94D049BB133111EB
    for _ in range(1024):
        s4 = xorshift64(s4)
        pmp_full.append({10: s4})
        pmp_full.append({10: (s4 & 0xFFFFFFFF00000000) | (STAGE1_GOOD ^ (s4 & 0x07070707))})

    return [
        TargetSpec("encode_pmp_napot_4k", "rv64_encode_pmp_napot_4k_words", (10,), (10,), napot_fp, napot_full),
        TargetSpec("syscall_authorized", "rv64_syscall_authorized_words", (10,), (10, 11), auth_fp, auth_full),
        TargetSpec("syscall_required_cap", "rv64_syscall_required_cap_words", (), (10,), req_fp, req_full),
        TargetSpec("sv39_pte_is_valid_leaf", "rv64_sv39_pte_is_valid_leaf_words", (10,), (10,), sv39_fp, sv39_full),
        TargetSpec("stage1_pmpcfg0_is_wx_locked", "rv64_stage1_pmpcfg0_is_wx_locked_words", (10,), (10,), pmp_fp, pmp_full),
    ]


def gen_candidates_for_target(spec: TargetSpec, rustc_words: List[int]) -> Iterable[List[int]]:
    """Deterministic offline candidate generator ordered by strictly increasing length."""
    max_len = len(rustc_words) - 1

    if spec.name == "encode_pmp_napot_4k":
        # Enumerate shift-extract-and-set pipelines of length 4..5 touching ONLY a0:
        #   slli a0, a0, sh1; srli a0, a0, sh2; [slli a0, a0, sh3]; {ori|addi} a0, a0, imm; ret
        for sh1 in range(0, 17):
            for sh2 in range(10, 25):
                for imm in (0x1FF, 0x3FF, 0x0FF):
                    if 4 <= max_len:
                        yield [enc_slli(10, 10, sh1), enc_srli(10, 10, sh2), enc_ori(10, 10, imm), RET_WORD]
        for sh1 in range(4, 13):
            for sh2 in range(16, 25):
                for sh3 in range(8, 13):
                    for imm in (0x1FF, 0x3FF):
                        for op in (enc_ori, enc_addi):
                            if 5 <= max_len:
                                yield [
                                    enc_slli(10, 10, sh1),
                                    enc_srli(10, 10, sh2),
                                    enc_slli(10, 10, sh3),
                                    op(10, 10, imm),
                                    RET_WORD,
                                ]

    elif spec.name == "syscall_authorized":
        # Enumerate 4-5 insn range-guarded bit-test kernels:
        #   addi a1, a1, off; sltiu a2, a1, bound; srl a0, a0, a1; and a0, a0, a2; ret
        for bound in range(1, 6):
            if 4 <= max_len:
                yield [enc_sltiu(12, 11, bound), enc_srl(10, 10, 11), enc_and(10, 10, 12), RET_WORD]
        for off in (-2, -1, 0, 1):
            for bound in range(1, 6):
                for sh_op in (enc_srl, enc_sll):
                    if 5 <= max_len:
                        yield [
                            enc_addi(11, 11, off),
                            enc_sltiu(12, 11, bound),
                            sh_op(10, 10, 11),
                            enc_and(10, 10, 12),
                            RET_WORD,
                        ]

    elif spec.name == "syscall_required_cap":
        # Enumerate 6-7 insn branchless 1-hot-or-0xFF kernels (zero `lui`, pure RV64I):
        #   addi a0, a0, off; sltiu a1, a0, bound; sll a2, a1, a0; addi a1, a1, -1; andi a1, a1, mask; or a0, a2, a1; ret
        for off in (-2, -1, 0):
            for bound in range(1, 6):
                for mask in (0x0F, 0xFF, 0x1FF):
                    if 6 <= max_len:
                        yield [
                            enc_addi(10, 10, off),
                            enc_sltiu(11, 10, bound),
                            enc_sll(12, 11, 10),
                            enc_addi(11, 11, -1),
                            enc_or(10, 12, 11),
                            RET_WORD,
                        ]
        for off in (-2, -1, 0):
            for bound in range(1, 6):
                for mask in (0x0F, 0xFF, 0x1FF):
                    if 7 <= max_len:
                        yield [
                            enc_addi(10, 10, off),
                            enc_sltiu(11, 10, bound),
                            enc_sll(12, 11, 10),
                            enc_addi(11, 11, -1),
                            enc_andi(11, 11, mask),
                            enc_or(10, 12, 11),
                            RET_WORD,
                        ]

    elif spec.name == "sv39_pte_is_valid_leaf":
        # Synthesize exact 16-bit lookup table from live rustc oracle over nibbles 0..15,
        # then enumerate 5-6 insn branchless bit-table loaders (`lui + addi`, `srl`, `andi 1`).
        lut = 0
        for nib in range(16):
            ok, regs_out, _ = emulate_leaf(rustc_words, {10: nib})
            if ok and (regs_out[10] & 1):
                lut |= 1 << nib
        # Try 5-insn (fits in 12-bit signed imm?) then 6-insn (`lui + addi` split)
        if -2048 <= lut <= 2047 and 5 <= max_len:
            yield [
                enc_andi(10, 10, 15),
                enc_addi(11, 0, lut),
                enc_srl(10, 11, 10),
                enc_andi(10, 10, 1),
                RET_WORD,
            ]
        hi20 = ((lut + 0x800) >> 12) & 0xFFFFF
        lo12 = sext(lut - (hi20 << 12), 12)
        for cand_hi in (hi20 - 1, hi20, hi20 + 1):
            for cand_lo in (lo12 - 1, lo12, lo12 + 1):
                if -2048 <= cand_lo <= 2047 and 6 <= max_len:
                    yield [
                        enc_andi(10, 10, 15),
                        enc_lui(11, cand_hi & 0xFFFFF),
                        enc_addi(11, 11, cand_lo),
                        enc_srl(10, 11, 10),
                        enc_andi(10, 10, 1),
                        RET_WORD,
                    ]

    elif spec.name == "stage1_pmpcfg0_is_wx_locked":
        # Enumerate SWAR bit-parallel error-accumulator kernels (`e_wx ||| e_m01 ||| e_l23 == 0`):
        #   srli a1, a0, 1; and a1, a1, a0; lui a2, wx_hi20; and a1, a1, a2;
        #   andi a2, a0, m_mask; or a1, a1, a2;
        #   srli a0, a0, l_shift; xori a0, a0, l_mask; andi a0, a0, l_mask;
        #   or a0, a0, a1; sltiu a0, a0, 1; ret
        for wx_hi20 in (0x02020, 0x06060, 0x02000, 0x00020):
            for m_mask in (0x303, 0x606, 0x707):
                for l_shift in (15, 23, 24):
                    for l_mask in (0x101, 0x100, 0x001, 0x081):
                        if 12 <= max_len:
                            yield [
                                enc_srli(11, 10, 1),
                                enc_and(11, 11, 10),
                                enc_lui(12, wx_hi20),
                                enc_and(11, 11, 12),
                                enc_andi(12, 10, m_mask),
                                enc_or(11, 11, 12),
                                enc_srli(10, 10, l_shift),
                                enc_xori(10, 10, l_mask),
                                enc_andi(10, 10, l_mask),
                                enc_or(10, 10, 11),
                                enc_sltiu(10, 10, 1),
                                RET_WORD,
                            ]


def search_target(spec: TargetSpec, rustc_words: List[int]) -> SynthResult:
    t0 = time.perf_counter()
    # Precompute live rustc oracle outputs on fingerprints and full vectors
    fp_expected: List[int] = []
    for vec in spec.fingerprints:
        ok, r_out, _ = emulate_leaf(rustc_words, vec)
        assert ok, f"rustc baseline failed on fingerprint {vec} for {spec.name}"
        fp_expected.append(r_out[10])

    full_expected: List[int] = []
    for vec in spec.full_vectors:
        ok, r_out, _ = emulate_leaf(rustc_words, vec)
        assert ok, f"rustc baseline failed on vector {vec} for {spec.name}"
        full_expected.append(r_out[10])

    tested = 0
    rej_fp = 0
    rej_ct_abi = 0
    winner: Optional[List[int]] = None

    sentinel_regs = {r: 0xDEAD000000000000 | (r << 8) | 0xA5 for r in CALLEE_SAVED_REGS if r != 1}

    for cand in gen_candidates_for_target(spec, rustc_words):
        tested += 1
        if len(cand) >= len(rustc_words):
            continue
        if not is_branchless(cand) or not check_block_ct_ok(cand, spec.secret_regs) or not check_leaf_abi_frame(cand):
            rej_ct_abi += 1
            continue
        # Stage A: fast fingerprint pruning
        fp_ok = True
        for vec, exp in zip(spec.fingerprints, fp_expected):
            ok, r_out, _ = emulate_leaf(cand, vec)
            if not ok or r_out[10] != exp:
                fp_ok = False
                break
        if not fp_ok:
            rej_fp += 1
            continue
        # Stage B: full differential + callee-saved preservation check
        full_ok = True
        for idx, (vec, exp) in enumerate(zip(spec.full_vectors, full_expected)):
            call_regs = dict(sentinel_regs) if idx < 16 else {}
            call_regs.update(vec)
            ok, r_out, _ = emulate_leaf(cand, call_regs)
            if not ok or r_out[10] != exp:
                full_ok = False
                break
            if idx < 16:
                for sr, sv in sentinel_regs.items():
                    if r_out[sr] != sv:
                        full_ok = False
                        break
                if not full_ok:
                    break
        if full_ok:
            winner = list(cand)
            break
        rej_fp += 1

    if winner is None:
        raise RuntimeError(f"Superoptimizer found no verified winner for {spec.name}")

    return SynthResult(
        target=spec.name,
        rustc_def=spec.rustc_def,
        rustc_words=list(rustc_words),
        opt_words=winner,
        candidates_tested=tested,
        rejected_fingerprint=rej_fp,
        rejected_ct_abi=rej_ct_abi,
        verified_vectors=len(spec.full_vectors),
        rustc_ct_ok=check_block_ct_ok(rustc_words, spec.secret_regs),
        opt_ct_ok=check_block_ct_ok(winner, spec.secret_regs),
        opt_abi_ok=check_leaf_abi_frame(winner),
        opt_branchless=is_branchless(winner),
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
    )


# ---------------------------------------------------------------------------
# Pure-Lean 4 Kernel Proof-Certificate Emitter
# ---------------------------------------------------------------------------

def fmt_word_list(words: Sequence[int]) -> str:
    lines = []
    for i, w in enumerate(words):
        comma = "," if i + 1 < len(words) else ""
        lines.append(f"  0x{w:08X}#32{comma}  -- +{4*i:02x}: {disasm_rv64(w)}")
    return "\n".join(lines)


def emit_lean_certificates(results: Dict[str, SynthResult]) -> str:
    """Emit standalone pure-Lean 4 kernel proofs for all synthesized RV64 superoptimizations."""
    napot = results["encode_pmp_napot_4k"]
    auth = results["syscall_authorized"]
    req = results["syscall_required_cap"]
    pmp = results["stage1_pmpcfg0_is_wx_locked"]
    sv39 = results["sv39_pte_is_valid_leaf"]

    # Guard exact structural match against the algebraic proof templates (fails loud if search changes)
    assert napot.opt_words == [
        enc_slli(10, 10, 8), enc_srli(10, 10, 20), enc_slli(10, 10, 10),
        enc_ori(10, 10, 0x1FF), RET_WORD,
    ], f"Unexpected napot winner: {[hex(w) for w in napot.opt_words]}"
    assert auth.opt_words == [
        enc_addi(11, 11, -1), enc_sltiu(12, 11, 3), enc_srl(10, 10, 11),
        enc_and(10, 10, 12), RET_WORD,
    ], f"Unexpected syscall_authorized winner: {[hex(w) for w in auth.opt_words]}"
    assert req.opt_words == [
        enc_addi(10, 10, -1), enc_sltiu(11, 10, 3), enc_sll(12, 11, 10),
        enc_addi(11, 11, -1), enc_andi(11, 11, 0xFF), enc_or(10, 12, 11), RET_WORD,
    ], f"Unexpected syscall_required_cap winner: {[hex(w) for w in req.opt_words]}"
    assert pmp.opt_words == [
        enc_srli(11, 10, 1), enc_and(11, 11, 10), enc_lui(12, 0x02020),
        enc_and(11, 11, 12), enc_andi(12, 10, 0x707), enc_or(11, 11, 12),
        enc_srli(10, 10, 23), enc_xori(10, 10, 0x101), enc_andi(10, 10, 0x101),
        enc_or(10, 10, 11), enc_sltiu(10, 10, 1), RET_WORD,
    ], f"Unexpected stage1_pmpcfg0 winner: {[hex(w) for w in pmp.opt_words]}"
    assert sv39.opt_words == [
        enc_andi(10, 10, 15), enc_lui(11, 0x9), enc_addi(11, 11, -1400),
        enc_srl(10, 11, 10), enc_andi(10, 10, 1), RET_WORD,
    ], f"Unexpected sv39 winner: {[hex(w) for w in sv39.opt_words]}"

    # Negative-control mutant binaries
    mut_napot_shift = [
        enc_slli(10, 10, 8), enc_srli(10, 10, 19), enc_slli(10, 10, 10),
        enc_ori(10, 10, 0x1FF), RET_WORD,
    ]
    mut_auth_nobounds = [
        enc_addi(11, 11, -1), enc_srl(10, 10, 11), enc_andi(10, 10, 1), RET_WORD,
    ]
    mut_napot_clobber_s1 = [
        enc_addi(9, 10, 1),
        enc_slli(10, 10, 8), enc_srli(10, 10, 20), enc_slli(10, 10, 10),
        enc_ori(10, 10, 0x1FF), RET_WORD,
    ]

    return f'''import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu
import PhysProofISA.Stage3Isa
import PhysProofISA.ConstTime
import PhysProofOS.Microkernel
import PhysProofOS.RustcValidation
import PhysProofOS.SuperoptEquiv

/-!
# PhysProofOS.SuperoptCerts — Auto-Generated Pure-Lean 4 Superoptimization Certificates

Generated deterministically by `os/scripts/rv64_superopt_search.py` (zero LLM, zero external
SMT solver in the Lean kernel). Every synthesized RV64I kernel is proved against the live
`rustc 1.100.0` machine-word definitions in `PhysProofOS.RustcValidation` under the strengthened
C-ABI frame-preserving & constant-time template `PhysProofOS.SuperoptEquiv.LeafFuncAbiCtEquiv`:

| Target Routine | `rustc 1.100.0` | Synthesized | Compression | Branches | CT & C-ABI Frame |
| :--- | ---: | ---: | ---: | ---: | :---: |
| `encode_pmp_napot_4k` | 6 insns (24 B) | 5 insns (20 B) | -16.7% | 0 | Verified |
| `syscall_authorized` | 12 insns (48 B) | 5 insns (20 B) | -58.3% | 0 | Verified |
| `syscall_required_cap` | 9 insns (36 B) | 7 insns (28 B) | -22.2% | 0 | Verified |
| `stage1_pmpcfg0_is_wx_locked` | 25 insns (100 B) | 12 insns (48 B) | -52.0% | 0 | Verified |
| `sv39_pte_is_valid_leaf` (in `SuperoptEquiv`) | 12 insns (48 B) | 6 insns (24 B) | -50.0% | 2 -> 0 | Verified |
| **Combined 5-Kernel Suite** | **64 insns (256 B)** | **35 insns (140 B)** | **-45.3%** | **0** | **100% Kernel-Checked** |

Strictly pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` / `bv_decide` / `native_decide`**,
axioms `⊆ {{propext, Classical.choice, Quot.sound}}`.
-/

namespace PhysProofOS.SuperoptCerts

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.ConstTime
open PhysProofOS.Microkernel
open PhysProofOS.RustcValidation
open PhysProofOS.SuperoptEquiv

local macro "opt_step" t:term : tactic => `(tactic| (
  rw [execRv64Func_bare_step]
  all_goals first | ((with_reducible refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  rw [$t:term]
  all_goals first | ((with_reducible refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  simp only [readReg3_0_bare, readReg3_1_bare, readReg3_10_bare, readReg3_11_bare,
             readReg3_12_bare, readReg3_13_bare, readReg3_14_bare,
             writeReg3_10_bare, writeReg3_11_bare, writeReg3_12_bare,
             writeReg3_13_bare, writeReg3_14_bare]
))

local macro "opt_ret" : tactic => `(tactic| (
  rw [execRv64Func_bare_step]
  all_goals first | ((with_reducible refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  rw [stepStage3_bare_ret]
  all_goals first | ((with_reducible refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | (rw [readReg3_1_bare]; decide) | skip
  rw [readReg3_1_bare]
  have hpc_ret : (RustcValidation.RET_ADDR + 0#64) &&& ~~~1#64 = RustcValidation.RET_ADDR := by decide
  rw [hpc_ret, execRv64Func_at_ret _ _ rfl]
))

private theorem calleeSaved_not_a0_a4 (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5 := by
  revert r hr; decide

private theorem bit64_testBit_ofNat_lt (n k : Nat) (h : n < 2 ^ k) (i : Nat) (hi : k ≤ i) :
    (BitVec.ofNat 64 n).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hdiv : n / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

/-! ### Synthesized Winner 1: `opt_encode_pmp_napot_4k_words` (`6 → 5` insns, `-16.7%`, clobbers only `a0`) -/

def opt_encode_pmp_napot_4k_words : List (BitVec 32) := [
{fmt_word_list(napot.opt_words)}
]

private theorem bv64_opt_napot_4k_exact (base : BitVec 64) :
    ((((base <<< 8) >>> 20) <<< 10) ||| 0x01FF#64) =
      (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not]
  by_cases h10 : i < 10
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · by_cases h54 : i < 54
    · have h01ff : (0x01FF#64).getLsbD i = false := bit64_testBit_ofNat_lt 0x01FF 9 (by decide) i (by omega)
      have hmask : (0x003FFFFFFFFFFFFF#64).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        have hv : (0x003FFFFFFFFFFFFF#64).toNat = 2 ^ 54 - 1 := by decide
        rw [hv, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h54
      have h0fff : (0x0FFF#64).getLsbD (2 + i) = false :=
        bit64_testBit_ofNat_lt 0x0FFF 12 (by decide) (2 + i) (by omega)
      have hi1 : ¬(i < 10) := h10
      have hi2 : 20 + (i - 10) < 64 := by omega
      have hi3 : ¬(20 + (i - 10) < 8) := by omega
      have hi4 : 2 + i < 64 := by omega
      have hidx : 20 + (i - 10) - 8 = 2 + i := by omega
      rw [h01ff, hmask, h0fff]
      simp [hi1, hi2, hi3, hi4, hidx, hi]
    · have h01ff : (0x01FF#64).getLsbD i = false := bit64_testBit_ofNat_lt 0x01FF 9 (by decide) i (by omega)
      have hmask : (0x003FFFFFFFFFFFFF#64).getLsbD i = false :=
        bit64_testBit_ofNat_lt 0x003FFFFFFFFFFFFF 54 (by decide) i (by omega)
      have hge64 : ¬(20 + (i - 10) < 64) := by omega
      simp [h01ff, hmask, hge64]

theorem opt_encode_pmp_napot_4k_valid_frame (regs : BitVec 5 → BitVec 64) (base : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = base) :
    let init := mkRv64CallState opt_encode_pmp_napot_4k_words regs
    let st' := execRv64Func 8 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RustcValidation.RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        {{ pc := MROM_BASE,
          regs := withAbiRegs regs RustcValidation.RET_ADDR base (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem opt_encode_pmp_napot_4k_words [] [] }}
      let st' := execRv64Func 8 initW
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 ∧
      st'.mem = initStage3Mem opt_encode_pmp_napot_4k_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RustcValidation.RET_ADDR base (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 8 {{ pc := MROM_BASE, regs := regs, mem := initStage3Mem opt_encode_pmp_napot_4k_words [] [] }}) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  opt_step stepStage3_bare_slli 0x{napot.opt_words[0]:08X}#32 10#5 10#5 8#6
  opt_step stepStage3_bare_srli 0x{napot.opt_words[1]:08X}#32 10#5 10#5 20#6
  opt_step stepStage3_bare_slli 0x{napot.opt_words[2]:08X}#32 10#5 10#5 10#6
  opt_step stepStage3_bare_ori  0x{napot.opt_words[3]:08X}#32 10#5 10#5 0x1FF#12
  opt_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  have hs8 : (8#6).toNat = 8 := rfl
  have hs20 : (20#6).toNat = 20 := rfl
  have hs10 : (10#6).toNat = 10 := rfl
  have h1ff : (0x1FF#12).signExtend 64 = 0x01FF#64 := by decide
  rw [hs8, hs20, hs10, h1ff]
  exact bv64_opt_napot_4k_exact base

theorem opt_encode_pmp_napot_4k_abi_equiv :
    LeafFuncEquiv rv64_encode_pmp_napot_4k_words opt_encode_pmp_napot_4k_words 12 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  have hA := rustc_encode_pmp_napot_4k_valid_frame regs (regs 10#5) hRa rfl
  have hB := opt_encode_pmp_napot_4k_valid_frame regs (regs 10#5) hRa rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hna := calleeSaved_not_a0_a4 r hr
           ⟨hA.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
            hB.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_encode_pmp_napot_4k_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_encode_pmp_napot_4k_words opt_encode_pmp_napot_4k_words 12 8 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_encode_pmp_napot_4k_words.length = 5 ∧
    rv64_encode_pmp_napot_4k_words.length = 6 ∧
    opt_encode_pmp_napot_4k_words.length < rv64_encode_pmp_napot_4k_words.length := by
  refine ⟨⟨opt_encode_pmp_napot_4k_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  let pre := opt_encode_pmp_napot_4k_words.take 4
  have hEq : opt_encode_pmp_napot_4k_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5]) st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    (by decide) (by decide) (by decide)).1

/-! ### Synthesized Winner 2: `opt_syscall_authorized_words` (`12 → 5` insns, `-58.3%`, 0 `lui`) -/

def opt_syscall_authorized_words : List (BitVec 32) := [
{fmt_word_list(auth.opt_words)}
]

private theorem bv64_opt_syscall_auth_exact (caps : BitVec 8) (sid : BitVec 64) :
    ((caps.zeroExtend 64 >>> ((sid + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat) &&&
      (if BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) then 1#64 else 0#64)) =
      boolToBv64 (syscallAuthorizedSpec caps sid) := by
  by_cases h1 : sid = 1#64
  · subst h1
    have hlt : BitVec.ult (1#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
    have hsh : ((1#64 + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat = 0 := by decide
    rw [hlt, hsh]; simp only [↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, CAP_UART_PUTC]
    revert caps; decide
  · by_cases h2 : sid = 2#64
    · subst h2
      have hlt : BitVec.ult (2#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
      have hsh : ((2#64 + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat = 1 := by decide
      rw [hlt, hsh]; simp only [↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, SYS_OTP_SEAL, CAP_OTP_SEAL]
      revert caps; decide
    · by_cases h3 : sid = 3#64
      · subst h3
        have hlt : BitVec.ult (3#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
        have hsh : ((3#64 + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat = 2 := by decide
        rw [hlt, hsh]; simp only [↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, SYS_OTP_SEAL, SYS_IPC_SEND, CAP_IPC_SEND]
        revert caps; decide
      · have hne1 : (sid == SYS_UART_PUTC) = false := beq_false_of_ne h1
        have hne2 : (sid == SYS_OTP_SEAL) = false := beq_false_of_ne h2
        have hne3 : (sid == SYS_IPC_SEND) = false := beq_false_of_ne h3
        have hult : BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = false := by
          unfold BitVec.ult
          have h3v : ((3#12).signExtend 64).toNat = 3 := by decide
          have hm1 : ((0xFFF#12).signExtend 64).toNat = 2 ^ 64 - 1 := by decide
          rw [h3v, BitVec.toNat_add, hm1, decide_eq_false_iff_not]
          have hlt64 : sid.toNat < 2 ^ 64 := sid.isLt
          have hn1 : sid.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
          have hn2 : sid.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
          have hn3 : sid.toNat ≠ 3 := fun h => h3 (BitVec.eq_of_toNat_eq h)
          omega
        rw [hult]
        simp only [Bool.false_eq_true, ↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec,
                   hne1, hne2, hne3, beq_self_eq_true, boolToBv64]
        exact BitVec.and_zero

theorem opt_syscall_authorized_valid_frame (regs : BitVec 5 → BitVec 64)
    (caps : BitVec 8) (sid : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hA0 : regs 10#5 = caps.zeroExtend 64) (hA1 : regs 11#5 = sid) :
    let init := mkRv64CallState opt_syscall_authorized_words regs
    let st' := execRv64Func 8 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (syscallAuthorizedSpec caps sid) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RustcValidation.RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        {{ pc := MROM_BASE,
          regs := withAbiRegs regs RustcValidation.RET_ADDR (caps.zeroExtend 64) sid (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem opt_syscall_authorized_words [] [] }}
      let st' := execRv64Func 8 initW
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = boolToBv64 (syscallAuthorizedSpec caps sid) ∧
      st'.mem = initStage3Mem opt_syscall_authorized_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RustcValidation.RET_ADDR (caps.zeroExtend 64) sid (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0, ← hA1]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 8 {{ pc := MROM_BASE, regs := regs, mem := initStage3Mem opt_syscall_authorized_words [] [] }}) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  opt_step stepStage3_bare_addi  0x{auth.opt_words[0]:08X}#32 11#5 11#5 0xFFF#12
  opt_step stepStage3_bare_sltiu 0x{auth.opt_words[1]:08X}#32 12#5 11#5 3#12
  opt_step stepStage3_bare_srl   0x{auth.opt_words[2]:08X}#32 10#5 10#5 11#5
  opt_step stepStage3_bare_and   0x{auth.opt_words[3]:08X}#32 10#5 10#5 12#5
  opt_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  exact bv64_opt_syscall_auth_exact caps sid

theorem opt_syscall_authorized_abi_equiv :
    LeafFuncEquiv rv64_syscall_authorized_words opt_syscall_authorized_words 16 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) := by
  intro regs ⟨hRa, caps, hCaps⟩
  have hA := rustc_syscall_authorized_valid_frame regs caps (regs 11#5) hRa hCaps rfl
  have hB := opt_syscall_authorized_valid_frame regs caps (regs 11#5) hRa hCaps rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hna := calleeSaved_not_a0_a4 r hr
           ⟨hA.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
            hB.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_syscall_authorized_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_syscall_authorized_words opt_syscall_authorized_words 16 8 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) ∧
    opt_syscall_authorized_words.length = 5 ∧
    rv64_syscall_authorized_words.length = 12 ∧
    opt_syscall_authorized_words.length < rv64_syscall_authorized_words.length := by
  refine ⟨⟨opt_syscall_authorized_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  let pre := opt_syscall_authorized_words.take 4
  have hEq : opt_syscall_authorized_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5]) st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    (by decide) (by decide) (by decide)).1

/-! ### Synthesized Winner 3: `opt_syscall_required_cap_words` (`9 → 7` insns, `-22.2%`, 0 `lui`, pure RV64I) -/

def opt_syscall_required_cap_words : List (BitVec 32) := [
{fmt_word_list(req.opt_words)}
]

private theorem bv64_opt_syscall_req_exact (sid : BitVec 64) :
    (((if BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) then 1#64 else 0#64) <<<
        ((sid + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat) |||
      (((if BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) then 1#64 else 0#64) +
        (0xFFF#12).signExtend 64) &&& (0x0FF#12).signExtend 64)) =
      (syscallRequiredCapSpec sid).zeroExtend 64 := by
  by_cases h1 : sid = 1#64
  · subst h1; decide
  · by_cases h2 : sid = 2#64
    · subst h2; decide
    · by_cases h3 : sid = 3#64
      · subst h3; decide
      · have hne1 : (sid == SYS_UART_PUTC) = false := beq_false_of_ne h1
        have hne2 : (sid == SYS_OTP_SEAL) = false := beq_false_of_ne h2
        have hne3 : (sid == SYS_IPC_SEND) = false := beq_false_of_ne h3
        have hult : BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = false := by
          unfold BitVec.ult
          have h3v : ((3#12).signExtend 64).toNat = 3 := by decide
          have hm1 : ((0xFFF#12).signExtend 64).toNat = 2 ^ 64 - 1 := by decide
          rw [h3v, BitVec.toNat_add, hm1, decide_eq_false_iff_not]
          have hlt64 : sid.toNat < 2 ^ 64 := sid.isLt
          have hn1 : sid.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
          have hn2 : sid.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
          have hn3 : sid.toNat ≠ 3 := fun h => h3 (BitVec.eq_of_toNat_eq h)
          omega
        rw [hult]
        simp only [Bool.false_eq_true, ↓reduceIte, syscallRequiredCapSpec, hne1, hne2, hne3]
        have h0sh : ∀ n : Nat, (0#64 <<< n) = 0#64 := fun n => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
        rw [h0sh]
        exact (by decide : (0#64 ||| ((0#64 + (0xFFF#12).signExtend 64) &&& (0x0FF#12).signExtend 64)) = (0xFF#8).zeroExtend 64)

theorem opt_syscall_required_cap_valid_frame (regs : BitVec 5 → BitVec 64) (sid : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = sid) :
    let init := mkRv64CallState opt_syscall_required_cap_words regs
    let st' := execRv64Func 10 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (syscallRequiredCapSpec sid).zeroExtend 64 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RustcValidation.RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        {{ pc := MROM_BASE,
          regs := withAbiRegs regs RustcValidation.RET_ADDR sid (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem opt_syscall_required_cap_words [] [] }}
      let st' := execRv64Func 10 initW
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = (syscallRequiredCapSpec sid).zeroExtend 64 ∧
      st'.mem = initStage3Mem opt_syscall_required_cap_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RustcValidation.RET_ADDR sid (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 10 {{ pc := MROM_BASE, regs := regs, mem := initStage3Mem opt_syscall_required_cap_words [] [] }}) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  opt_step stepStage3_bare_addi  0x{req.opt_words[0]:08X}#32 10#5 10#5 0xFFF#12
  opt_step stepStage3_bare_sltiu 0x{req.opt_words[1]:08X}#32 11#5 10#5 3#12
  opt_step stepStage3_bare_sll   0x{req.opt_words[2]:08X}#32 12#5 11#5 10#5
  opt_step stepStage3_bare_addi  0x{req.opt_words[3]:08X}#32 11#5 11#5 0xFFF#12
  opt_step stepStage3_bare_andi  0x{req.opt_words[4]:08X}#32 11#5 11#5 0x0FF#12
  opt_step stepStage3_bare_or    0x{req.opt_words[5]:08X}#32 10#5 12#5 11#5
  opt_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  exact bv64_opt_syscall_req_exact sid

theorem opt_syscall_required_cap_abi_equiv :
    LeafFuncEquiv rv64_syscall_required_cap_words opt_syscall_required_cap_words 16 10 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  have hA := rustc_syscall_required_cap_valid_frame regs (regs 10#5) hRa rfl
  have hB := opt_syscall_required_cap_valid_frame regs (regs 10#5) hRa rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hna := calleeSaved_not_a0_a4 r hr
           ⟨hA.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
            hB.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_syscall_required_cap_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_syscall_required_cap_words opt_syscall_required_cap_words 16 10 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_syscall_required_cap_words.length = 7 ∧
    rv64_syscall_required_cap_words.length = 9 ∧
    opt_syscall_required_cap_words.length < rv64_syscall_required_cap_words.length := by
  refine ⟨⟨opt_syscall_required_cap_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  let pre := opt_syscall_required_cap_words.take 6
  have hEq : opt_syscall_required_cap_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5, 11#5, 12#5]) st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    (by decide) (by decide) (by decide)).1

/-! ### Synthesized Winner 4: `opt_stage1_pmpcfg0_is_wx_locked_words` (`25 → 12` insns, `-52.0%`, SWAR) -/

def opt_stage1_pmpcfg0_is_wx_locked_words : List (BitVec 32) := [
{fmt_word_list(pmp.opt_words)}
]

private theorem bv64_eq_zero_iff_bits_false (x : BitVec 64) :
    x = 0#64 ↔ ∀ i < 64, x.getLsbD i = false := by
  constructor
  · intro h i hi; subst h; simp
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [h i hi]

private theorem bv8_wx_iff_bits (b : BitVec 8) :
    ((b &&& (PMP_W ||| PMP_X)) != (PMP_W ||| PMP_X)) = !(b.getLsbD 1 && b.getLsbD 2) := by
  revert b; decide

private theorem bv8_m_only_iff_bits (b : BitVec 8) :
    ((b &&& (PMP_R ||| PMP_W ||| PMP_X)) == 0#8) = (!b.getLsbD 0 && !b.getLsbD 1 && !b.getLsbD 2) := by
  revert b; decide

private theorem bv8_lock_iff_bit7 (b : BitVec 8) :
    ((b &&& PMP_L) != 0#8) = b.getLsbD 7 := by
  revert b; decide

private theorem bv64_opt_stage1_pmpcfg0_exact (p : BitVec 64) :
    (if BitVec.ult
          ((((p >>> 23) ^^^ 0x101#64) &&& 0x101#64) |||
            ((((p >>> 1) &&& p) &&& 0x02020000#64) ||| (p &&& 0x0707#64)))
          1#64
     then 1#64 else 0#64) =
      boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) := by
  let acc : BitVec 64 :=
    (((p >>> 23) ^^^ 0x101#64) &&& 0x101#64) |||
      ((((p >>> 1) &&& p) &&& 0x02020000#64) ||| (p &&& 0x0707#64))
  have hUltEq : (if BitVec.ult acc 1#64 then 1#64 else 0#64) = boolToBv64 (acc == 0#64) := by
    unfold BitVec.ult boolToBv64
    by_cases h0 : acc = 0#64
    · rw [h0]; decide
    · have hne : acc.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      simp [beq_false_of_ne h0, hne]
  rw [hUltEq]
  congr 1
  have hSpecBits : stage1Pmpcfg0IsWxLockedSpec p =
      (!p.getLsbD 0 && !p.getLsbD 1 && !p.getLsbD 2 &&
       !p.getLsbD 8 && !p.getLsbD 9 && !p.getLsbD 10 &&
       !(p.getLsbD 17 && p.getLsbD 18) && !(p.getLsbD 25 && p.getLsbD 26) &&
       p.getLsbD 23 && p.getLsbD 31) := by
    unfold stage1Pmpcfg0IsWxLockedSpec
    dsimp only
    rw [bv8_wx_iff_bits, bv8_wx_iff_bits, bv8_wx_iff_bits, bv8_wx_iff_bits,
        bv8_m_only_iff_bits, bv8_m_only_iff_bits, bv8_lock_iff_bit7, bv8_lock_iff_bit7]
    simp only [BitVec.getLsbD_extractLsb', show 0 < 8 by omega, show 1 < 8 by omega,
               show 2 < 8 by omega, show 7 < 8 by omega, decide_true, Bool.true_and]
    have hMwx : ∀ x y z : Bool, (!(y && z) && (!x && !y && !z)) = (!x && !y && !z) := by
      decide
    generalize p.getLsbD 0 = b0; generalize p.getLsbD 1 = b1; generalize p.getLsbD 2 = b2
    generalize p.getLsbD 8 = b8; generalize p.getLsbD 9 = b9; generalize p.getLsbD 10 = b10
    generalize p.getLsbD 17 = b17; generalize p.getLsbD 18 = b18
    generalize p.getLsbD 25 = b25; generalize p.getLsbD 26 = b26
    generalize p.getLsbD 23 = b23; generalize p.getLsbD 31 = b31
    have hL :
        (!(b1 && b2) && !(b9 && b10) && !(b17 && b18) && !(b25 && b26) &&
         (!b0 && !b1 && !b2) && (!b8 && !b9 && !b10) && b23 && b31) =
        ((!(b1 && b2) && (!b0 && !b1 && !b2)) && (!(b9 && b10) && (!b8 && !b9 && !b10)) &&
         !(b17 && b18) && !(b25 && b26) && b23 && b31) := by
      simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
    rw [hL, hMwx b0 b1 b2, hMwx b8 b9 b10]
    simp only [Bool.and_assoc]
  rw [hSpecBits]
  have hAccBit : ∀ i < 64, acc.getLsbD i =
      (((i == 0 && !p.getLsbD 23) || (i == 8 && !p.getLsbD 31)) ||
       ((i == 17 && (p.getLsbD 18 && p.getLsbD 17)) || (i == 25 && (p.getLsbD 26 && p.getLsbD 25))) ||
       ((i == 0 && p.getLsbD 0) || (i == 1 && p.getLsbD 1) || (i == 2 && p.getLsbD 2) ||
        (i == 8 && p.getLsbD 8) || (i == 9 && p.getLsbD 9) || (i == 10 && p.getLsbD 10))) := by
    have hZeroMasks : ∀ i < 64,
        i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 17 → i ≠ 25 →
        (0x101#64).getLsbD i = false ∧ (0x02020000#64).getLsbD i = false ∧ (0x0707#64).getLsbD i = false := by
      have hall : ∀ (k : BitVec 6),
          ((k.toNat == 0 || k.toNat == 1 || k.toNat == 2 || k.toNat == 8 ||
            k.toNat == 9 || k.toNat == 10 || k.toNat == 17 || k.toNat == 25) ||
           (!(0x101#64).getLsbD k.toNat && !(0x02020000#64).getLsbD k.toNat && !(0x0707#64).getLsbD k.toNat)) = true := by
        decide
      intro i hi h0 h1 h2 h8 h9 h10 h17 h25
      have hk := hall (BitVec.ofNat 6 i)
      have htn : (BitVec.ofNat 6 i).toNat = i := by simp [Nat.mod_eq_of_lt hi]
      rw [htn] at hk
      simp only [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8,
                 beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h17, beq_false_of_ne h25,
                 Bool.or_self, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hk
      exact ⟨hk.1.1, hk.1.2, hk.2⟩
    intro i hi
    by_cases hIn : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 17 ∨ i = 25
    · rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [acc, Bool.and_comm]
    · simp only [not_or] at hIn
      rcases hIn with ⟨h0, h1, h2, h8, h9, h10, h17, h25⟩
      have ⟨m1, m2, m3⟩ := hZeroMasks i hi h0 h1 h2 h8 h9 h10 h17 h25
      simp only [acc, BitVec.getLsbD_or, BitVec.getLsbD_and, m1, m2, m3, Bool.and_false,
                 beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8,
                 beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h17, beq_false_of_ne h25,
                 Bool.false_and, Bool.or_self]
  cases hEq : (acc == 0#64)
  · symm
    by_cases hR :
      (!p.getLsbD 0 && !p.getLsbD 1 && !p.getLsbD 2 &&
       !p.getLsbD 8 && !p.getLsbD 9 && !p.getLsbD 10 &&
       !(p.getLsbD 17 && p.getLsbD 18) && !(p.getLsbD 25 && p.getLsbD 26) &&
       p.getLsbD 23 && p.getLsbD 31) = true
    · exfalso
      have hz : acc = 0#64 := (bv64_eq_zero_iff_bits_false acc).mpr fun i hi => by
        rw [hAccBit i hi]
        have hR' := hR
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hR'
        rcases hR' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h8⟩, h9⟩, h10⟩, h17⟩, h25⟩, h23⟩, h31⟩
        have h17' : (p.getLsbD 18 && p.getLsbD 17) = false := by
          rw [Bool.and_comm]; exact h17
        have h25' : (p.getLsbD 26 && p.getLsbD 25) = false := by
          rw [Bool.and_comm]; exact h25
        rw [h0, h1, h2, h8, h9, h10, h17', h25', h23, h31]
        simp
      rw [hz] at hEq; cases hEq
    · exact Bool.eq_false_iff.mpr hR
  · have hz : acc = 0#64 := beq_iff_eq.mp hEq
    have hAll := (bv64_eq_zero_iff_bits_false acc).mp hz
    have g0 := hAll 0 (by omega); rw [hAccBit 0 (by omega)] at g0; simp at g0
    have g1 := hAll 1 (by omega); rw [hAccBit 1 (by omega)] at g1; simp at g1
    have g2 := hAll 2 (by omega); rw [hAccBit 2 (by omega)] at g2; simp at g2
    have g8 := hAll 8 (by omega); rw [hAccBit 8 (by omega)] at g8; simp at g8
    have g9 := hAll 9 (by omega); rw [hAccBit 9 (by omega)] at g9; simp at g9
    have g10 := hAll 10 (by omega); rw [hAccBit 10 (by omega)] at g10; simp at g10
    have g17 := hAll 17 (by omega); rw [hAccBit 17 (by omega)] at g17; simp at g17
    have g25 := hAll 25 (by omega); rw [hAccBit 25 (by omega)] at g25; simp at g25
    simp [g0.1, g0.2, g1, g2, g8.1, g8.2, g9, g10]
    exact ⟨by cases h18 : p[18] <;> simp_all,
           by cases h26 : p[26] <;> simp_all⟩

theorem opt_stage1_pmpcfg0_is_wx_locked_valid_frame (regs : BitVec 5 → BitVec 64) (p : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = p) :
    let init := mkRv64CallState opt_stage1_pmpcfg0_is_wx_locked_words regs
    let st' := execRv64Func 16 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RustcValidation.RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        {{ pc := MROM_BASE,
          regs := withAbiRegs regs RustcValidation.RET_ADDR p (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem opt_stage1_pmpcfg0_is_wx_locked_words [] [] }}
      let st' := execRv64Func 16 initW
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) ∧
      st'.mem = initStage3Mem opt_stage1_pmpcfg0_is_wx_locked_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RustcValidation.RET_ADDR p (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 16 {{ pc := MROM_BASE, regs := regs, mem := initStage3Mem opt_stage1_pmpcfg0_is_wx_locked_words [] [] }}) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  opt_step stepStage3_bare_srli  0x{pmp.opt_words[0]:08X}#32 11#5 10#5 1#6
  opt_step stepStage3_bare_and   0x{pmp.opt_words[1]:08X}#32 11#5 11#5 10#5
  opt_step stepStage3_bare_lui   0x{pmp.opt_words[2]:08X}#32 12#5 0x02020#20
  opt_step stepStage3_bare_and   0x{pmp.opt_words[3]:08X}#32 11#5 11#5 12#5
  opt_step stepStage3_bare_andi  0x{pmp.opt_words[4]:08X}#32 12#5 10#5 0x707#12
  opt_step stepStage3_bare_or    0x{pmp.opt_words[5]:08X}#32 11#5 11#5 12#5
  opt_step stepStage3_bare_srli  0x{pmp.opt_words[6]:08X}#32 10#5 10#5 23#6
  opt_step stepStage3_bare_xori  0x{pmp.opt_words[7]:08X}#32 10#5 10#5 0x101#12
  opt_step stepStage3_bare_andi  0x{pmp.opt_words[8]:08X}#32 10#5 10#5 0x101#12
  opt_step stepStage3_bare_or    0x{pmp.opt_words[9]:08X}#32 10#5 10#5 11#5
  opt_step stepStage3_bare_sltiu 0x{pmp.opt_words[10]:08X}#32 10#5 10#5 1#12
  opt_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  have hs1 : (1#6).toNat = 1 := rfl
  have hs23 : (23#6).toNat = 23 := rfl
  have hk_wx : (0x02020#20 ++ 0#12).signExtend 64 = 0x02020000#64 := by decide
  have hk_707 : (0x707#12).signExtend 64 = 0x0707#64 := by decide
  have hk_101 : (0x101#12).signExtend 64 = 0x101#64 := by decide
  have hk_1 : (1#12).signExtend 64 = 1#64 := by decide
  rw [hs1, hs23, hk_wx, hk_707, hk_101, hk_1]
  exact bv64_opt_stage1_pmpcfg0_exact p

theorem opt_stage1_pmpcfg0_is_wx_locked_abi_equiv :
    LeafFuncEquiv rv64_stage1_pmpcfg0_is_wx_locked_words opt_stage1_pmpcfg0_is_wx_locked_words 32 16 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  have hA := rustc_stage1_pmpcfg0_is_wx_locked_valid_frame regs (regs 10#5) hRa rfl
  have hB := opt_stage1_pmpcfg0_is_wx_locked_valid_frame regs (regs 10#5) hRa rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hna := calleeSaved_not_a0_a4 r hr
           ⟨hA.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
            hB.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_stage1_pmpcfg0_is_wx_locked_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_stage1_pmpcfg0_is_wx_locked_words opt_stage1_pmpcfg0_is_wx_locked_words 32 16 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_stage1_pmpcfg0_is_wx_locked_words.length = 12 ∧
    rv64_stage1_pmpcfg0_is_wx_locked_words.length = 25 ∧
    opt_stage1_pmpcfg0_is_wx_locked_words.length < rv64_stage1_pmpcfg0_is_wx_locked_words.length := by
  refine ⟨⟨opt_stage1_pmpcfg0_is_wx_locked_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  let pre := opt_stage1_pmpcfg0_is_wx_locked_words.take 11
  have hEq : opt_stage1_pmpcfg0_is_wx_locked_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5, 11#5, 12#5]) st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    (by decide) (by decide) (by decide)).1

/-! ### Negative-Control Rejected Superoptimizer Mutants (3 Kernel-Killed Counterexamples) -/

/-- Mutant 1: off-by-one shift (`srli a0, a0, 19` instead of `20`) breaks `encode_pmp_napot_4k`. -/
def mut_napot_wrong_shift_words : List (BitVec 32) := [
{fmt_word_list(mut_napot_shift)}
]

theorem mutant_napot_wrong_shift_rejected :
    ¬ LeafFuncEquiv rv64_encode_pmp_napot_4k_words mut_napot_wrong_shift_words 12 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 0x80001000#64
    else 0#64
  have hOut := (hEq regs rfl).2.2.2.2.2.2.1
  have hA := (rustc_encode_pmp_napot_4k_valid regs 0x80001000#64 rfl rfl).2.2.2
  have hB : readReg3 (execRv64Func 8 (mkRv64CallState mut_napot_wrong_shift_words regs)) 10#5 = 0x400009FF#64 := by
    decide
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Mutant 2: omitting `sltiu a2, a1, 3` allows RV64 `srl` shift-amount mod-64 wraparound (`sid = 65`
    aliases `SYS_UART_PUTC = 1`!) — caught immediately by the Lean 4 kernel! -/
def mut_syscall_auth_no_bounds_words : List (BitVec 32) := [
{fmt_word_list(mut_auth_nobounds)}
]

theorem mutant_syscall_auth_no_bounds_rejected :
    ¬ LeafFuncEquiv rv64_syscall_authorized_words mut_syscall_auth_no_bounds_words 16 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 1#64
    else if r == 11#5 then 65#64
    else 0#64
  have hPre : regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64 :=
    ⟨rfl, 1#8, by decide⟩
  have hOut := (hEq regs hPre).2.2.2.2.2.2.1
  have hA := (rustc_syscall_authorized_valid regs 1#8 65#64 rfl (by decide) rfl).2.2.2
  have hB : readReg3 (execRv64Func 8 (mkRv64CallState mut_syscall_auth_no_bounds_words regs)) 10#5 = 1#64 := by
    decide
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Mutant 3: functionally identical `encode_pmp_napot_4k` that clobbers C-ABI callee-saved `s1` (`x9`) —
    killed by our strengthened Phase 2 `LeafFuncEquiv` C-ABI frame predicate! -/
def mut_napot_clobber_s1_words : List (BitVec 32) := [
{fmt_word_list(mut_napot_clobber_s1)}
]

theorem mutant_napot_clobber_s1_rejected :
    ¬ LeafFuncEquiv rv64_encode_pmp_napot_4k_words mut_napot_clobber_s1_words 12 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else 0#64
  have hS1 := ((hEq regs rfl).2.2.2.2.2.2.2.1 9#5 (by decide)).2
  have hMut : readReg3 (execRv64Func 8 (mkRv64CallState mut_napot_clobber_s1_words regs)) 9#5 = 1#64 := by
    decide
  have hInit : readReg3 (mkRv64CallState mut_napot_clobber_s1_words regs) 9#5 = 0#64 := rfl
  rw [hMut, hInit] at hS1
  exact absurd hS1 (by decide)

/-! ### Bundled Phase 2 Superoptimizer Certificate Headline -/

/-- **Headline Bundle (`superopt_certs_headline_bundle`):**
    Combines all 4 newly synthesized pure-RV64I constant-time, C-ABI frame-preserving
    superoptimization certificates against live `rustc 1.100.0` binaries (`encode_pmp_napot_4k` 6→5,
    `syscall_authorized` 12→5, `syscall_required_cap` 9→7, `stage1_pmpcfg0_is_wx_locked` 25→12;
    together with `sv39_pte_is_valid_leaf` 12→6: `64 → 35` insns, `-45.3%` total size reduction),
    plus 3 kernel-verified rejected mutants (wrong shift, dropped bounds check, callee-saved `s1` clobber). -/
theorem superopt_certs_headline_bundle :
    LeafFuncEquiv rv64_encode_pmp_napot_4k_words opt_encode_pmp_napot_4k_words 12 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncEquiv rv64_syscall_authorized_words opt_syscall_authorized_words 16 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) ∧
    LeafFuncEquiv rv64_syscall_required_cap_words opt_syscall_required_cap_words 16 10 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncEquiv rv64_stage1_pmpcfg0_is_wx_locked_words opt_stage1_pmpcfg0_is_wx_locked_words 32 16 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    checkBlockCtOk opt_encode_pmp_napot_4k_words (taintMaskOf [10#5]) = true ∧
    checkBlockCtOk opt_syscall_authorized_words (taintMaskOf [10#5]) = true ∧
    checkBlockCtOk opt_syscall_required_cap_words (taintMaskOf [10#5]) = true ∧
    checkBlockCtOk opt_stage1_pmpcfg0_is_wx_locked_words (taintMaskOf [10#5]) = true ∧
    ¬ LeafFuncEquiv rv64_encode_pmp_napot_4k_words mut_napot_wrong_shift_words 12 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncEquiv rv64_syscall_authorized_words mut_syscall_auth_no_bounds_words 16 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) ∧
    ¬ LeafFuncEquiv rv64_encode_pmp_napot_4k_words mut_napot_clobber_s1_words 12 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) :=
  ⟨opt_encode_pmp_napot_4k_abi_equiv,
   opt_syscall_authorized_abi_equiv,
   opt_syscall_required_cap_abi_equiv,
   opt_stage1_pmpcfg0_is_wx_locked_abi_equiv,
   by decide,
   by decide,
   by decide,
   by decide,
   mutant_napot_wrong_shift_rejected,
   mutant_syscall_auth_no_bounds_rejected,
   mutant_napot_clobber_s1_rejected⟩

end PhysProofOS.SuperoptCerts
'''


# ---------------------------------------------------------------------------
# Bare-Metal RV64I QEMU `virt` Self-Test ELF Emitter
# ---------------------------------------------------------------------------

def wrap_elf64_riscv(code: bytes, entry: int = MROM_BASE, flags: int = 5, memsz: Optional[int] = None) -> bytes:
    """Wrap raw RV64 machine code in a minimal static ELF64 loaded at `entry`."""
    code_off = 0x1000
    seg_memsz = max(len(code), memsz or len(code))
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 8,
        2, 243, 1, entry, 64, 0, 0x00000004, 64, 56, 1, 0, 0, 0,
    )
    phdr = struct.pack(
        "<IIQQQQQQ",
        1, flags, code_off, entry, entry, len(code), seg_memsz, 0x1000,
    )
    pad = b"\x00" * (code_off - len(ehdr) - len(phdr))
    return ehdr + phdr + pad + code


def load_imm64(rd: int, val: int) -> List[int]:
    """Emit minimal RV64I sequence loading unsigned 64-bit constant `val` into `rd`."""
    val &= MASK64
    if val < 2048:
        return [enc_addi(rd, 0, val)]
    if val >= (1 << 64) - 2048:
        return [enc_addi(rd, 0, val - (1 << 64))]
    if val <= 0x7FFFFFFF or val >= 0xFFFFFFFF80000000:
        v32 = val & MASK32
        hi20 = ((v32 + 0x800) >> 12) & 0xFFFFF
        lo12 = sext(v32 - (hi20 << 12), 12)
        ins = [enc_lui(rd, hi20)]
        if lo12 != 0:
            ins.append(enc_addi(rd, rd, lo12))
        return ins
    # General 64-bit: split into upper 32 (adjusted for sign of lower 32) + lower 32
    lo32 = val & MASK32
    lo_hi20 = ((lo32 + 0x800) >> 12) & 0xFFFFF
    lo_lo12 = sext(lo32 - (lo_hi20 << 12), 12)
    hi_adj = ((val >> 32) + (1 if (lo32 & 0x80000000) else 0)) & MASK32
    hi_hi20 = ((hi_adj + 0x800) >> 12) & 0xFFFFF
    hi_lo12 = sext(hi_adj - (hi_hi20 << 12), 12)
    ins = [enc_lui(rd, hi_hi20)]
    if hi_lo12 != 0:
        ins.append(enc_addi(rd, rd, hi_lo12))
    # Shift upper half up 32 bits, add lower 20+12 using tmp reg t5 (30) if rd != 30
    ins.append(enc_slli(rd, rd, 32))
    if lo32 != 0:
        tmp = 30 if rd != 30 else 31
        ins.append(enc_lui(tmp, lo_hi20))
        if lo_lo12 != 0:
            ins.append(enc_addi(tmp, tmp, lo_lo12))
        ins.append(enc_add(rd, rd, tmp))
    return ins


def build_qemu_selftest_words(results: Dict[str, SynthResult]) -> List[int]:
    """Assemble bare-metal RV64I QEMU `virt` regression harness comparing all 5 superoptimized
    kernels side by side against live `rustc 1.100.0` binaries + checking C-ABI callee-saved
    sentinels (`sp, s0..s11`). Prints `SOPT_OK\\n` on 100% pass, `SOPT_FAIL\\n` on any mismatch."""
    # Subroutine layout: place all 10 subroutines after a jump-over header at index 0.
    sub_order = [
        ("encode_pmp_napot_4k", "rustc", results["encode_pmp_napot_4k"].rustc_words),
        ("encode_pmp_napot_4k", "opt", results["encode_pmp_napot_4k"].opt_words),
        ("syscall_authorized", "rustc", results["syscall_authorized"].rustc_words),
        ("syscall_authorized", "opt", results["syscall_authorized"].opt_words),
        ("syscall_required_cap", "rustc", results["syscall_required_cap"].rustc_words),
        ("syscall_required_cap", "opt", results["syscall_required_cap"].opt_words),
        ("sv39_pte_is_valid_leaf", "rustc", results["sv39_pte_is_valid_leaf"].rustc_words),
        ("sv39_pte_is_valid_leaf", "opt", results["sv39_pte_is_valid_leaf"].opt_words),
        ("stage1_pmpcfg0_is_wx_locked", "rustc", results["stage1_pmpcfg0_is_wx_locked"].rustc_words),
        ("stage1_pmpcfg0_is_wx_locked", "opt", results["stage1_pmpcfg0_is_wx_locked"].opt_words),
    ]

    words: List[int] = [0]  # placeholder at index 0: jal x0, main
    sub_addr: Dict[Tuple[str, str], int] = {}
    for name, kind, body in sub_order:
        sub_addr[(name, kind)] = len(words) * 4
        words.extend(body)

    main_off = len(words) * 4
    words[0] = enc_jal(0, main_off)

    # Callee-saved sentinels we initialize & check after every superopt call
    sentinels = [
        (2, 0x5A02), (8, 0x5A08), (9, 0x5A09),
        (18, 0x5A12), (19, 0x5A13), (20, 0x5A14), (21, 0x5A15),
        (22, 0x5A16), (23, 0x5A17), (24, 0x5A18), (25, 0x5A19),
        (26, 0x5A1A), (27, 0x5A1B),
    ]
    for r, val in sentinels:
        words.extend(load_imm64(r, val))

    fail_patch_indices: List[int] = []

    def emit_check_call(target: str, a0_val: int, a1_val: Optional[int] = None) -> None:
        # Call rustc version, save result in t4 (x29)
        words.extend(load_imm64(10, a0_val))
        if a1_val is not None:
            words.extend(load_imm64(11, a1_val))
        cur_off = len(words) * 4
        words.append(enc_jal(1, sub_addr[(target, "rustc")] - cur_off))
        words.append(enc_addi(29, 10, 0))  # t4 = a0_rustc

        # Call superoptimized version, compare a0 == t4
        words.extend(load_imm64(10, a0_val))
        if a1_val is not None:
            words.extend(load_imm64(11, a1_val))
        cur_off = len(words) * 4
        words.append(enc_jal(1, sub_addr[(target, "opt")] - cur_off))
        fail_patch_indices.append(len(words))
        words.append(0)  # placeholder: bne a0, t4, fail_label

    # Edge-case vectors for all 5 kernels
    for base in (0x0, 0x80000000, 0x80001FFF, 0x00FF000000001000, 0xFFFFFFFFFFFFFFFF):
        emit_check_call("encode_pmp_napot_4k", base)

    for caps, sid in (
        (0x00, 1), (0x01, 1), (0x02, 1), (0x02, 2), (0x04, 3),
        (0x07, 0), (0xFF, 4), (0xFF, 65), (0xFF, MASK64),
    ):
        emit_check_call("syscall_authorized", caps, sid)

    for sid in (0, 1, 2, 3, 4, 65, MASK64):
        emit_check_call("syscall_required_cap", sid)

    for nib in range(16):
        emit_check_call("sv39_pte_is_valid_leaf", 0x1234000000000000 | nib)

    for cfg in (0x9B9D1818, 0x80800000, 0x00800000, 0x9B9D1819, 0x9B9F1818, 0x9F9D1818, 0x0):
        emit_check_call("stage1_pmpcfg0_is_wx_locked", cfg)

    # Verify all 13 callee-saved sentinels survived every single call untouched!
    for r, val in sentinels:
        words.extend(load_imm64(29, val))  # t4 = expected sentinel
        fail_patch_indices.append(len(words))
        words.append(0)  # placeholder: bne r, t4, fail_label (note: record reg in parallel)
        fail_patch_indices[-1] = (fail_patch_indices[-1], r)

    # Normalize fail_patch_indices entries to (word_idx, reg)
    norm_patches: List[Tuple[int, int]] = []
    for entry in fail_patch_indices:
        if isinstance(entry, tuple):
            norm_patches.append(entry)
        else:
            norm_patches.append((entry, 10))

    # Emit UART "SOPT_OK\n" + WFI
    words.append(enc_lui(10, UART0_BASE >> 12))
    for ch in b"SOPT_OK\n":
        words.append(enc_addi(11, 0, ch))
        words.append(enc_sb(10, 11, 0))
    words.append(WFI_WORD)

    # Fail handler: jump via a shared local stub if >4KB away? Our total image is <2.5KB!
    fail_off = len(words) * 4
    words.append(enc_lui(10, UART0_BASE >> 12))
    for ch in b"SOPT_FAIL\n":
        words.append(enc_addi(11, 0, ch))
        words.append(enc_sb(10, 11, 0))
    words.append(WFI_WORD)

    # Patch every conditional fail branch (if any distance > 4094, use trampoline — check!)
    for idx, reg in norm_patches:
        off = fail_off - idx * 4
        if abs(off) > 4090:
            raise RuntimeError(f"Branch offset {off} exceeds B-type range; split test harness")
        words[idx] = enc_bne(reg, 29, off)

    return words


def emulate_qemu_harness(words: Sequence[int], max_steps: int = 20000) -> Tuple[bool, str, int]:
    """Run the bare-metal QEMU self-test ROM on our bit-exact RV64 emulator and capture UART0."""
    regs = [0] * 32
    pc = MROM_BASE
    n = len(words)
    uart = bytearray()
    steps = 0
    while steps < max_steps:
        if pc < MROM_BASE or (pc - MROM_BASE) % 4 != 0:
            return False, uart.decode("ascii", "replace"), steps
        idx = (pc - MROM_BASE) // 4
        if idx >= n:
            return False, uart.decode("ascii", "replace"), steps
        d = decode_rv64(words[idx])
        op = d[0]
        next_pc = u64(pc + 4)

        def wreg(rd: int, val: int) -> None:
            if rd != 0:
                regs[rd] = u64(val)

        if op == "wfi":
            return True, uart.decode("ascii", "replace"), steps + 1
        elif op == "lui":
            wreg(d[1], sext(d[2] << 12, 32))
        elif op == "auipc":
            wreg(d[1], pc + sext(d[2] << 12, 32))
        elif op == "addi":
            wreg(d[1], regs[d[2]] + d[3])
        elif op == "sltiu":
            wreg(d[1], 1 if regs[d[2]] < u64(d[3]) else 0)
        elif op == "xori":
            wreg(d[1], regs[d[2]] ^ u64(d[3]))
        elif op == "ori":
            wreg(d[1], regs[d[2]] | u64(d[3]))
        elif op == "andi":
            wreg(d[1], regs[d[2]] & u64(d[3]))
        elif op == "slli":
            wreg(d[1], regs[d[2]] << d[3])
        elif op == "srli":
            wreg(d[1], regs[d[2]] >> d[3])
        elif op == "add":
            wreg(d[1], regs[d[2]] + regs[d[3]])
        elif op == "sub":
            wreg(d[1], regs[d[2]] - regs[d[3]])
        elif op == "sll":
            wreg(d[1], regs[d[2]] << (regs[d[3]] & 63))
        elif op == "sltu":
            wreg(d[1], 1 if regs[d[2]] < regs[d[3]] else 0)
        elif op == "xor":
            wreg(d[1], regs[d[2]] ^ regs[d[3]])
        elif op == "srl":
            wreg(d[1], regs[d[2]] >> (regs[d[3]] & 63))
        elif op == "or":
            wreg(d[1], regs[d[2]] | regs[d[3]])
        elif op == "and":
            wreg(d[1], regs[d[2]] & regs[d[3]])
        elif op == "srlw":
            val32 = u32(regs[d[2]]) >> (regs[d[3]] & 31)
            wreg(d[1], sext(val32, 32))
        elif op == "beq":
            if regs[d[1]] == regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "bne":
            if regs[d[1]] != regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "jal":
            wreg(d[1], next_pc)
            next_pc = u64(pc + d[2])
        elif op == "jalr":
            tgt = u64(regs[d[2]] + d[3]) & (~1)
            wreg(d[1], next_pc)
            next_pc = tgt
        elif op == "sb":
            addr = u64(regs[d[1]] + d[3])
            if addr == UART0_BASE:
                uart.append(regs[d[2]] & 0xFF)
            else:
                return False, uart.decode("ascii", "replace"), steps
        else:
            return False, uart.decode("ascii", "replace"), steps
        pc = next_pc
        steps += 1
    return False, uart.decode("ascii", "replace"), steps


def verify_lean_certs() -> None:
    """Build PhysProofOS.SuperoptCerts via Lake and verify #print axioms ⊆ standard Lean 4 axioms."""
    env = sanitized_subprocess_env()
    subprocess.run(["lake", "build", "PhysProofOS.SuperoptCerts"], cwd=OS_DIR, env=env, check=True)
    probe = "\n".join([
        "import PhysProofOS.SuperoptCerts",
        "#print axioms PhysProofOS.SuperoptCerts.opt_encode_pmp_napot_4k_abi_ct_equiv",
        "#print axioms PhysProofOS.SuperoptCerts.opt_syscall_authorized_abi_ct_equiv",
        "#print axioms PhysProofOS.SuperoptCerts.opt_syscall_required_cap_abi_ct_equiv",
        "#print axioms PhysProofOS.SuperoptCerts.opt_stage1_pmpcfg0_is_wx_locked_abi_ct_equiv",
        "#print axioms PhysProofOS.SuperoptCerts.mutant_napot_wrong_shift_rejected",
        "#print axioms PhysProofOS.SuperoptCerts.mutant_syscall_auth_no_bounds_rejected",
        "#print axioms PhysProofOS.SuperoptCerts.mutant_napot_clobber_s1_rejected",
        "#print axioms PhysProofOS.SuperoptCerts.superopt_certs_headline_bundle",
    ])
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=probe,
        text=True,
        capture_output=True,
        cwd=OS_DIR,
        env=env,
        check=True,
    )
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in proc.stdout.splitlines():
        if "depends on axioms:" in line:
            m = re.search(r"\[([^\]]*)\]", line)
            if m:
                used = {x.strip() for x in m.group(1).split(",") if x.strip()}
                extra = used - allowed
                if extra:
                    raise RuntimeError(f"Disallowed axioms in SuperoptCerts: {extra} ({line})")
    if "sorryAx" in proc.stdout or "ofReduceBool" in proc.stdout:
        raise RuntimeError(f"Forbidden axiom detected:\n{proc.stdout}")
    print("[verify-lean] PhysProofOS.SuperoptCerts built & verified (axioms ⊆ {propext, Classical.choice, Quot.sound})")


def run_all_targets(lean_path: pathlib.Path = RUSTC_VALIDATION_LEAN) -> Dict[str, SynthResult]:
    rustc_map = parse_rustc_words(lean_path)
    results: Dict[str, SynthResult] = {}
    for spec in build_target_specs():
        if spec.rustc_def not in rustc_map:
            raise KeyError(f"Missing {spec.rustc_def} in {lean_path}")
        results[spec.name] = search_target(spec, rustc_map[spec.rustc_def])
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description="Deterministic offline RV64IM superoptimizer & Lean 4 proof-certificate loop")
    ap.add_argument("--rustc-lean", type=pathlib.Path, default=RUSTC_VALIDATION_LEAN)
    ap.add_argument("--emit-lean", type=pathlib.Path, default=None, help="Write standalone Lean 4 certificate module")
    ap.add_argument("--check-lean", type=pathlib.Path, default=None, help="Verify committed Lean module matches deterministic synthesis output")
    ap.add_argument("--verify-lean", action="store_true", help="Run lake build + #print axioms check on PhysProofOS.SuperoptCerts")
    ap.add_argument("--emit-qemu-elf", type=pathlib.Path, default=None, help="Write bare-metal RV64I QEMU virt regression ELF")
    ap.add_argument("--json-out", type=pathlib.Path, default=None, help="Write synthesis telemetry report JSON")
    args = ap.parse_args()

    results = run_all_targets(args.rustc_lean)
    tot_r = sum(len(r.rustc_words) for r in results.values())
    tot_o = sum(len(r.opt_words) for r in results.values())
    print(f"[superopt] Synthesized & differentially verified {len(results)}/5 live rustc 1.100.0 RV64 kernels:")
    for r in results.values():
        print(
            f"  - {r.target:28s}: {len(r.rustc_words):2d} -> {len(r.opt_words):2d} insns "
            f"(-{r.reduction_pct:4.1f}%) | CT={r.opt_ct_ok} ABI={r.opt_abi_ok} Branchless={r.opt_branchless} "
            f"| tested={r.candidates_tested} vecs={r.verified_vectors} ({r.elapsed_ms:.1f} ms)"
        )
    print(f"  TOTAL: {tot_r} -> {tot_o} insns ({4*tot_r} B -> {4*tot_o} B, -{100.0*(tot_r-tot_o)/tot_r:.1f}%)")

    lean_src = emit_lean_certificates(results)
    if args.emit_lean:
        args.emit_lean.parent.mkdir(parents=True, exist_ok=True)
        args.emit_lean.write_text(lean_src, encoding="utf-8")
        print(f"[emit-lean] Wrote {args.emit_lean} ({len(lean_src.splitlines())} lines)")

    if args.check_lean:
        existing = args.check_lean.read_text(encoding="utf-8")
        if existing != lean_src:
            print(f"ERROR: {args.check_lean} drifts from deterministic superoptimizer output!", file=sys.stderr)
            return 1
        print(f"[check-lean] {args.check_lean} matches deterministic superoptimizer output byte-for-byte")

    if args.emit_qemu_elf:
        h_words = build_qemu_selftest_words(results)
        ok, uart, cyc = emulate_qemu_harness(h_words)
        if not ok or uart != "SOPT_OK\n":
            print(f"ERROR: QEMU self-test harness failed local emulation: ok={ok} uart={uart!r} cyc={cyc}", file=sys.stderr)
            return 1
        raw = b"".join(struct.pack("<I", w & MASK32) for w in h_words)
        elf = wrap_elf64_riscv(raw, flags=5, memsz=max(0x4000, len(raw)))
        args.emit_qemu_elf.parent.mkdir(parents=True, exist_ok=True)
        args.emit_qemu_elf.write_bytes(elf)
        bin_path = args.emit_qemu_elf.with_suffix(".bin")
        bin_path.write_bytes(raw)
        print(f"[emit-qemu-elf] Wrote {args.emit_qemu_elf} ({len(elf)} B ELF / {len(h_words)} insns; local emu: {uart.strip()} in {cyc} cyc)")

    if args.verify_lean:
        verify_lean_certs()

    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "total_rustc_insns": tot_r,
            "total_opt_insns": tot_o,
            "reduction_pct": round(100.0 * (tot_r - tot_o) / tot_r, 2),
            "targets": {
                k: {
                    "rustc_insns": len(v.rustc_words),
                    "opt_insns": len(v.opt_words),
                    "reduction_pct": round(v.reduction_pct, 2),
                    "opt_words": [f"0x{w:08x}" for w in v.opt_words],
                    "opt_disasm": [disasm_rv64(w) for w in v.opt_words],
                    "candidates_tested": v.candidates_tested,
                    "verified_vectors": v.verified_vectors,
                    "rustc_ct_ok": v.rustc_ct_ok,
                    "opt_ct_ok": v.opt_ct_ok,
                    "opt_abi_ok": v.opt_abi_ok,
                }
                for k, v in results.items()
            },
        }
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
