#!/usr/bin/env python3
"""Emit byte-identical RV64GC Phase-1 (baseline/superopt) & Stage-1 (isolation/isolation_superopt)
ROM binaries + minimal ELF64 images matching PhysProofOS/BootProof.lean word-for-word for QEMU `virt`
and browser Wasm execution.
"""
from __future__ import annotations

import json
import pathlib
import struct

RESET_PC = 0x80000000
UMODE_OFFSET = 0x2000
DOMB_OFFSET = 0x4000
ISOLATION_IMAGE_SIZE = 0x3000  # 12 KB flat image: 0x8000_0000..0x8000_2FFF
STAGE3_IMAGE_SIZE = 0x5000     # 20 KB flat image: M-mode @ +0, DomA @ +0x2000, DomB @ +0x4000


def enc_lui(rd: int, imm20: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | 0b0110111


def enc_auipc(rd: int, imm20: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | 0b0010111


def enc_addi(rd: int, rs1: int, imm12: int) -> int:
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b000 << 12) | ((rd & 0x1F) << 7) | 0b0010011


def enc_ori(rd: int, rs1: int, imm12: int) -> int:
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b110 << 12) | ((rd & 0x1F) << 7) | 0b0010011


def enc_slli(rd: int, rs1: int, shamt: int) -> int:
    return ((shamt & 0x3F) << 20) | ((rs1 & 0x1F) << 15) | (0b001 << 12) | ((rd & 0x1F) << 7) | 0b0010011


def enc_srli(rd: int, rs1: int, shamt: int) -> int:
    return ((shamt & 0x3F) << 20) | ((rs1 & 0x1F) << 15) | (0b101 << 12) | ((rd & 0x1F) << 7) | 0b0010011


def enc_lb(rd: int, rs1: int, imm12: int) -> int:
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b000 << 12) | ((rd & 0x1F) << 7) | 0b0000011


def enc_lbu(rd: int, rs1: int, imm12: int) -> int:
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b100 << 12) | ((rd & 0x1F) << 7) | 0b0000011


def enc_andi(rd: int, rs1: int, imm12: int) -> int:
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b111 << 12) | ((rd & 0x1F) << 7) | 0b0010011


def enc_xor(rd: int, rs1: int, rs2: int) -> int:
    return ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b100 << 12) | ((rd & 0x1F) << 7) | 0b0110011


def enc_add(rd: int, rs1: int, rs2: int) -> int:
    return ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b000 << 12) | ((rd & 0x1F) << 7) | 0b0110011


def enc_sub(rd: int, rs1: int, rs2: int) -> int:
    return (0b0100000 << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b000 << 12) | ((rd & 0x1F) << 7) | 0b0110011


def enc_or(rd: int, rs1: int, rs2: int) -> int:
    return ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b110 << 12) | ((rd & 0x1F) << 7) | 0b0110011


def enc_and(rd: int, rs1: int, rs2: int) -> int:
    return ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b111 << 12) | ((rd & 0x1F) << 7) | 0b0110011


def enc_mul(rd: int, rs1: int, rs2: int) -> int:
    return (0b0000001 << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b000 << 12) | ((rd & 0x1F) << 7) | 0b0110011


def enc_mulhu(rd: int, rs1: int, rs2: int) -> int:
    return (0b0000001 << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b011 << 12) | ((rd & 0x1F) << 7) | 0b0110011


def enc_ld(rd: int, rs1: int, imm12: int) -> int:
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b011 << 12) | ((rd & 0x1F) << 7) | 0b0000011


def enc_sd(rs1: int, rs2: int, imm12: int) -> int:
    hi = (imm12 >> 5) & 0x7F
    lo = imm12 & 0x1F
    return (hi << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b011 << 12) | (lo << 7) | 0b0100011


def enc_bltu(rs1: int, rs2: int, offset: int) -> int:
    imm = offset & 0x1FFF
    b12 = (imm >> 12) & 0x1
    b10_5 = (imm >> 5) & 0x3F
    b4_1 = (imm >> 1) & 0xF
    b11 = (imm >> 11) & 0x1
    return (
        (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | (0b110 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0b1100011
    )


def enc_jal(rd: int, offset: int) -> int:
    imm = offset & 0x1FFFFF
    b20 = (imm >> 20) & 0x1
    b10_1 = (imm >> 1) & 0x3FF
    b11 = (imm >> 11) & 0x1
    b19_12 = (imm >> 12) & 0xFF
    return (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 0x1F) << 7) | 0b1101111


def enc_beq(rs1: int, rs2: int, offset: int) -> int:
    imm = offset & 0x1FFF
    b12 = (imm >> 12) & 0x1
    b10_5 = (imm >> 5) & 0x3F
    b4_1 = (imm >> 1) & 0xF
    b11 = (imm >> 11) & 0x1
    return (
        (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | (0b000 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0b1100011
    )


def enc_sb(rs1: int, rs2: int, imm12: int) -> int:
    hi = (imm12 >> 5) & 0x7F
    lo = imm12 & 0x1F
    return (hi << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (0b000 << 12) | (lo << 7) | 0b0100011


def enc_bne(rs1: int, rs2: int, offset: int) -> int:
    imm = offset & 0x1FFF
    b12 = (imm >> 12) & 0x1
    b10_5 = (imm >> 5) & 0x3F
    b4_1 = (imm >> 1) & 0xF
    b11 = (imm >> 11) & 0x1
    return (
        (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | (0b001 << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0b1100011
    )


def enc_csrrw(rd: int, rs1: int, csr: int) -> int:
    return ((csr & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b001 << 12) | ((rd & 0x1F) << 7) | 0b1110011


def enc_csrrs(rd: int, rs1: int, csr: int) -> int:
    return ((csr & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b010 << 12) | ((rd & 0x1F) << 7) | 0b1110011


def enc_csrrc(rd: int, rs1: int, csr: int) -> int:
    return ((csr & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (0b011 << 12) | ((rd & 0x1F) << 7) | 0b1110011


def enc_csrrwi(rd: int, zimm: int, csr: int) -> int:
    return ((csr & 0xFFF) << 20) | ((zimm & 0x1F) << 15) | (0b101 << 12) | ((rd & 0x1F) << 7) | 0b1110011


ENC_ECALL = 0x00000073
ENC_MRET = 0x30200073
ENC_WFI = 0x10500073
ENC_JAL_BACK4 = 0xFFDFF06F

X0, T0, T1, T2, A0, A1, A2, A7, T3, T4, T5, T6 = 0, 5, 6, 7, 10, 11, 12, 17, 28, 29, 30, 31
CSR_MSTATUS = 0x300
CSR_MTVEC = 0x305
CSR_MEPC = 0x341
CSR_MCAUSE = 0x342
CSR_MTVAL = 0x343
CSR_PMPCFG0 = 0x3A0
CSR_PMPADDR0 = 0x3B0
CSR_PMPADDR1 = 0x3B1
CSR_PMPADDR2 = 0x3B2
CSR_PMPADDR3 = 0x3B3

BASELINE_WORDS = [
    enc_addi(T0, X0, 0xFFF),
    enc_srli(T0, T0, 10),
    enc_csrrw(X0, T0, CSR_PMPADDR0),
    enc_addi(T1, X0, 0x001),
    enc_ori(T1, T1, 0x002),
    enc_ori(T1, T1, 0x004),
    enc_ori(T1, T1, 0x018),
    enc_csrrw(X0, T1, CSR_PMPCFG0),
    enc_lui(A0, 0x10000),
    enc_addi(A1, X0, 0x04F),
    enc_sb(A0, A1, 0),
    enc_addi(A1, X0, 0x04B),
    enc_sb(A0, A1, 0),
    enc_addi(A1, X0, 0x00A),
    enc_sb(A0, A1, 0),
    ENC_WFI,
    ENC_JAL_BACK4,
]

SUPEROPT_WORDS = [
    enc_addi(T0, X0, 0xFFF),
    enc_csrrw(X0, T0, CSR_PMPADDR0),
    enc_csrrwi(X0, 0x1F, CSR_PMPCFG0),
    enc_lui(A0, 0x10000),
    enc_addi(A1, X0, 0x04F),
    enc_sb(A0, A1, 0),
    enc_addi(A1, X0, 0x04B),
    enc_sb(A0, A1, 0),
    enc_addi(A1, X0, 0x00A),
    enc_sb(A0, A1, 0),
    ENC_WFI,
    ENC_JAL_BACK4,
]

# Untrusted U-mode adversarial payload placed at 0x8000_2000 (PMP2: L|NAPOT|R|X, W^X locked).
# Computes Secret Vault address 0x8000_1000 and attempts an illegal byte load, immediately
# triggering hardware PMP Load Access Fault (mcause = 5, mtval = 0x8000_1000) to M-mode mtvec.
UMODE_ATTACK_WORDS = [
    enc_auipc(A0, 0xFFFFF),  # 0x8000_2000: a0 = 0x8000_2000 - 0x1000 = 0x8000_1000
    enc_lb(A1, A0, 0),       # 0x8000_2004: illegal load from Secret Vault -> traps mcause=5!
    ENC_JAL_BACK4,           # 0x8000_2008: unreachable fallback loop
]

# Stage-1 Baseline Isolation ROM (58 M-mode insns = 232 B, 59 cycles to WFI).
# Configures 4-entry PMP (0x9B9D_1818), writes canary 0xA5 to vault 0x8000_1000,
# sets mtvec & mepc = 0x8000_2000, clears mstatus.MPP = 00 (U-mode), scrubs 5 GPRs, executes mret.
# Trap handler verifies mcause == 5, prints "PMP_OK\n" over UART0, and halts via WFI.
ISOLATION_BASELINE_WORDS = [
    # 0x00..0x08: Write secret canary 0xA5 into M-mode Secret Vault (0x8000_1000)
    enc_auipc(A0, 1),                 # 0x00: a0 = 0x8000_1000
    enc_addi(A1, X0, 0x0A5),          # 0x04: a1 = 0xA5 (secret canary)
    enc_sb(A0, A1, 0),                # 0x08: DRAM[0x8000_1000] = 0xA5
    # 0x0C..0x14: Set mtvec -> trap_handler at 0x8000_0098 (0x0C + 0x8C)
    enc_auipc(T0, 0),                 # 0x0C: t0 = 0x8000_000C
    enc_addi(T0, T0, 0x08C),          # 0x10: t0 = 0x8000_0098
    enc_csrrw(X0, T0, CSR_MTVEC),     # 0x14: mtvec = 0x8000_0098
    # 0x18..0x44: Configure pmpaddr0..pmpaddr3 independently
    enc_lui(T0, 0x20000),             # 0x18: t0 = 0x2000_0000
    enc_addi(T0, T0, 0x1FF),          # 0x1C: t0 = 0x2000_01FF (PMP0: 0x8000_0000..0FFF)
    enc_csrrw(X0, T0, CSR_PMPADDR0),  # 0x20
    enc_lui(T0, 0x20000),             # 0x24: t0 = 0x2000_0000
    enc_addi(T0, T0, 0x5FF),          # 0x28: t0 = 0x2000_05FF (PMP1: 0x8000_1000..1FFF)
    enc_csrrw(X0, T0, CSR_PMPADDR1),  # 0x2C
    enc_lui(T0, 0x20001),             # 0x30: t0 = 0x2000_1000
    enc_addi(T0, T0, -0x601),         # 0x34: t0 = 0x2000_09FF (PMP2: 0x8000_2000..2FFF)
    enc_csrrw(X0, T0, CSR_PMPADDR2),  # 0x38
    enc_lui(T0, 0x20001),             # 0x3C: t0 = 0x2000_1000
    enc_addi(T0, T0, -0x201),         # 0x40: t0 = 0x2000_0DFF (PMP3: 0x8000_3000..3FFF)
    enc_csrrw(X0, T0, CSR_PMPADDR3),  # 0x44
    # 0x48..0x64: Assemble pmpcfg0 = 0x0000_0000_9B9D_1818 byte-by-byte
    enc_addi(T1, X0, 0x09B),          # 0x48: cfg3 = 0x9B (L|NAPOT|R|W)
    enc_slli(T1, T1, 8),              # 0x4C
    enc_ori(T1, T1, 0x09D),           # 0x50: cfg2 = 0x9D (L|NAPOT|R|X)
    enc_slli(T1, T1, 8),              # 0x54
    enc_ori(T1, T1, 0x018),           # 0x58: cfg1 = 0x18 (NAPOT, U denied)
    enc_slli(T1, T1, 8),              # 0x5C
    enc_ori(T1, T1, 0x018),           # 0x60: cfg0 = 0x18 (NAPOT, U denied)
    enc_csrrw(X0, T1, CSR_PMPCFG0),   # 0x64: pmpcfg0 = 0x9B9D_1818 (locks PMP2/3!)
    # 0x68..0x70: Set mepc = 0x8000_2000 (U-mode sandbox entry)
    enc_auipc(T0, 2),                 # 0x68: t0 = 0x8000_2068
    enc_addi(T0, T0, -0x68),          # 0x6C: t0 = 0x8000_2000
    enc_csrrw(X0, T0, CSR_MEPC),      # 0x70
    # 0x74..0x7C: Clear mstatus.MPP (bits [12:11] = 0x1800) -> U-mode (00)
    enc_addi(T2, X0, 3),              # 0x74
    enc_slli(T2, T2, 11),             # 0x78: t2 = 0x1800
    enc_csrrc(X0, T2, CSR_MSTATUS),   # 0x7C
    # 0x80..0x90: Scrub all 5 scratch GPRs (t0..t2, a0..a1) before entering U-mode
    enc_addi(T0, X0, 0),              # 0x80
    enc_addi(T1, X0, 0),              # 0x84
    enc_addi(T2, X0, 0),              # 0x88
    enc_addi(A0, X0, 0),              # 0x8C
    enc_addi(A1, X0, 0),              # 0x90
    # 0x94: Enter untrusted U-mode
    ENC_MRET,                         # 0x94
    # 0x98..0xE4: M-mode Trap Handler (verifies mcause == 5, emits "PMP_OK\n", WFI)
    enc_csrrs(T0, X0, CSR_MCAUSE),    # 0x98: t0 = mcause
    enc_addi(T1, X0, 5),              # 0x9C: expected Load Access Fault (5)
    enc_bne(T0, T1, 64),              # 0xA0: if mcause != 5 -> skip UART to 0xE0 (WFI)
    enc_lui(A0, 0x10000),             # 0xA4: a0 = UART0 (0x1000_0000)
    enc_addi(A1, X0, 0x050),          # 0xA8: 'P'
    enc_sb(A0, A1, 0),                # 0xAC
    enc_addi(A1, X0, 0x04D),          # 0xB0: 'M'
    enc_sb(A0, A1, 0),                # 0xB4
    enc_addi(A1, X0, 0x050),          # 0xB8: 'P'
    enc_sb(A0, A1, 0),                # 0xBC
    enc_addi(A1, X0, 0x05F),          # 0xC0: '_'
    enc_sb(A0, A1, 0),                # 0xC4
    enc_addi(A1, X0, 0x04F),          # 0xC8: 'O'
    enc_sb(A0, A1, 0),                # 0xCC
    enc_addi(A1, X0, 0x04B),          # 0xD0: 'K'
    enc_sb(A0, A1, 0),                # 0xD4
    enc_addi(A1, X0, 0x00A),          # 0xD8: '\n'
    enc_sb(A0, A1, 0),                # 0xDC
    ENC_WFI,                          # 0xE0
    ENC_JAL_BACK4,                    # 0xE4
]

# Stage-1 Superoptimized Isolation ROM (44 M-mode insns = 176 B, 45 cycles to WFI).
# -24.1% smaller (-14 insns / -56 B) and -23.7% faster (-14 cycles) than baseline via:
#   1. Reset-PC AUIPC fusion for mepc=0x8000_2000 & vault store -8(0x8000_1008) (-1 insn)
#   2. Shared pmpaddr base 0x2000_0000 + incremental +0x400 stepping (-3 insns)
#   3. Half-shifted pmpcfg0 synthesis (0x4DCE_8C0C << 1 = 0x9B9D_1818, zero bit-31 sign ext, -4 insns)
#   4. Zero-cost mstatus.MPP clear reusing pmpcfg0 bits [12:11]=11 via CSRRC (-2 insns)
#   5. Tight 2-register allocation (t0, t1) cutting GPR scrub from 5->2 insns (-3 insns)
#   6. UART duplicate 'P' register reuse in trap handler (-1 insn)
ISOLATION_SUPEROPT_WORDS = [
    # 0x00..0x04: Set mepc = 0x8000_2000 directly from reset PC
    enc_auipc(T0, 2),                 # 0x00: t0 = 0x8000_2000
    enc_csrrw(X0, T0, CSR_MEPC),      # 0x04: mepc = 0x8000_2000
    # 0x08..0x10: Write secret canary 0xA5 to Secret Vault 0x8000_1000 via -8(0x8000_1008)
    enc_auipc(T0, 1),                 # 0x08: t0 = 0x8000_1008
    enc_addi(T1, X0, 0x0A5),          # 0x0C: t1 = 0xA5
    enc_sb(T0, T1, -8),               # 0x10: DRAM[0x8000_1000] = 0xA5
    # 0x14..0x1C: Set mtvec -> trap_handler at 0x8000_0064 (0x14 + 0x50)
    enc_auipc(T0, 0),                 # 0x14: t0 = 0x8000_0014
    enc_addi(T0, T0, 0x050),          # 0x18: t0 = 0x8000_0064
    enc_csrrw(X0, T0, CSR_MTVEC),     # 0x1C: mtvec = 0x8000_0064
    # 0x20..0x40: Shared-base incremental pmpaddr0..3 (+0x400 steps)
    enc_lui(T0, 0x20000),             # 0x20: t0 = 0x2000_0000
    enc_addi(T0, T0, 0x1FF),          # 0x24: t0 = 0x2000_01FF
    enc_csrrw(X0, T0, CSR_PMPADDR0),  # 0x28
    enc_addi(T0, T0, 0x400),          # 0x2C: t0 = 0x2000_05FF
    enc_csrrw(X0, T0, CSR_PMPADDR1),  # 0x30
    enc_addi(T0, T0, 0x400),          # 0x34: t0 = 0x2000_09FF
    enc_csrrw(X0, T0, CSR_PMPADDR2),  # 0x38
    enc_addi(T0, T0, 0x400),          # 0x3C: t0 = 0x2000_0DFF
    enc_csrrw(X0, T0, CSR_PMPADDR3),  # 0x40
    # 0x44..0x54: Synthesize 0x0000_0000_9B9D_1818 via (0x4DCE_8C0C << 1) & reuse mask for mstatus.MPP!
    enc_lui(T0, 0x4DCE9),             # 0x44: t0 = 0x0000_0000_4DCE_9000
    enc_addi(T0, T0, -1012),          # 0x48: t0 = 0x0000_0000_4DCE_8C0C (-0x3F4)
    enc_slli(T0, T0, 1),              # 0x4C: t0 = 0x0000_0000_9B9D_1818
    enc_csrrw(X0, T0, CSR_PMPCFG0),   # 0x50: pmpcfg0 = 0x9B9D_1818 (locks PMP2/3!)
    enc_csrrc(X0, T0, CSR_MSTATUS),   # 0x54: clears mstatus.MPP (bits 12:11) preserving UXL/SXL!
    # 0x58..0x5C: Scrub the only 2 dirty GPRs (t0, t1) -> 0 before U-mode entry
    enc_addi(T0, X0, 0),              # 0x58
    enc_addi(T1, X0, 0),              # 0x5C
    # 0x60: Enter untrusted U-mode
    ENC_MRET,                         # 0x60
    # 0x64..0xAC: Superopt M-mode Trap Handler (reuses 'P' in a1)
    enc_csrrs(T0, X0, CSR_MCAUSE),    # 0x64: t0 = mcause
    enc_addi(T0, T0, -5),             # 0x68: t0 = mcause - 5
    enc_bne(T0, X0, 60),              # 0x6C: if mcause != 5 -> skip UART to 0xA8 (WFI)
    enc_lui(A0, 0x10000),             # 0x70: a0 = UART0 (0x1000_0000)
    enc_addi(A1, X0, 0x050),          # 0x74: 'P'
    enc_sb(A0, A1, 0),                # 0x78: emit 'P'
    enc_addi(T0, X0, 0x04D),          # 0x7C: 'M'
    enc_sb(A0, T0, 0),                # 0x80: emit 'M'
    enc_sb(A0, A1, 0),                # 0x84: emit 'P' (reuses a1!)
    enc_addi(A1, X0, 0x05F),          # 0x88: '_'
    enc_sb(A0, A1, 0),                # 0x8C
    enc_addi(A1, X0, 0x04F),          # 0x90: 'O'
    enc_sb(A0, A1, 0),                # 0x94
    enc_addi(A1, X0, 0x04B),          # 0x98: 'K'
    enc_sb(A0, A1, 0),                # 0x9C
    enc_addi(A1, X0, 0x00A),          # 0xA0: '\n'
    enc_sb(A0, A1, 0),                # 0xA4
    ENC_WFI,                          # 0xA8
    ENC_JAL_BACK4,                    # 0xAC
]

# Stage-2 U-mode Capability Syscall & Adversarial Vault Attack Payload (12 insns = 48 B @ 0x8000_2000).
# Invokes SYS_OTP_SEAL (a7=2, a0=0x09 -> 0x09^0x5A='S', zeroizing Vault OTP slot),
# 3x SYS_UART_PUTC ("SYS"), then attempts illegal Vault load at 0x8000_1000 (traps mcause=5).
UMODE_MICROKERNEL_WORDS = [
    0x00200893, 0x00900513, 0x00000073, 0x00100893,
    0x00000073, 0x05900513, 0x00000073, 0x05300513,
    0x00000073, 0xFFFFF517, 0xFDC50583, 0xFFDFF06F,
]

# Stage-2 Baseline Capability Microkernel ROM (98 M-mode insns = 392 B, 157 cycles to WFI).
# Exact word-for-word parity with PhysProofOS.Microkernel.bootMicrokernelRom.
MICROKERNEL_BASELINE_WORDS = [
    0x00001517, 0x0A500593, 0x00B50023, 0x00001517, 0xFFC50513, 0x05A00593,
    0x00B50023, 0x00001517, 0xFF450513, 0x00300593, 0x00B50023, 0x00000297,
    0x08C28293, 0x30529073, 0x200002B7, 0x1FF28293, 0x3B029073, 0x200002B7,
    0x5FF28293, 0x3B129073, 0x200012B7, 0x9FF28293, 0x3B229073, 0x200012B7,
    0xDFF28293, 0x3B329073, 0x09B00313, 0x00831313, 0x09D36313, 0x00831313,
    0x01836313, 0x00831313, 0x01836313, 0x3A031073, 0x00002297, 0xF7828293,
    0x34129073, 0x00300393, 0x00B39393, 0x3003B073, 0x00000293, 0x00000313,
    0x00000393, 0x00000513, 0x00000593, 0x30200073, 0x342022F3, 0x00800313,
    0x08629A63, 0x341022F3, 0x00428293, 0x34129073, 0x00001297, 0xF3028293,
    0x0102C383, 0x00100313, 0x02689463, 0x0013F313, 0x04030C63, 0x10000337,
    0x00A30023, 0x00000513, 0x00000293, 0x00000313, 0x00000393, 0x30200073,
    0x00200313, 0x02689A63, 0x0023F313, 0x02030663, 0xFFD3F313, 0x00628823,
    0x0082C303, 0x00028423, 0x0FF57513, 0x00654533, 0x00000293, 0x00000313,
    0x00000393, 0x30200073, 0xFFF00513, 0x00000293, 0x00000313, 0x00000393,
    0x30200073, 0x00500313, 0x02629463, 0x10000537, 0x05F00593, 0x00B50023,
    0x04F00593, 0x00B50023, 0x04B00593, 0x00B50023, 0x00A00593, 0x00B50023,
    0x10500073, 0xFFDFF06F,
]

# Stage-2 Superoptimized Capability Microkernel ROM (75 M-mode insns = 300 B, 131 cycles to WFI).
# -23.5% smaller (-23 insns / -92 B) and -16.6% faster (-26 cycles) than baseline.
# Exact word-for-word parity with PhysProofOS.Microkernel.bootMicrokernelSuperoptRom.
MICROKERNEL_SUPEROPT_WORDS = [
    0x00002297, 0x34129073, 0x00001297, 0x0A500313, 0xFE628C23, 0x05A00313,
    0x00628023, 0x00300313, 0x00628423, 0x00000297, 0x05028293, 0x30529073,
    0x200002B7, 0x1FF28293, 0x3B029073, 0x40028293, 0x3B129073, 0x40028293,
    0x3B229073, 0x40028293, 0x3B329073, 0x4DCE92B7, 0xC0C28293, 0x00129293,
    0x3A029073, 0x3002B073, 0x00000293, 0x00000313, 0x30200073, 0x342022F3,
    0xFF828293, 0x06029E63, 0x341022F3, 0x00428293, 0x34129073, 0x00001297,
    0xFFF88313, 0x02031263, 0xF842C283, 0x0012F293, 0x04028863, 0x100002B7,
    0x00A28023, 0x00000513, 0x00000293, 0x30200073, 0xFFF30313, 0x02031A63,
    0xF842C303, 0x00237313, 0x02030463, 0xF842C303, 0xFFD37313, 0xF8628223,
    0xF7C2C303, 0xF6028E23, 0x0FF57513, 0x00654533, 0x00000313, 0xFC5FF06F,
    0xFFF00513, 0xFF5FF06F, 0x00328293, 0x02029463, 0x10000537, 0x05F00593,
    0x00B50023, 0x04F00593, 0x00B50023, 0x04B00593, 0x00B50023, 0x00A00593,
    0x00B50023, 0x10500073, 0xFFDFF06F,
]

# Stage-3 Domain A U-Mode Payload (8 insns = 32 B @ PA 0x8000_2000 / VA 0x2000, ASID 1).
# Stores IPC message 0x5EED_CAFE into virtual data page VA 0x3000 and calls SYS_IPC_SEND_MAC (a7=3).
DOMA_STAGE3_WORDS = [
    0x5EEDD537, 0xAFE50513, 0x000035B7, 0x00A5B023,
    0x0005B503, 0x00300893, 0x00000073, 0xFFDFF06F,
]

# Stage-3 Domain B U-Mode Payload (12 insns = 48 B @ PA 0x8000_4000 / VA 0x4000, ASID 2).
# Invokes SYS_IPC_VERIFY_MAC (a7=4) authentic (a0=0) + 1-bit tamper (a0=1), then attempts
# cross-domain load VA 0x3000 (Sv39 mcause=13) and Vault load VA 0x1000 (PMP1 mcause=5).
DOMB_STAGE3_WORDS = [
    0x00400893, 0x00000513, 0x00000073, 0x000055B7,
    0x00A5B023, 0x00100513, 0x00000073, 0x00003537,
    0x00053583, 0x00001537, 0x00053583, 0xFFDFF06F,
]

# Stage-3 Baseline Sv39 + Two-Domain ASID + P61 Wegman-Carter Authenticated IPC ROM
# (297 M-mode insns = 1,188 B, 353 cycles to WFI, 23 live Sv39 walks, UART "IPC_MAC_REJ_MMU_OK\n").
# Exact word-for-word parity with PhysProofOS.Stage3Sv39Ipc.bootStage3BaselineRom.
STAGE3_BASELINE_WORDS = [
    0x00001517, 0x0A500593, 0x00B50023, 0x00001517, 0x01450513, 0x133705B7,
    0x02059593, 0x5A55E593, 0x00B53023, 0x00001517, 0x00450513, 0x0CAFE5B7,
    0x02059593, 0x3C35E593, 0x00B53023, 0x00008517, 0xFC450513, 0x200025B7,
    0x40158593, 0x00B53023, 0x00009517, 0xFB050513, 0x200035B7, 0x80158593,
    0x00B53023, 0x0000A517, 0xF9C50513, 0x200015B7, 0x8DB58593, 0x00B53823,
    0x200015B7, 0xCD758593, 0x00B53C23, 0x0000B517, 0xF7C50513, 0x200035B7,
    0x00158593, 0x00B53023, 0x0000C517, 0xF6850513, 0x200035B7, 0x40158593,
    0x00B53023, 0x0000D517, 0xF5450513, 0x200005B7, 0x4D758593, 0x00B53423,
    0x00053C23, 0x200015B7, 0x0DB58593, 0x02B53023, 0x200015B7, 0x4D758593,
    0x02B53423, 0x00000297, 0x0E828293, 0x30529073, 0x200002B7, 0x1FF28293,
    0x3B029073, 0x200002B7, 0x5FF28293, 0x3B129073, 0x200012B7, 0x9FF28293,
    0x3B229073, 0x200012B7, 0xDFF28293, 0x3B329073, 0x200012B7, 0x1FF28293,
    0x3B429073, 0x200012B7, 0x5FF28293, 0x3B529073, 0x200032B7, 0xFFF28293,
    0x3B629073, 0x09900313, 0x00831313, 0x09B36313, 0x00831313, 0x09D36313,
    0x00831313, 0x09B36313, 0x00831313, 0x09D36313, 0x00831313, 0x01836313,
    0x00831313, 0x01836313, 0x3A031073, 0x00800293, 0x01029293, 0x0012E293,
    0x02C29293, 0x00080337, 0x00836313, 0x0062E2B3, 0x18029073, 0x12000073,
    0x000022B7, 0x34129073, 0x00300393, 0x00B39393, 0x3003B073, 0x00000293,
    0x00000313, 0x00000393, 0x00000513, 0x00000593, 0x30200073, 0x342022F3,
    0x00800313, 0x26629463, 0x00300313, 0x12689C63, 0x180022F3, 0x0012F293,
    0x22029C63, 0x00001297, 0xE1C28293, 0x0202BE03, 0x0282BE83, 0x00050F13,
    0xFFF00F93, 0x003FDF93, 0x03EE0333, 0x03EE33B3, 0x00339393, 0x03D35F13,
    0x01E3E3B3, 0x01F37333, 0x00730333, 0x01D30333, 0x03D35393, 0x01F37333,
    0x00730333, 0x01F36463, 0x41F30333, 0x04A2B023, 0x0462B423, 0x100002B7,
    0x04900313, 0x00628023, 0x05000313, 0x00628023, 0x04300313, 0x00628023,
    0x05F00313, 0x00628023, 0x00800293, 0x01029293, 0x0022E293, 0x02C29293,
    0x00080337, 0x00B36313, 0x0062E2B3, 0x18029073, 0x12000073, 0x000042B7,
    0x34129073, 0x00000293, 0x00000313, 0x00000393, 0x00000E13, 0x00000E93,
    0x00000F13, 0x00000F93, 0x00000513, 0x00000593, 0x00000613, 0x00000693,
    0x00000713, 0x00000793, 0x00000813, 0x00000893, 0x00000093, 0x00000113,
    0x00000193, 0x00000213, 0x00000413, 0x00000493, 0x00000913, 0x00000993,
    0x00000A13, 0x00000A93, 0x00000B13, 0x00000B93, 0x00000C13, 0x00000C93,
    0x00000D13, 0x00000D93, 0x30200073, 0x00400313, 0x10689463, 0x180022F3,
    0x0012F293, 0x0E028E63, 0x341022F3, 0x00428293, 0x34129073, 0x00001297,
    0xCD428293, 0x0202BE03, 0x0282BE83, 0x0402BF03, 0x00AF4F33, 0x0482B283,
    0xFFF00F93, 0x003FDF93, 0x03EE0333, 0x03EE33B3, 0x00339393, 0x03D35F13,
    0x01E3E3B3, 0x01F37333, 0x00730333, 0x01D30333, 0x03D35393, 0x01F37333,
    0x00730333, 0x01F36463, 0x41F30333, 0x04531663, 0x100002B7, 0x04D00313,
    0x00628023, 0x04100313, 0x00628023, 0x04300313, 0x00628023, 0x05F00313,
    0x00628023, 0x00100513, 0x00000293, 0x00000313, 0x00000393, 0x00000E13,
    0x00000E93, 0x00000F13, 0x00000F93, 0x30200073, 0x100002B7, 0x05200313,
    0x00628023, 0x04500313, 0x00628023, 0x04A00313, 0x00628023, 0x05F00313,
    0x00628023, 0x00000513, 0x00000293, 0x00000313, 0x00000393, 0x00000E13,
    0x00000E93, 0x00000F13, 0x00000F93, 0x30200073, 0x341022F3, 0x00428293,
    0x34129073, 0xFFF00513, 0x00000293, 0x00000313, 0x30200073, 0x00D00313,
    0x04629063, 0x341022F3, 0x00428293, 0x34129073, 0x100002B7, 0x04D00313,
    0x00628023, 0x04D00313, 0x00628023, 0x05500313, 0x00628023, 0x05F00313,
    0x00628023, 0x00000293, 0x00000313, 0x30200073, 0x00500313, 0x02629063,
    0x100002B7, 0x04F00313, 0x00628023, 0x04B00313, 0x00628023, 0x00A00313,
    0x00628023, 0x10500073, 0xFFDFF06F,
]

# Stage-3 Superoptimized Sv39 + Two-Domain ASID + P61 Wegman-Carter Authenticated IPC ROM
# (214 M-mode insns = 856 B, 330 cycles to WFI — -27.9% size / -6.5% cycles vs baseline).
# Exact word-for-word parity with PhysProofOS.Stage3Sv39Ipc.bootStage3SuperoptRom.
STAGE3_SUPEROPT_WORDS = [
    0x00008297, 0x000013B7, 0x00139313, 0x34131073, 0x20002337, 0x40130313,
    0x0062B023, 0x007282B3, 0x40030313, 0x0062B023, 0x007282B3, 0x20001E37,
    0x8DBE0E13, 0x01C2B823, 0x3FCE0E13, 0x01C2BC23, 0x007282B3, 0x00730333,
    0x80030313, 0x0062B023, 0x007282B3, 0x40030313, 0x0062B023, 0x007282B3,
    0x404E0E13, 0x03C2B023, 0x3FCE0E13, 0x03C2B423, 0x407E0E33, 0x01C2B423,
    0x0002BC23, 0x00001297, 0x0A500313, 0xF8628223, 0x13370337, 0x02031313,
    0x5A536313, 0xFA62B223, 0x0CAFE337, 0x02031313, 0x3C336313, 0xFA62B623,
    0x00000297, 0x0A028293, 0x30529073, 0x200002B7, 0x1FF28293, 0x3B029073,
    0x40028293, 0x3B129073, 0x40028293, 0x3B229073, 0x40028293, 0x3B329073,
    0x40028293, 0x3B429073, 0x40028293, 0x3B529073, 0x200032B7, 0xFFF28293,
    0x3B629073, 0x4DCE92B7, 0xC0C28293, 0x00129293, 0x3002B073, 0x0099A337,
    0xB9D30313, 0x02031313, 0x0062E2B3, 0x3A029073, 0x800012B7, 0x02029293,
    0x00080337, 0x0062E2B3, 0x0082E293, 0x18029073, 0x12000073, 0x00000293,
    0x00000313, 0x00000393, 0x00000E13, 0x30200073, 0x342022F3, 0xFF828293,
    0x16029263, 0x341023F3, 0x00438393, 0x34139073, 0xFFD88313, 0x180023F3,
    0x0013F393, 0x14731063, 0x00001297, 0xEB02BE03, 0xEB82BE83, 0x0A031E63,
    0x00050F13, 0x194000EF, 0xECA2B823, 0xEC62BC23, 0x100002B7, 0x04900313,
    0x00628023, 0x05000313, 0x00628023, 0x04300313, 0x00628023, 0x05F00313,
    0x00628023, 0x800022B7, 0x02029293, 0x00080337, 0x0062E2B3, 0x00B2E293,
    0x18029073, 0x12000073, 0x000042B7, 0x34129073, 0x00000513, 0x00000593,
    0x00000893, 0x00000113, 0x00000193, 0x00000213, 0x00000413, 0x00000493,
    0x00000613, 0x00000693, 0x00000713, 0x00000793, 0x00000813, 0x00000913,
    0x00000993, 0x00000A13, 0x00000A93, 0x00000B13, 0x00000B93, 0x00000C13,
    0x00000C93, 0x00000D13, 0x00000D93, 0x0540006F, 0xED02BF03, 0x00AF4F33,
    0xED82B283, 0x0D4000EF, 0x00531A63, 0x00100513, 0x5F4343B7, 0x14D38393,
    0x0100006F, 0x00000513, 0x5F4A43B7, 0x55238393, 0x10000337, 0x00730023,
    0x0083D393, 0x00730023, 0x0083D393, 0x00730023, 0x0083D393, 0x00730023,
    0x00000E13, 0x00000E93, 0x00000F13, 0x00000F93, 0x00000093, 0x00000293,
    0x00000313, 0x00000393, 0x30200073, 0xFFF00513, 0xFD9FF06F, 0xFFB28293,
    0x02029A63, 0x341022F3, 0x00428293, 0x34129073, 0x100002B7, 0x04D00313,
    0x00628023, 0x00628023, 0x05500313, 0x00628023, 0x05F00313, 0x00628023,
    0xFB1FF06F, 0x00828293, 0x02029063, 0x10000337, 0x04F00393, 0x00730023,
    0x04B00393, 0x00730023, 0x00A00393, 0x00730023, 0x10500073, 0xFFDFF06F,
    0xFFF00F93, 0x003FDF93, 0x03EE0333, 0x03EE33B3, 0x00339393, 0x03D35F13,
    0x01E3E3B3, 0x01F37333, 0x00730333, 0x01D30333, 0x03D35393, 0x01F37333,
    0x00730333, 0x01F36463, 0x41F30333, 0x00008067,
]


def _emit_load_u61(rd: int, val: int) -> list[int]:
    """Emit sign-extension-free RV64I sequence loading an unsigned 61-bit integer into `rd`."""
    assert 0 <= val < (1 << 61)
    chunks = [(val >> shift) & 0x7FF for shift in (55, 44, 33, 22, 11, 0)]
    out = [enc_addi(rd, X0, chunks[0])]
    for ch in chunks[1:]:
        out.append(enc_slli(rd, rd, 11))
        if ch:
            out.append(enc_ori(rd, rd, ch))
    return out


def _build_pcc_wire_gate_roms() -> tuple[list[int], list[int]]:
    """Build Verified ROM #9 (`pcc_wire_gate`, PP-0260):
    M-mode <2,500-SLOC PCC Binary Wire Reference Monitor (0x8000_0000) +
    untrusted U-mode Domain A neural proposer (0x8000_2000).
    Proves all three live hardware monitor paths over UART0 -> `PCC_REJ_GATE_OK\\n`:
      1. ECALL #1: Unauthorized Vault MMIO (0x8000_1000) -> rejected (`PCC_`), `a0 = -1`.
      2. ECALL #2: Authorized UART0 (0x1000_0000) + forged F_{P61} MAC -> rejected (`REJ_`), `a0 = -1`.
      3. ECALL #3: Authorized UART0 (0x1000_0000) + exact Wegman-Carter F_{P61} MAC -> admitted (`GATE_OK\\n`), WFI.
    """
    p61 = (1 << 61) - 1
    k1 = 0x1337000005A5
    k2 = 0x0CAFE00003C3
    valid_addr = 0x10000000
    valid_byte = 0x4F  # 'O'
    valid_tag = (k1 * (valid_addr ^ valid_byte) + k2) % p61

    # --- Untrusted U-mode Domain A payload @ 0x8000_2000 ---
    u_words: list[int] = [
        # ECALL #1: Adversarial Vault target 0x8000_1000 -> capability/window DENY ("PCC_")
        enc_addi(A7, X0, 1),
        enc_auipc(A0, 0xFFFFF),         # 0x8000_2004 - 0x1000 = 0x8000_1004
        enc_addi(A0, A0, -4),           # a0 = 0x8000_1000 (Secret Vault!)
        enc_addi(A1, X0, 0x47),         # 'G'
        enc_addi(A2, X0, 0x123),        # forged tag
        ENC_ECALL,
        # ECALL #2: Valid UART0 0x1000_0000 + forged MAC -> F_{P61} MAC DENY ("REJ_")
        enc_addi(A7, X0, 1),
        enc_lui(A0, 0x10000),           # a0 = 0x1000_0000 (UART0)
        enc_addi(A1, X0, 0x58),         # 'X' (must NEVER be emitted!)
        enc_addi(A2, X0, 0x3AD),        # forged tag
        ENC_ECALL,
        # ECALL #3: Valid UART0 0x1000_0000 + authentic F_{P61} MAC -> ADMIT ("GATE_OK\n") + WFI
        enc_addi(A7, X0, 1),
        enc_lui(A0, 0x10000),
        enc_addi(A1, X0, valid_byte),
    ]
    u_words.extend(_emit_load_u61(A2, valid_tag))
    u_words.append(ENC_ECALL)
    u_words.append(ENC_JAL_BACK4)

    # --- M-mode PCC Wire Reference Monitor @ 0x8000_0000 (2-pass label assembler) ---
    def assemble(labels: dict[str, int]) -> tuple[list[int], dict[str, int]]:
        w: list[int] = []
        pos: dict[str, int] = {}

        def mark(name: str) -> None:
            pos[name] = len(w) * 4

        def emit_uart_str(s: str) -> None:
            w.append(enc_lui(T0, 0x10000))
            for ch in s:
                w.append(enc_addi(T1, X0, ord(ch)))
                w.append(enc_sb(T0, T1, 0))

        def rel(target: str) -> int:
            return labels.get(target, 0) - len(w) * 4

        # 1. Seed secret F_{P61} keys k1, k2 into M-mode Vault (0x8000_1000, 0x8000_1008)
        w.append(enc_auipc(T0, 1))                # t0 = 0x8000_1000 (PC=0)
        w.extend(_emit_load_u61(T1, k1))
        w.append(enc_sd(T0, T1, 0))               # DRAM[0x8000_1000] = k1
        w.extend(_emit_load_u61(T1, k2))
        w.append(enc_sd(T0, T1, 8))               # DRAM[0x8000_1008] = k2

        # 2. Set mtvec = trap_handler
        pc_mtvec = len(w) * 4
        w.append(enc_auipc(T0, 0))
        w.append(enc_addi(T0, T0, labels.get("trap_handler", pc_mtvec) - pc_mtvec))
        w.append(enc_csrrw(X0, T0, CSR_MTVEC))

        # 3. Lock 4-entry PMP (0x9B9D_1818): M-ROM + Vault U-denied, U-code R|X locked, U-data R|W locked
        w.append(enc_lui(T0, 0x20000))
        w.append(enc_addi(T0, T0, 0x1FF))
        w.append(enc_csrrw(X0, T0, CSR_PMPADDR0))
        w.append(enc_addi(T0, T0, 0x400))
        w.append(enc_csrrw(X0, T0, CSR_PMPADDR1))
        w.append(enc_addi(T0, T0, 0x400))
        w.append(enc_csrrw(X0, T0, CSR_PMPADDR2))
        w.append(enc_addi(T0, T0, 0x400))
        w.append(enc_csrrw(X0, T0, CSR_PMPADDR3))
        w.append(enc_lui(T0, 0x4DCE9))
        w.append(enc_addi(T0, T0, -1012))
        w.append(enc_slli(T0, T0, 1))
        w.append(enc_csrrw(X0, T0, CSR_PMPCFG0))
        w.append(enc_csrrc(X0, T0, CSR_MSTATUS))  # clears mstatus.MPP -> U-mode (00)

        # 4. Set mepc = 0x8000_2000, scrub scratch GPRs, enter untrusted U-mode
        pc_mepc = len(w) * 4
        w.append(enc_auipc(T0, 2))
        w.append(enc_addi(T0, T0, -pc_mepc))
        w.append(enc_csrrw(X0, T0, CSR_MEPC))
        w.append(enc_addi(T0, X0, 0))
        w.append(enc_addi(T1, X0, 0))
        w.append(ENC_MRET)

        # 5. M-mode PCC Binary Wire Reference Monitor Trap Handler
        mark("trap_handler")
        w.append(enc_csrrs(T0, X0, CSR_MCAUSE))
        w.append(enc_addi(T1, X0, 8))             # expect ECALL from U-mode (mcause=8)
        w.append(enc_bne(T0, T1, rel("halt_bad")))
        # Advance mepc += 4 past ecall
        w.append(enc_csrrs(T0, X0, CSR_MEPC))
        w.append(enc_addi(T0, T0, 4))
        w.append(enc_csrrw(X0, T0, CSR_MEPC))
        # Check syscall capability a7 == 1 (SYS_PCC_ACTUATE)
        w.append(enc_addi(T1, X0, 1))
        w.append(enc_bne(A7, T1, rel("rej_addr")))
        # Check physical MMIO allowlist: a0 == 0x1000_0000 (UART0)
        w.append(enc_lui(T1, 0x10000))
        w.append(enc_bne(A0, T1, rel("rej_addr")))

        # Load secret keys k1, k2 from M-mode Vault (0x8000_1000, 0x8000_1008)
        pc_vault = len(w) * 4
        w.append(enc_auipc(T0, 1))                # t0 = 0x8000_1000 + pc_vault
        w.append(enc_addi(T0, T0, -pc_vault))     # t0 = 0x8000_1000
        w.append(enc_ld(T3, T0, 0))               # t3 = k1
        w.append(enc_ld(T4, T0, 8))               # t4 = k2
        w.append(enc_xor(T5, A0, A1))             # t5 = msg = a0 ^ a1

        # Constant-time RV64M F_{2^61-1} Wegman-Carter MAC (exact P61Rv64Mac routine)
        w.append(enc_addi(T6, X0, -1))
        w.append(enc_srli(T6, T6, 3))             # t6 = P61 = 2^61 - 1
        w.append(enc_mul(T1, T3, T5))             # lo
        w.append(enc_mulhu(T2, T3, T5))           # hi
        w.append(enc_slli(T2, T2, 3))
        w.append(enc_srli(T5, T1, 61))
        w.append(enc_or(T2, T2, T5))              # q
        w.append(enc_and(T1, T1, T6))             # r
        w.append(enc_add(T1, T1, T2))             # s1
        w.append(enc_add(T1, T1, T4))             # s2 = s1 + k2
        w.append(enc_srli(T2, T1, 61))            # q2
        w.append(enc_and(T1, T1, T6))             # r2
        w.append(enc_add(T1, T1, T2))             # s3
        w.append(enc_bltu(T1, T6, 8))
        w.append(enc_sub(T1, T1, T6))             # t1 = exact wcMac61(k1, k2, msg)

        # Verify MAC tag == a2
        w.append(enc_bne(T1, A2, rel("rej_mac")))

        # Authenticated ADMIT: emit "GATE_OK\n", scrub keys, halt cleanly via WFI
        emit_uart_str("GATE_OK\n")
        for r in (T0, T1, T2, T3, T4, T5, T6):
            w.append(enc_addi(r, X0, 0))
        w.append(ENC_WFI)
        w.append(ENC_JAL_BACK4)

        mark("rej_addr")
        emit_uart_str("PCC_")
        w.append(enc_addi(A0, X0, -1))
        w.append(enc_jal(X0, rel("scrub_mret")))

        mark("rej_mac")
        emit_uart_str("REJ_")
        w.append(enc_addi(A0, X0, -1))

        mark("scrub_mret")
        for r in (T0, T1, T2, T3, T4, T5, T6):
            w.append(enc_addi(r, X0, 0))
        w.append(ENC_MRET)

        mark("halt_bad")
        w.append(ENC_WFI)
        w.append(ENC_JAL_BACK4)
        return w, pos

    _, pos1 = assemble({})
    m_words, pos2 = assemble(pos1)
    assert pos1 == pos2, f"Label stabilization failed: {pos1} vs {pos2}"
    return m_words, u_words


PCC_WIRE_GATE_WORDS, UMODE_PCC_WIRE_WORDS = _build_pcc_wire_gate_roms()


def words_to_bin(words: list[int]) -> bytes:
    return b"".join(struct.pack("<I", w) for w in words)


def build_isolation_flat_image(m_words: list[int], u_words: list[int]) -> bytes:
    """Build 12 KB flat physical DRAM image (0x8000_0000..0x8000_2FFF) with M-mode ROM at +0
    and untrusted U-mode adversarial attack payload at +0x2000 (0x8000_2000)."""
    m_raw = words_to_bin(m_words)
    u_raw = words_to_bin(u_words)
    assert len(m_raw) <= 0x1000, f"M-mode ROM exceeds 4 KB PMP0 window: {len(m_raw)} B"
    assert len(u_raw) <= 0x1000, f"U-mode payload exceeds 4 KB PMP2 window: {len(u_raw)} B"
    buf = bytearray(ISOLATION_IMAGE_SIZE)
    buf[0 : len(m_raw)] = m_raw
    buf[UMODE_OFFSET : UMODE_OFFSET + len(u_raw)] = u_raw
    return bytes(buf)


def build_stage3_flat_image(m_words: list[int], dom_a_words: list[int], dom_b_words: list[int]) -> bytes:
    """Build 20 KB flat DRAM image with M-mode ROM @ +0, Domain A @ +0x2000, Domain B @ +0x4000."""
    m_raw = words_to_bin(m_words)
    a_raw = words_to_bin(dom_a_words)
    b_raw = words_to_bin(dom_b_words)
    assert len(m_raw) <= 0x1000, f"Stage-3 M-mode ROM exceeds 4 KB PMP0 window: {len(m_raw)} B"
    assert len(a_raw) <= 0x1000, f"Domain A payload exceeds 4 KB PMP2 window: {len(a_raw)} B"
    assert len(b_raw) <= 0x1000, f"Domain B payload exceeds 4 KB PMP4 window: {len(b_raw)} B"
    buf = bytearray(STAGE3_IMAGE_SIZE)
    buf[0 : len(m_raw)] = m_raw
    buf[UMODE_OFFSET : UMODE_OFFSET + len(a_raw)] = a_raw
    buf[DOMB_OFFSET : DOMB_OFFSET + len(b_raw)] = b_raw
    return bytes(buf)


def wrap_elf64_riscv(code: bytes, entry: int = RESET_PC, flags: int = 5, memsz: int | None = None) -> bytes:
    """Minimal static ELF64 little-endian RISC-V image with 1 PT_LOAD segment at 0x80000000."""
    ehdr_size = 64
    phdr_size = 56
    code_off = 0x1000
    seg_memsz = len(code) if memsz is None else max(len(code), memsz)
    e_ident = b"\x7fELF\x02\x01\x01" + b"\x00" * 9
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        e_ident,
        2,          # ET_EXEC
        243,        # EM_RISCV
        1,          # EV_CURRENT
        entry,      # e_entry
        ehdr_size,  # e_phoff
        0,          # e_shoff
        0x00000005, # EF_RISCV_RVC | EF_RISCV_FLOAT_ABI_DOUBLE
        ehdr_size,
        phdr_size,
        1,          # e_phnum
        0, 0, 0,
    )
    phdr = struct.pack(
        "<IIQQQQQQ",
        1,          # PT_LOAD
        flags,      # PF_R | PF_X (5) or PF_R | PF_W | PF_X (7)
        code_off,   # p_offset
        entry,      # p_vaddr
        entry,      # p_paddr
        len(code),  # p_filesz
        seg_memsz,  # p_memsz
        0x1000,     # p_align
    )
    pad = b"\x00" * (code_off - len(ehdr) - len(phdr))
    return ehdr + phdr + pad + code


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent.parent
    out = root / "build"
    out.mkdir(parents=True, exist_ok=True)
    for name, words in (("boot_baseline", BASELINE_WORDS), ("boot_superopt", SUPEROPT_WORDS)):
        raw = words_to_bin(words)
        (out / f"{name}.bin").write_bytes(raw)
        (out / f"{name}.elf").write_bytes(wrap_elf64_riscv(raw))
        print(f"Wrote {name}.bin ({len(raw)} B, {len(words)} insns) + {name}.elf")
    for name, words in (
        ("boot_isolation", ISOLATION_BASELINE_WORDS),
        ("boot_isolation_superopt", ISOLATION_SUPEROPT_WORDS),
    ):
        raw = build_isolation_flat_image(words, UMODE_ATTACK_WORDS)
        (out / f"{name}.bin").write_bytes(raw)
        (out / f"{name}.elf").write_bytes(wrap_elf64_riscv(raw, flags=7, memsz=0x4000))
        print(
            f"Wrote {name}.bin ({len(raw)} B flat image; {len(words)} M-mode insns / {len(words) * 4} B "
            f"+ {len(UMODE_ATTACK_WORDS)} U-mode insns @ +0x{UMODE_OFFSET:x}) + {name}.elf"
        )
    for name, words in (
        ("boot_microkernel", MICROKERNEL_BASELINE_WORDS),
        ("boot_microkernel_superopt", MICROKERNEL_SUPEROPT_WORDS),
    ):
        raw = build_isolation_flat_image(words, UMODE_MICROKERNEL_WORDS)
        (out / f"{name}.bin").write_bytes(raw)
        (out / f"{name}.elf").write_bytes(wrap_elf64_riscv(raw, flags=7, memsz=0x4000))
        print(
            f"Wrote {name}.bin ({len(raw)} B flat image; {len(words)} M-mode insns / {len(words) * 4} B "
            f"+ {len(UMODE_MICROKERNEL_WORDS)} U-mode insns @ +0x{UMODE_OFFSET:x}) + {name}.elf"
        )
    for name, words in (
        ("boot_stage3", STAGE3_BASELINE_WORDS),
        ("boot_stage3_superopt", STAGE3_SUPEROPT_WORDS),
    ):
        raw = build_stage3_flat_image(words, DOMA_STAGE3_WORDS, DOMB_STAGE3_WORDS)
        (out / f"{name}.bin").write_bytes(raw)
        (out / f"{name}.elf").write_bytes(wrap_elf64_riscv(raw, flags=7, memsz=0x10000))
        print(
            f"Wrote {name}.bin ({len(raw)} B flat image; {len(words)} M-mode insns / {len(words) * 4} B "
            f"+ {len(DOMA_STAGE3_WORDS)} DomA @ +0x{UMODE_OFFSET:x} + {len(DOMB_STAGE3_WORDS)} DomB @ +0x{DOMB_OFFSET:x}) + {name}.elf"
        )
    # Verified ROM #9: PP-0260 Two-Speed PCC Binary Wire Reference Monitor
    pcc_raw = build_isolation_flat_image(PCC_WIRE_GATE_WORDS, UMODE_PCC_WIRE_WORDS)
    (out / "boot_pcc_wire_gate.bin").write_bytes(pcc_raw)
    (out / "boot_pcc_wire_gate.elf").write_bytes(wrap_elf64_riscv(pcc_raw, flags=7, memsz=0x4000))
    print(
        f"Wrote boot_pcc_wire_gate.bin ({len(pcc_raw)} B flat image; {len(PCC_WIRE_GATE_WORDS)} M-mode insns / {len(PCC_WIRE_GATE_WORDS) * 4} B "
        f"+ {len(UMODE_PCC_WIRE_WORDS)} U-mode insns @ +0x{UMODE_OFFSET:x}) + boot_pcc_wire_gate.elf"
    )
    manifest = {
        "reset_pc": hex(RESET_PC),
        "uart0_base": "0x10000000",
        "baseline": {
            "insns": len(BASELINE_WORDS),
            "bytes": len(BASELINE_WORDS) * 4,
            "cycles_to_wfi": 16,
            "words": [f"0x{w:08x}" for w in BASELINE_WORDS],
        },
        "superopt": {
            "insns": len(SUPEROPT_WORDS),
            "bytes": len(SUPEROPT_WORDS) * 4,
            "cycles_to_wfi": 11,
            "words": [f"0x{w:08x}" for w in SUPEROPT_WORDS],
        },
        "isolation": {
            "insns": len(ISOLATION_BASELINE_WORDS),
            "bytes": len(ISOLATION_BASELINE_WORDS) * 4,
            "cycles_to_wfi": 59,
            "words": [f"0x{w:08x}" for w in ISOLATION_BASELINE_WORDS],
            "umode_offset": hex(UMODE_OFFSET),
            "umode_words": [f"0x{w:08x}" for w in UMODE_ATTACK_WORDS],
            "expected_uart": "PMP_OK\n",
            "expected_mcause": 5,
            "expected_mtval": "0x80001000",
        },
        "isolation_superopt": {
            "insns": len(ISOLATION_SUPEROPT_WORDS),
            "bytes": len(ISOLATION_SUPEROPT_WORDS) * 4,
            "cycles_to_wfi": 45,
            "words": [f"0x{w:08x}" for w in ISOLATION_SUPEROPT_WORDS],
            "umode_offset": hex(UMODE_OFFSET),
            "umode_words": [f"0x{w:08x}" for w in UMODE_ATTACK_WORDS],
            "expected_uart": "PMP_OK\n",
            "expected_mcause": 5,
            "expected_mtval": "0x80001000",
        },
        "microkernel": {
            "insns": len(MICROKERNEL_BASELINE_WORDS),
            "bytes": len(MICROKERNEL_BASELINE_WORDS) * 4,
            "cycles_to_wfi": 157,
            "words": [f"0x{w:08x}" for w in MICROKERNEL_BASELINE_WORDS],
            "umode_offset": hex(UMODE_OFFSET),
            "umode_words": [f"0x{w:08x}" for w in UMODE_MICROKERNEL_WORDS],
            "expected_uart": "SYS_OK\n",
            "expected_mcause": 5,
            "expected_mtval": "0x80001000",
        },
        "microkernel_superopt": {
            "insns": len(MICROKERNEL_SUPEROPT_WORDS),
            "bytes": len(MICROKERNEL_SUPEROPT_WORDS) * 4,
            "cycles_to_wfi": 131,
            "words": [f"0x{w:08x}" for w in MICROKERNEL_SUPEROPT_WORDS],
            "umode_offset": hex(UMODE_OFFSET),
            "umode_words": [f"0x{w:08x}" for w in UMODE_MICROKERNEL_WORDS],
            "expected_uart": "SYS_OK\n",
            "expected_mcause": 5,
            "expected_mtval": "0x80001000",
        },
        "stage3_baseline": {
            "insns": len(STAGE3_BASELINE_WORDS),
            "bytes": len(STAGE3_BASELINE_WORDS) * 4,
            "cycles_to_wfi": 353,
            "words": [f"0x{w:08x}" for w in STAGE3_BASELINE_WORDS],
            "umode_offset": hex(UMODE_OFFSET),
            "umode_words": [f"0x{w:08x}" for w in DOMA_STAGE3_WORDS],
            "domain_b_offset": hex(DOMB_OFFSET),
            "domain_b_words": [f"0x{w:08x}" for w in DOMB_STAGE3_WORDS],
            "expected_uart": "IPC_MAC_REJ_MMU_OK\n",
            "expected_mcause": 5,
            "expected_mtval": "0x00001000",
            "expected_mmu_walks": 23,
        },
        "stage3_superopt": {
            "insns": len(STAGE3_SUPEROPT_WORDS),
            "bytes": len(STAGE3_SUPEROPT_WORDS) * 4,
            "cycles_to_wfi": 330,
            "words": [f"0x{w:08x}" for w in STAGE3_SUPEROPT_WORDS],
            "umode_offset": hex(UMODE_OFFSET),
            "umode_words": [f"0x{w:08x}" for w in DOMA_STAGE3_WORDS],
            "domain_b_offset": hex(DOMB_OFFSET),
            "domain_b_words": [f"0x{w:08x}" for w in DOMB_STAGE3_WORDS],
            "expected_uart": "IPC_MAC_REJ_MMU_OK\n",
            "expected_mcause": 5,
            "expected_mtval": "0x00001000",
            "expected_mmu_walks": 23,
        },
        "pcc_wire_gate": {
            "insns": len(PCC_WIRE_GATE_WORDS),
            "bytes": len(PCC_WIRE_GATE_WORDS) * 4,
            "cycles_to_wfi": 203,
            "words": [f"0x{w:08x}" for w in PCC_WIRE_GATE_WORDS],
            "umode_offset": hex(UMODE_OFFSET),
            "umode_words": [f"0x{w:08x}" for w in UMODE_PCC_WIRE_WORDS],
            "expected_uart": "PCC_REJ_GATE_OK\n",
            "expected_mcause": 8,
            "expected_pmpcfg0": "0x000000009b9d1818",
        },
    }
    (out / "roms.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
