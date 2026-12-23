//! Clean-room 32-bit RV64IM + Zicsr + Privileged instruction decoder (`#![no_std]`).
//!
//! Pure decoding only; instruction assembly/encoding lives outside `metal/tcb/` in
//! `metal/synth/vm-rv64-emu/src/encode.rs`.

use core::fmt;

macro_rules! pub_consts {
    ($ty:ty: $($name:ident = $val:expr),* $(,)?) => { $(pub const $name: $ty = $val;)* };
}

/// Standard RISC-V ABI register indices (`x0..x31`).
pub mod reg {
    pub_consts!(u8:
        ZERO = 0, RA = 1, SP = 2, GP = 3, TP = 4, T0 = 5, T1 = 6, T2 = 7,
        S0 = 8, S1 = 9, A0 = 10, A1 = 11, A2 = 12, A3 = 13, A4 = 14, A5 = 15,
        A6 = 16, A7 = 17, S2 = 18, S3 = 19, S4 = 20, S5 = 21, S6 = 22, S7 = 23,
        S8 = 24, S9 = 25, S10 = 26, S11 = 27, T3 = 28, T4 = 29, T5 = 30, T6 = 31,
    );
}

/// Standard RISC-V Machine-mode and PMP CSR addresses.
pub mod csr {
    pub_consts!(u16:
        MSTATUS = 0x300, MIE = 0x304, MTVEC = 0x305, MSCRATCH = 0x340,
        MEPC = 0x341, MCAUSE = 0x342, MTVAL = 0x343, MIP = 0x344,
        PMPCFG0 = 0x3A0, PMPADDR0 = 0x3B0, PMPADDR1 = 0x3B1, PMPADDR2 = 0x3B2,
        PMPADDR3 = 0x3B3, PMPADDR4 = 0x3B4, PMPADDR5 = 0x3B5, PMPADDR6 = 0x3B6,
        PMPADDR7 = 0x3B7, MCYCLE = 0xB00, SATP = 0x180,
    );
}

const OP_LOAD: u32 = 0b000_0011;
const OP_MISC_MEM: u32 = 0b000_1111;
const OP_IMM: u32 = 0b001_0011;
const OP_AUIPC: u32 = 0b001_0111;
const OP_IMM_32: u32 = 0b001_1011;
const OP_STORE: u32 = 0b010_0011;
const OP_OP: u32 = 0b011_0011;
const OP_LUI: u32 = 0b011_0111;
const OP_OP_32: u32 = 0b011_1011;
const OP_BRANCH: u32 = 0b110_0011;
const OP_JALR: u32 = 0b110_0111;
const OP_JAL: u32 = 0b110_1111;
const OP_SYSTEM: u32 = 0b111_0011;

/// Decoded 32-bit RV64IM / Zicsr / Privileged instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instruction {
    Lui { rd: u8, imm: i32 },
    Auipc { rd: u8, imm: i32 },
    Jal { rd: u8, imm: i32 },
    Jalr { rd: u8, rs1: u8, imm: i32 },
    Beq { rs1: u8, rs2: u8, imm: i32 },
    Bne { rs1: u8, rs2: u8, imm: i32 },
    Blt { rs1: u8, rs2: u8, imm: i32 },
    Bge { rs1: u8, rs2: u8, imm: i32 },
    Bltu { rs1: u8, rs2: u8, imm: i32 },
    Bgeu { rs1: u8, rs2: u8, imm: i32 },
    Lb { rd: u8, rs1: u8, imm: i32 },
    Lh { rd: u8, rs1: u8, imm: i32 },
    Lw { rd: u8, rs1: u8, imm: i32 },
    Ld { rd: u8, rs1: u8, imm: i32 },
    Lbu { rd: u8, rs1: u8, imm: i32 },
    Lhu { rd: u8, rs1: u8, imm: i32 },
    Lwu { rd: u8, rs1: u8, imm: i32 },
    Sb { rs1: u8, rs2: u8, imm: i32 },
    Sh { rs1: u8, rs2: u8, imm: i32 },
    Sw { rs1: u8, rs2: u8, imm: i32 },
    Sd { rs1: u8, rs2: u8, imm: i32 },
    Addi { rd: u8, rs1: u8, imm: i32 },
    Slti { rd: u8, rs1: u8, imm: i32 },
    Sltiu { rd: u8, rs1: u8, imm: i32 },
    Xori { rd: u8, rs1: u8, imm: i32 },
    Ori { rd: u8, rs1: u8, imm: i32 },
    Andi { rd: u8, rs1: u8, imm: i32 },
    Slli { rd: u8, rs1: u8, shamt: u8 },
    Srli { rd: u8, rs1: u8, shamt: u8 },
    Srai { rd: u8, rs1: u8, shamt: u8 },
    Add { rd: u8, rs1: u8, rs2: u8 },
    Sub { rd: u8, rs1: u8, rs2: u8 },
    Sll { rd: u8, rs1: u8, rs2: u8 },
    Slt { rd: u8, rs1: u8, rs2: u8 },
    Sltu { rd: u8, rs1: u8, rs2: u8 },
    Xor { rd: u8, rs1: u8, rs2: u8 },
    Srl { rd: u8, rs1: u8, rs2: u8 },
    Sra { rd: u8, rs1: u8, rs2: u8 },
    Or { rd: u8, rs1: u8, rs2: u8 },
    And { rd: u8, rs1: u8, rs2: u8 },
    Mul { rd: u8, rs1: u8, rs2: u8 },
    Mulhu { rd: u8, rs1: u8, rs2: u8 },
    Addiw { rd: u8, rs1: u8, imm: i32 },
    Addw { rd: u8, rs1: u8, rs2: u8 },
    Fence,
    FenceI,
    Csrrw { rd: u8, rs1: u8, csr: u16 },
    Csrrs { rd: u8, rs1: u8, csr: u16 },
    Csrrc { rd: u8, rs1: u8, csr: u16 },
    Csrrwi { rd: u8, zimm: u8, csr: u16 },
    Ecall,
    Ebreak,
    Mret,
    Wfi,
}

/// Errors produced when decoding an invalid or unsupported 32-bit instruction word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    CompressedNotSupported(u32),
    UnsupportedOpcode { word: u32, opcode: u8 },
    InvalidEncoding(u32),
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CompressedNotSupported(w) => write!(f, "compressed RVC not permitted: 0x{w:08x}"),
            Self::UnsupportedOpcode { word, opcode } => write!(f, "unsupported opcode 0x{opcode:02x} in 0x{word:08x}"),
            Self::InvalidEncoding(w) => write!(f, "invalid RV64IM encoding: 0x{w:08x}"),
        }
    }
}

impl core::error::Error for DecodeError {}

#[inline]
const fn imm_j(w: u32) -> i32 {
    let raw = (((w >> 31) & 1) << 20) | (((w >> 12) & 0xFF) << 12) | (((w >> 20) & 1) << 11) | (((w >> 21) & 0x3FF) << 1);
    ((raw as i32) << 11) >> 11
}

#[inline]
const fn imm_b(w: u32) -> i32 {
    let raw = (((w >> 31) & 1) << 12) | (((w >> 7) & 1) << 11) | (((w >> 25) & 0x3F) << 5) | (((w >> 8) & 0x0F) << 1);
    ((raw as i32) << 19) >> 19
}

#[inline]
const fn imm_s(w: u32) -> i32 {
    (((((w >> 25) << 5) | ((w >> 7) & 0x1F)) as i32) << 20) >> 20
}

/// Decode a single 32-bit little-endian RV64IM instruction word.
pub const fn decode(word: u32) -> Result<Instruction, DecodeError> {
    if (word & 0b11) != 0b11 {
        return Err(DecodeError::CompressedNotSupported(word));
    }
    let (opcode, rd, f3) = (word & 0x7F, ((word >> 7) & 0x1F) as u8, (word >> 12) & 0x7);
    let (rs1, rs2, f7) = (((word >> 15) & 0x1F) as u8, ((word >> 20) & 0x1F) as u8, (word >> 25) & 0x7F);
    let (imm_i, shamt, f6) = ((word as i32) >> 20, ((word >> 20) & 0x3F) as u8, (word >> 26) & 0x3F);

    let insn = match opcode {
        OP_LUI => Instruction::Lui { rd, imm: (word & 0xFFFF_F000) as i32 },
        OP_AUIPC => Instruction::Auipc { rd, imm: (word & 0xFFFF_F000) as i32 },
        OP_JAL => Instruction::Jal { rd, imm: imm_j(word) },
        OP_JALR if f3 == 0 => Instruction::Jalr { rd, rs1, imm: imm_i },
        OP_BRANCH => match f3 {
            0 => Instruction::Beq { rs1, rs2, imm: imm_b(word) },
            1 => Instruction::Bne { rs1, rs2, imm: imm_b(word) },
            4 => Instruction::Blt { rs1, rs2, imm: imm_b(word) },
            5 => Instruction::Bge { rs1, rs2, imm: imm_b(word) },
            6 => Instruction::Bltu { rs1, rs2, imm: imm_b(word) },
            7 => Instruction::Bgeu { rs1, rs2, imm: imm_b(word) },
            _ => return Err(DecodeError::InvalidEncoding(word)),
        },
        OP_LOAD => match f3 {
            0 => Instruction::Lb { rd, rs1, imm: imm_i },
            1 => Instruction::Lh { rd, rs1, imm: imm_i },
            2 => Instruction::Lw { rd, rs1, imm: imm_i },
            3 => Instruction::Ld { rd, rs1, imm: imm_i },
            4 => Instruction::Lbu { rd, rs1, imm: imm_i },
            5 => Instruction::Lhu { rd, rs1, imm: imm_i },
            6 => Instruction::Lwu { rd, rs1, imm: imm_i },
            _ => return Err(DecodeError::InvalidEncoding(word)),
        },
        OP_STORE => match f3 {
            0 => Instruction::Sb { rs1, rs2, imm: imm_s(word) },
            1 => Instruction::Sh { rs1, rs2, imm: imm_s(word) },
            2 => Instruction::Sw { rs1, rs2, imm: imm_s(word) },
            3 => Instruction::Sd { rs1, rs2, imm: imm_s(word) },
            _ => return Err(DecodeError::InvalidEncoding(word)),
        },
        OP_IMM => match (f3, f6) {
            (0, _) => Instruction::Addi { rd, rs1, imm: imm_i },
            (2, _) => Instruction::Slti { rd, rs1, imm: imm_i },
            (3, _) => Instruction::Sltiu { rd, rs1, imm: imm_i },
            (4, _) => Instruction::Xori { rd, rs1, imm: imm_i },
            (6, _) => Instruction::Ori { rd, rs1, imm: imm_i },
            (7, _) => Instruction::Andi { rd, rs1, imm: imm_i },
            (1, 0b00_0000) => Instruction::Slli { rd, rs1, shamt },
            (5, 0b00_0000) => Instruction::Srli { rd, rs1, shamt },
            (5, 0b01_0000) => Instruction::Srai { rd, rs1, shamt },
            _ => return Err(DecodeError::InvalidEncoding(word)),
        },
        OP_OP => match (f7, f3) {
            (0x00, 0) => Instruction::Add { rd, rs1, rs2 },
            (0x20, 0) => Instruction::Sub { rd, rs1, rs2 },
            (0x00, 1) => Instruction::Sll { rd, rs1, rs2 },
            (0x00, 2) => Instruction::Slt { rd, rs1, rs2 },
            (0x00, 3) => Instruction::Sltu { rd, rs1, rs2 },
            (0x00, 4) => Instruction::Xor { rd, rs1, rs2 },
            (0x00, 5) => Instruction::Srl { rd, rs1, rs2 },
            (0x20, 5) => Instruction::Sra { rd, rs1, rs2 },
            (0x00, 6) => Instruction::Or { rd, rs1, rs2 },
            (0x00, 7) => Instruction::And { rd, rs1, rs2 },
            (0x01, 0) => Instruction::Mul { rd, rs1, rs2 },
            (0x01, 3) => Instruction::Mulhu { rd, rs1, rs2 },
            _ => return Err(DecodeError::InvalidEncoding(word)),
        },
        OP_IMM_32 if f3 == 0 => Instruction::Addiw { rd, rs1, imm: imm_i },
        OP_OP_32 if f7 == 0 && f3 == 0 => Instruction::Addw { rd, rs1, rs2 },
        OP_MISC_MEM => match f3 {
            0 => Instruction::Fence,
            1 => Instruction::FenceI,
            _ => return Err(DecodeError::InvalidEncoding(word)),
        },
        OP_SYSTEM => {
            let csr = ((word >> 20) & 0xFFF) as u16;
            match (f3, word) {
                (0, 0x0000_0073) => Instruction::Ecall,
                (0, 0x0010_0073) => Instruction::Ebreak,
                (0, 0x3020_0073) => Instruction::Mret,
                (0, 0x1050_0073) => Instruction::Wfi,
                (1, _) => Instruction::Csrrw { rd, rs1, csr },
                (2, _) => Instruction::Csrrs { rd, rs1, csr },
                (3, _) => Instruction::Csrrc { rd, rs1, csr },
                (5, _) => Instruction::Csrrwi { rd, zimm: rs1, csr },
                _ => return Err(DecodeError::InvalidEncoding(word)),
            }
        }
        OP_JALR | OP_IMM_32 | OP_OP_32 => return Err(DecodeError::InvalidEncoding(word)),
        _ => return Err(DecodeError::UnsupportedOpcode { word, opcode: opcode as u8 }),
    };
    Ok(insn)
}
