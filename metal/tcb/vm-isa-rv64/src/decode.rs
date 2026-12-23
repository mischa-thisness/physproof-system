//! Clean-room 32-bit RV64IM + Zicsr + Privileged instruction decoder (`#![no_std]`).
//!
//! Pure decoding only; instruction assembly/encoding lives outside `metal/tcb/` in
//! `metal/synth/vm-rv64-emu/src/encode.rs`.

use core::fmt;

/// Standard RISC-V ABI register indices (`x0..x31`).
pub mod reg {
    pub const ZERO: u8 = 0;
    pub const RA: u8 = 1;
    pub const SP: u8 = 2;
    pub const GP: u8 = 3;
    pub const TP: u8 = 4;
    pub const T0: u8 = 5;
    pub const T1: u8 = 6;
    pub const T2: u8 = 7;
    pub const S0: u8 = 8;
    pub const S1: u8 = 9;
    pub const A0: u8 = 10;
    pub const A1: u8 = 11;
    pub const A2: u8 = 12;
    pub const A3: u8 = 13;
    pub const A4: u8 = 14;
    pub const A5: u8 = 15;
    pub const A6: u8 = 16;
    pub const A7: u8 = 17;
    pub const S2: u8 = 18;
    pub const S3: u8 = 19;
    pub const S4: u8 = 20;
    pub const S5: u8 = 21;
    pub const S6: u8 = 22;
    pub const S7: u8 = 23;
    pub const S8: u8 = 24;
    pub const S9: u8 = 25;
    pub const S10: u8 = 26;
    pub const S11: u8 = 27;
    pub const T3: u8 = 28;
    pub const T4: u8 = 29;
    pub const T5: u8 = 30;
    pub const T6: u8 = 31;
}

/// Standard RISC-V Machine-mode and PMP CSR addresses.
pub mod csr {
    pub const MSTATUS: u16 = 0x300;
    pub const MIE: u16 = 0x304;
    pub const MTVEC: u16 = 0x305;
    pub const MSCRATCH: u16 = 0x340;
    pub const MEPC: u16 = 0x341;
    pub const MCAUSE: u16 = 0x342;
    pub const MTVAL: u16 = 0x343;
    pub const MIP: u16 = 0x344;
    pub const PMPCFG0: u16 = 0x3A0;
    pub const PMPADDR0: u16 = 0x3B0;
    pub const PMPADDR1: u16 = 0x3B1;
    pub const PMPADDR2: u16 = 0x3B2;
    pub const PMPADDR3: u16 = 0x3B3;
    pub const PMPADDR4: u16 = 0x3B4;
    pub const PMPADDR5: u16 = 0x3B5;
    pub const PMPADDR6: u16 = 0x3B6;
    pub const PMPADDR7: u16 = 0x3B7;
    pub const MCYCLE: u16 = 0xB00;
    pub const SATP: u16 = 0x180;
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

/// Decode a single 32-bit little-endian RV64IM instruction word.
pub const fn decode(word: u32) -> Result<Instruction, DecodeError> {
    if (word & 0b11) != 0b11 {
        return Err(DecodeError::CompressedNotSupported(word));
    }
    let opcode = word & 0x7F;
    let rd = ((word >> 7) & 0x1F) as u8;
    let funct3 = (word >> 12) & 0x7;
    let rs1 = ((word >> 15) & 0x1F) as u8;
    let rs2 = ((word >> 20) & 0x1F) as u8;
    let funct7 = (word >> 25) & 0x7F;

    match opcode {
        OP_LUI => Ok(Instruction::Lui { rd, imm: (word & 0xFFFF_F000) as i32 }),
        OP_AUIPC => Ok(Instruction::Auipc { rd, imm: (word & 0xFFFF_F000) as i32 }),
        OP_JAL => {
            let raw = (((word >> 31) & 1) << 20)
                | (((word >> 12) & 0xFF) << 12)
                | (((word >> 20) & 1) << 11)
                | (((word >> 21) & 0x3FF) << 1);
            Ok(Instruction::Jal { rd, imm: ((raw as i32) << 11) >> 11 })
        }
        OP_JALR if funct3 == 0 => Ok(Instruction::Jalr { rd, rs1, imm: (word as i32) >> 20 }),
        OP_JALR => Err(DecodeError::InvalidEncoding(word)),
        OP_BRANCH => {
            let raw = (((word >> 31) & 1) << 12)
                | (((word >> 7) & 1) << 11)
                | (((word >> 25) & 0x3F) << 5)
                | (((word >> 8) & 0x0F) << 1);
            let imm = ((raw as i32) << 19) >> 19;
            match funct3 {
                0b000 => Ok(Instruction::Beq { rs1, rs2, imm }),
                0b001 => Ok(Instruction::Bne { rs1, rs2, imm }),
                0b100 => Ok(Instruction::Blt { rs1, rs2, imm }),
                0b101 => Ok(Instruction::Bge { rs1, rs2, imm }),
                0b110 => Ok(Instruction::Bltu { rs1, rs2, imm }),
                0b111 => Ok(Instruction::Bgeu { rs1, rs2, imm }),
                _ => Err(DecodeError::InvalidEncoding(word)),
            }
        }
        OP_LOAD => {
            let imm = (word as i32) >> 20;
            match funct3 {
                0b000 => Ok(Instruction::Lb { rd, rs1, imm }),
                0b001 => Ok(Instruction::Lh { rd, rs1, imm }),
                0b010 => Ok(Instruction::Lw { rd, rs1, imm }),
                0b011 => Ok(Instruction::Ld { rd, rs1, imm }),
                0b100 => Ok(Instruction::Lbu { rd, rs1, imm }),
                0b101 => Ok(Instruction::Lhu { rd, rs1, imm }),
                0b110 => Ok(Instruction::Lwu { rd, rs1, imm }),
                _ => Err(DecodeError::InvalidEncoding(word)),
            }
        }
        OP_STORE => {
            let raw = ((word >> 25) << 5) | ((word >> 7) & 0x1F);
            let imm = ((raw as i32) << 20) >> 20;
            match funct3 {
                0b000 => Ok(Instruction::Sb { rs1, rs2, imm }),
                0b001 => Ok(Instruction::Sh { rs1, rs2, imm }),
                0b010 => Ok(Instruction::Sw { rs1, rs2, imm }),
                0b011 => Ok(Instruction::Sd { rs1, rs2, imm }),
                _ => Err(DecodeError::InvalidEncoding(word)),
            }
        }
        OP_IMM => {
            let imm = (word as i32) >> 20;
            let shamt = ((word >> 20) & 0x3F) as u8;
            let funct6 = (word >> 26) & 0x3F;
            match funct3 {
                0b000 => Ok(Instruction::Addi { rd, rs1, imm }),
                0b010 => Ok(Instruction::Slti { rd, rs1, imm }),
                0b011 => Ok(Instruction::Sltiu { rd, rs1, imm }),
                0b100 => Ok(Instruction::Xori { rd, rs1, imm }),
                0b110 => Ok(Instruction::Ori { rd, rs1, imm }),
                0b111 => Ok(Instruction::Andi { rd, rs1, imm }),
                0b001 if funct6 == 0b00_0000 => Ok(Instruction::Slli { rd, rs1, shamt }),
                0b101 if funct6 == 0b00_0000 => Ok(Instruction::Srli { rd, rs1, shamt }),
                0b101 if funct6 == 0b01_0000 => Ok(Instruction::Srai { rd, rs1, shamt }),
                _ => Err(DecodeError::InvalidEncoding(word)),
            }
        }
        OP_OP => match (funct7, funct3) {
            (0b000_0000, 0b000) => Ok(Instruction::Add { rd, rs1, rs2 }),
            (0b010_0000, 0b000) => Ok(Instruction::Sub { rd, rs1, rs2 }),
            (0b000_0000, 0b001) => Ok(Instruction::Sll { rd, rs1, rs2 }),
            (0b000_0000, 0b010) => Ok(Instruction::Slt { rd, rs1, rs2 }),
            (0b000_0000, 0b011) => Ok(Instruction::Sltu { rd, rs1, rs2 }),
            (0b000_0000, 0b100) => Ok(Instruction::Xor { rd, rs1, rs2 }),
            (0b000_0000, 0b101) => Ok(Instruction::Srl { rd, rs1, rs2 }),
            (0b010_0000, 0b101) => Ok(Instruction::Sra { rd, rs1, rs2 }),
            (0b000_0000, 0b110) => Ok(Instruction::Or { rd, rs1, rs2 }),
            (0b000_0000, 0b111) => Ok(Instruction::And { rd, rs1, rs2 }),
            (0b000_0001, 0b000) => Ok(Instruction::Mul { rd, rs1, rs2 }),
            (0b000_0001, 0b011) => Ok(Instruction::Mulhu { rd, rs1, rs2 }),
            _ => Err(DecodeError::InvalidEncoding(word)),
        },
        OP_IMM_32 if funct3 == 0b000 => Ok(Instruction::Addiw { rd, rs1, imm: (word as i32) >> 20 }),
        OP_IMM_32 => Err(DecodeError::InvalidEncoding(word)),
        OP_OP_32 if funct7 == 0b000_0000 && funct3 == 0b000 => Ok(Instruction::Addw { rd, rs1, rs2 }),
        OP_OP_32 => Err(DecodeError::InvalidEncoding(word)),
        OP_MISC_MEM => match funct3 {
            0b000 => Ok(Instruction::Fence),
            0b001 => Ok(Instruction::FenceI),
            _ => Err(DecodeError::InvalidEncoding(word)),
        },
        OP_SYSTEM => {
            let csr = ((word >> 20) & 0xFFF) as u16;
            match funct3 {
                0b000 => match word {
                    0x0000_0073 => Ok(Instruction::Ecall),
                    0x0010_0073 => Ok(Instruction::Ebreak),
                    0x3020_0073 => Ok(Instruction::Mret),
                    0x1050_0073 => Ok(Instruction::Wfi),
                    _ => Err(DecodeError::InvalidEncoding(word)),
                },
                0b001 => Ok(Instruction::Csrrw { rd, rs1, csr }),
                0b010 => Ok(Instruction::Csrrs { rd, rs1, csr }),
                0b011 => Ok(Instruction::Csrrc { rd, rs1, csr }),
                0b101 => Ok(Instruction::Csrrwi { rd, zimm: rs1, csr }),
                _ => Err(DecodeError::InvalidEncoding(word)),
            }
        }
        _ => Err(DecodeError::UnsupportedOpcode { word, opcode: opcode as u8 }),
    }
}
