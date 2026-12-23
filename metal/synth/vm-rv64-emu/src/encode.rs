//! Clean-room 32-bit RV64IM + Zicsr + Privileged instruction encoder (host / synth only).

use core::fmt;
use vm_isa_rv64::decode::Instruction;

const OP_LOAD: u32 = 0b000_0011;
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

/// Errors produced when encoding an [`Instruction`] with out-of-range operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    InvalidRegister(u8),
    ImmediateOutOfRange(i32),
    UnalignedImmediate(i32),
    ShiftOutOfRange(u8),
    InvalidCsr(u16),
    InvalidZimm(u8),
}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidRegister(r) => write!(f, "register index out of range: x{r}"),
            Self::ImmediateOutOfRange(imm) => write!(f, "immediate out of range: {imm}"),
            Self::UnalignedImmediate(imm) => write!(f, "immediate alignment violation: {imm}"),
            Self::ShiftOutOfRange(s) => write!(f, "shift amount out of range (0..=63): {s}"),
            Self::InvalidCsr(c) => write!(f, "CSR address out of 12-bit range: 0x{c:x}"),
            Self::InvalidZimm(z) => write!(f, "CSR zimm out of 5-bit range: {z}"),
        }
    }
}

impl core::error::Error for EncodeError {}

#[inline]
const fn chk_reg(r: u8) -> Result<u32, EncodeError> {
    if r < 32 { Ok(r as u32) } else { Err(EncodeError::InvalidRegister(r)) }
}

#[inline]
const fn chk_i12(imm: i32) -> Result<u32, EncodeError> {
    if imm >= -2048 && imm <= 2047 {
        Ok((imm as u32) & 0xFFF)
    } else {
        Err(EncodeError::ImmediateOutOfRange(imm))
    }
}

#[inline]
const fn enc_u(opcode: u32, rd: u8, imm: i32) -> Result<u32, EncodeError> {
    let rd = match chk_reg(rd) { Ok(v) => v, Err(e) => return Err(e) };
    if (imm & 0xFFF) != 0 { return Err(EncodeError::UnalignedImmediate(imm)); }
    Ok(((imm as u32) & 0xFFFF_F000) | (rd << 7) | opcode)
}

#[inline]
const fn enc_i(opcode: u32, funct3: u32, rd: u8, rs1: u8, imm: i32) -> Result<u32, EncodeError> {
    let rd = match chk_reg(rd) { Ok(v) => v, Err(e) => return Err(e) };
    let rs1 = match chk_reg(rs1) { Ok(v) => v, Err(e) => return Err(e) };
    let imm_u = match chk_i12(imm) { Ok(v) => v, Err(e) => return Err(e) };
    Ok((imm_u << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode)
}

#[inline]
const fn enc_shift_i(funct6: u32, funct3: u32, rd: u8, rs1: u8, shamt: u8) -> Result<u32, EncodeError> {
    let rd = match chk_reg(rd) { Ok(v) => v, Err(e) => return Err(e) };
    let rs1 = match chk_reg(rs1) { Ok(v) => v, Err(e) => return Err(e) };
    if shamt >= 64 { return Err(EncodeError::ShiftOutOfRange(shamt)); }
    Ok((funct6 << 26) | ((shamt as u32) << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | OP_IMM)
}

#[inline]
const fn enc_r(opcode: u32, funct7: u32, funct3: u32, rd: u8, rs1: u8, rs2: u8) -> Result<u32, EncodeError> {
    let rd = match chk_reg(rd) { Ok(v) => v, Err(e) => return Err(e) };
    let rs1 = match chk_reg(rs1) { Ok(v) => v, Err(e) => return Err(e) };
    let rs2 = match chk_reg(rs2) { Ok(v) => v, Err(e) => return Err(e) };
    Ok((funct7 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode)
}

#[inline]
const fn enc_s(funct3: u32, rs1: u8, rs2: u8, imm: i32) -> Result<u32, EncodeError> {
    let rs1 = match chk_reg(rs1) { Ok(v) => v, Err(e) => return Err(e) };
    let rs2 = match chk_reg(rs2) { Ok(v) => v, Err(e) => return Err(e) };
    let u = match chk_i12(imm) { Ok(v) => v, Err(e) => return Err(e) };
    Ok((((u >> 5) & 0x7F) << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | ((u & 0x1F) << 7) | OP_STORE)
}

#[inline]
const fn enc_b(funct3: u32, rs1: u8, rs2: u8, imm: i32) -> Result<u32, EncodeError> {
    let rs1 = match chk_reg(rs1) { Ok(v) => v, Err(e) => return Err(e) };
    let rs2 = match chk_reg(rs2) { Ok(v) => v, Err(e) => return Err(e) };
    if (imm & 1) != 0 { return Err(EncodeError::UnalignedImmediate(imm)); }
    if imm < -4096 || imm > 4094 { return Err(EncodeError::ImmediateOutOfRange(imm)); }
    let u = imm as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3F;
    let b4_1 = (u >> 1) & 0x0F;
    Ok((b12 << 31) | (b10_5 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (b4_1 << 8) | (b11 << 7) | OP_BRANCH)
}

#[inline]
const fn enc_csr(funct3: u32, rd: u8, rs1_or_zimm: u8, csr: u16, is_imm: bool) -> Result<u32, EncodeError> {
    let rd = match chk_reg(rd) { Ok(v) => v, Err(e) => return Err(e) };
    if rs1_or_zimm >= 32 {
        return Err(if is_imm { EncodeError::InvalidZimm(rs1_or_zimm) } else { EncodeError::InvalidRegister(rs1_or_zimm) });
    }
    if csr > 0xFFF { return Err(EncodeError::InvalidCsr(csr)); }
    Ok(((csr as u32) << 20) | ((rs1_or_zimm as u32) << 15) | (funct3 << 12) | (rd << 7) | OP_SYSTEM)
}

/// Encode an [`Instruction`] into a canonical 32-bit RV64IM machine word.
pub const fn encode(inst: Instruction) -> Result<u32, EncodeError> {
    match inst {
        Instruction::Lui { rd, imm } => enc_u(OP_LUI, rd, imm),
        Instruction::Auipc { rd, imm } => enc_u(OP_AUIPC, rd, imm),
        Instruction::Jal { rd, imm } => {
            let rd = match chk_reg(rd) { Ok(v) => v, Err(e) => return Err(e) };
            if (imm & 1) != 0 { return Err(EncodeError::UnalignedImmediate(imm)); }
            if imm < -1_048_576 || imm > 1_048_574 { return Err(EncodeError::ImmediateOutOfRange(imm)); }
            let u = imm as u32;
            Ok((((u >> 20) & 1) << 31) | (((u >> 1) & 0x3FF) << 21) | (((u >> 11) & 1) << 20) | (((u >> 12) & 0xFF) << 12) | (rd << 7) | OP_JAL)
        }
        Instruction::Jalr { rd, rs1, imm } => enc_i(OP_JALR, 0b000, rd, rs1, imm),
        Instruction::Beq { rs1, rs2, imm } => enc_b(0b000, rs1, rs2, imm),
        Instruction::Bne { rs1, rs2, imm } => enc_b(0b001, rs1, rs2, imm),
        Instruction::Blt { rs1, rs2, imm } => enc_b(0b100, rs1, rs2, imm),
        Instruction::Bge { rs1, rs2, imm } => enc_b(0b101, rs1, rs2, imm),
        Instruction::Bltu { rs1, rs2, imm } => enc_b(0b110, rs1, rs2, imm),
        Instruction::Bgeu { rs1, rs2, imm } => enc_b(0b111, rs1, rs2, imm),
        Instruction::Lb { rd, rs1, imm } => enc_i(OP_LOAD, 0b000, rd, rs1, imm),
        Instruction::Lh { rd, rs1, imm } => enc_i(OP_LOAD, 0b001, rd, rs1, imm),
        Instruction::Lw { rd, rs1, imm } => enc_i(OP_LOAD, 0b010, rd, rs1, imm),
        Instruction::Ld { rd, rs1, imm } => enc_i(OP_LOAD, 0b011, rd, rs1, imm),
        Instruction::Lbu { rd, rs1, imm } => enc_i(OP_LOAD, 0b100, rd, rs1, imm),
        Instruction::Lhu { rd, rs1, imm } => enc_i(OP_LOAD, 0b101, rd, rs1, imm),
        Instruction::Lwu { rd, rs1, imm } => enc_i(OP_LOAD, 0b110, rd, rs1, imm),
        Instruction::Sb { rs1, rs2, imm } => enc_s(0b000, rs1, rs2, imm),
        Instruction::Sh { rs1, rs2, imm } => enc_s(0b001, rs1, rs2, imm),
        Instruction::Sw { rs1, rs2, imm } => enc_s(0b010, rs1, rs2, imm),
        Instruction::Sd { rs1, rs2, imm } => enc_s(0b011, rs1, rs2, imm),
        Instruction::Addi { rd, rs1, imm } => enc_i(OP_IMM, 0b000, rd, rs1, imm),
        Instruction::Slti { rd, rs1, imm } => enc_i(OP_IMM, 0b010, rd, rs1, imm),
        Instruction::Sltiu { rd, rs1, imm } => enc_i(OP_IMM, 0b011, rd, rs1, imm),
        Instruction::Xori { rd, rs1, imm } => enc_i(OP_IMM, 0b100, rd, rs1, imm),
        Instruction::Ori { rd, rs1, imm } => enc_i(OP_IMM, 0b110, rd, rs1, imm),
        Instruction::Andi { rd, rs1, imm } => enc_i(OP_IMM, 0b111, rd, rs1, imm),
        Instruction::Slli { rd, rs1, shamt } => enc_shift_i(0b00_0000, 0b001, rd, rs1, shamt),
        Instruction::Srli { rd, rs1, shamt } => enc_shift_i(0b00_0000, 0b101, rd, rs1, shamt),
        Instruction::Srai { rd, rs1, shamt } => enc_shift_i(0b01_0000, 0b101, rd, rs1, shamt),
        Instruction::Add { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0000, 0b000, rd, rs1, rs2),
        Instruction::Sub { rd, rs1, rs2 } => enc_r(OP_OP, 0b010_0000, 0b000, rd, rs1, rs2),
        Instruction::Sll { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0000, 0b001, rd, rs1, rs2),
        Instruction::Slt { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0000, 0b010, rd, rs1, rs2),
        Instruction::Sltu { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0000, 0b011, rd, rs1, rs2),
        Instruction::Xor { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0000, 0b100, rd, rs1, rs2),
        Instruction::Srl { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0000, 0b101, rd, rs1, rs2),
        Instruction::Sra { rd, rs1, rs2 } => enc_r(OP_OP, 0b010_0000, 0b101, rd, rs1, rs2),
        Instruction::Or { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0000, 0b110, rd, rs1, rs2),
        Instruction::And { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0000, 0b111, rd, rs1, rs2),
        Instruction::Mul { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0001, 0b000, rd, rs1, rs2),
        Instruction::Mulhu { rd, rs1, rs2 } => enc_r(OP_OP, 0b000_0001, 0b011, rd, rs1, rs2),
        Instruction::Addiw { rd, rs1, imm } => enc_i(OP_IMM_32, 0b000, rd, rs1, imm),
        Instruction::Addw { rd, rs1, rs2 } => enc_r(OP_OP_32, 0b000_0000, 0b000, rd, rs1, rs2),
        Instruction::Fence => Ok(0x0FF0_000F),
        Instruction::FenceI => Ok(0x0000_100F),
        Instruction::Csrrw { rd, rs1, csr } => enc_csr(0b001, rd, rs1, csr, false),
        Instruction::Csrrs { rd, rs1, csr } => enc_csr(0b010, rd, rs1, csr, false),
        Instruction::Csrrc { rd, rs1, csr } => enc_csr(0b011, rd, rs1, csr, false),
        Instruction::Csrrwi { rd, zimm, csr } => enc_csr(0b101, rd, zimm, csr, true),
        Instruction::Ecall => Ok(0x0000_0073),
        Instruction::Ebreak => Ok(0x0010_0073),
        Instruction::Mret => Ok(0x3020_0073),
        Instruction::Wfi => Ok(0x1050_0073),
    }
}

/// Const-evaluable wrapper around [`encode`] that panics at compile time on invalid operands.
pub const fn encode_const(inst: Instruction) -> u32 {
    match encode(inst) {
        Ok(word) => word,
        Err(_) => panic!("invalid RV64IM instruction operand in const assembly"),
    }
}
