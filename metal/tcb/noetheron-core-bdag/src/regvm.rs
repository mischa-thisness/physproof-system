//! Deterministic fuel-bounded `#![no_std]` RegVM evaluator for finite `CIC_0`
//! arithmetic, bit-vector, and Wegman-Carter `P61` kernel decision witnesses.
//! Zero floats, zero heap allocation, fixed 16-register `u64` file.

use crate::wire::{BdagError, Cursor};

pub const REGVM_INSN_BYTES: usize = 12;
pub const MAX_REGVM_STEPS: usize = 65_536;

pub const RV_HALT: u8 = 0x00;
pub const RV_LOAD_IMM: u8 = 0x01;
pub const RV_MOV: u8 = 0x02;
pub const RV_ADD: u8 = 0x03;
pub const RV_SUB: u8 = 0x04;
pub const RV_MUL: u8 = 0x05;
pub const RV_MOD: u8 = 0x06;
pub const RV_AND: u8 = 0x07;
pub const RV_OR: u8 = 0x08;
pub const RV_XOR: u8 = 0x09;
pub const RV_SHL: u8 = 0x0A;
pub const RV_SHR: u8 = 0x0B;
pub const RV_CMP_EQ: u8 = 0x0C;
pub const RV_CMP_LT: u8 = 0x0D;
pub const RV_ASSERT_EQ: u8 = 0x0E;
pub const RV_MUL_MOD_P61: u8 = 0x0F;

pub const P61_MODULUS: u64 = (1u64 << 61) - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegVmInsn {
    pub op: u8,
    pub dst: u8,
    pub src1: u8,
    pub src2: u8,
    pub imm: u64,
}

impl RegVmInsn {
    pub fn parse(cur: &mut Cursor<'_>) -> Result<Self, BdagError> {
        let op = cur.read_u8()?;
        let dst = cur.read_u8()?;
        let src1 = cur.read_u8()?;
        let src2 = cur.read_u8()?;
        let imm = cur.read_u64_le()?;
        Ok(Self {
            op,
            dst,
            src1,
            src2,
            imm,
        })
    }
}

/// Execute a parsed slice of RegVM bytecode directly from a `PROT_READ` buffer.
/// Returns `Ok(r0)` iff execution reaches `RV_HALT` with all `RV_ASSERT_EQ` passing.
pub fn execute_regvm_bytes(bytes: &[u8], count: u32) -> Result<u64, BdagError> {
    if count == 0 {
        return Ok(0);
    }
    let expected_len = (count as usize)
        .checked_mul(REGVM_INSN_BYTES)
        .ok_or(BdagError::LimitExceeded)?;
    if bytes.len() != expected_len {
        return Err(BdagError::UnexpectedEof { offset: bytes.len() });
    }
    let mut regs = [0u64; 16];
    let mut pc: usize = 0;
    let mut steps: usize = 0;
    let n = count as usize;

    while pc < n {
        if steps >= MAX_REGVM_STEPS {
            return Err(BdagError::RegVmFailed {
                pc: pc as u32,
                code: 0xF0,
            });
        }
        steps += 1;
        let off = pc * REGVM_INSN_BYTES;
        let mut cur = Cursor::new(&bytes[off..off + REGVM_INSN_BYTES], 0);
        let insn = RegVmInsn::parse(&mut cur)?;
        let d = insn.dst as usize;
        let s1 = insn.src1 as usize;
        let s2 = insn.src2 as usize;
        if d >= 16 || s1 >= 16 || s2 >= 16 {
            return Err(BdagError::RegVmFailed {
                pc: pc as u32,
                code: 0xE1,
            });
        }

        match insn.op {
            RV_HALT => return Ok(regs[0]),
            RV_LOAD_IMM => regs[d] = insn.imm,
            RV_MOV => regs[d] = regs[s1],
            RV_ADD => regs[d] = regs[s1].wrapping_add(regs[s2]),
            RV_SUB => regs[d] = regs[s1].wrapping_sub(regs[s2]),
            RV_MUL => regs[d] = regs[s1].wrapping_mul(regs[s2]),
            RV_MOD => {
                if regs[s2] == 0 {
                    return Err(BdagError::RegVmFailed {
                        pc: pc as u32,
                        code: 0xE2,
                    });
                }
                regs[d] = regs[s1] % regs[s2];
            }
            RV_AND => regs[d] = regs[s1] & regs[s2],
            RV_OR => regs[d] = regs[s1] | regs[s2],
            RV_XOR => regs[d] = regs[s1] ^ regs[s2],
            RV_SHL => regs[d] = regs[s1].wrapping_shl((regs[s2] & 63) as u32),
            RV_SHR => regs[d] = regs[s1].wrapping_shr((regs[s2] & 63) as u32),
            RV_CMP_EQ => regs[d] = u64::from(regs[s1] == regs[s2]),
            RV_CMP_LT => regs[d] = u64::from(regs[s1] < regs[s2]),
            RV_ASSERT_EQ => {
                if regs[s1] != regs[s2] {
                    return Err(BdagError::RegVmFailed {
                        pc: pc as u32,
                        code: 0xE3,
                    });
                }
            }
            RV_MUL_MOD_P61 => {
                let prod = (regs[s1] as u128) * (regs[s2] as u128);
                regs[d] = (prod % (P61_MODULUS as u128)) as u64;
            }
            _ => {
                return Err(BdagError::RegVmFailed {
                    pc: pc as u32,
                    code: 0xFF,
                });
            }
        }
        pc += 1;
    }

    Err(BdagError::RegVmFailed {
        pc: pc as u32,
        code: 0xE4,
    })
}
