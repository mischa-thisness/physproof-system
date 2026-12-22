//! Shape check for the 13 `ConvCert` opcodes, one linear pass.
//!
//! This does not establish that `lhs` and `rhs` are convertible. `OP_REFL`, `OP_SYM` and
//! `OP_TRANS` are checked against the steps they cite. For the congruence and reduction
//! opcodes only the constructor of the expressions is inspected: the result of a reduction
//! is not computed, and cited steps are not compared with the subterms. `OP_PI`, `OP_ETA`
//! and `OP_KLR_IOTA` are accepted for any two expressions.
//!
//! `FLAG_LEAN_COMPAT` is set when a Lean-specific rule (`OP_PI`, structure `OP_ETA`,
//! `OP_KLR_IOTA`) is used.

use crate::wire::{BdagError, Cursor, FLAG_LEAN_COMPAT};

pub const CONV_OP_BYTES: usize = 16;

pub const OP_REFL: u8 = 0x00;
pub const OP_SYM: u8 = 0x01;
pub const OP_TRANS: u8 = 0x02;
pub const OP_CONGR_APP: u8 = 0x03;
pub const OP_CONGR_LAM: u8 = 0x04;
pub const OP_CONGR_FORALL: u8 = 0x05;
pub const OP_BETA: u8 = 0x06;
pub const OP_ZETA: u8 = 0x07;
pub const OP_DELTA: u8 = 0x08;
pub const OP_IOTA: u8 = 0x09;
pub const OP_PI: u8 = 0x0A;
pub const OP_ETA: u8 = 0x0B;
pub const OP_KLR_IOTA: u8 = 0x0C;

/// Bit 0 in `ConvOp.flags` marks structure/unit eta (`OP_ETA`), which taints `FLAG_LEAN_COMPAT`.
pub const CONV_FLAG_STRUCT_ETA: u8 = 1 << 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConvOp {
    pub op: u8,
    pub flags: u8,
    pub aux: u16,
    pub lhs: u32,
    pub rhs: u32,
    pub witness: u32,
}

impl ConvOp {
    pub fn parse(cur: &mut Cursor<'_>) -> Result<Self, BdagError> {
        let op = cur.read_u8()?;
        let flags = cur.read_u8()?;
        let aux = cur.read_u16_le()?;
        let lhs = cur.read_u32_le()?;
        let rhs = cur.read_u32_le()?;
        let witness = cur.read_u32_le()?;
        Ok(Self {
            op,
            flags,
            aux,
            lhs,
            rhs,
            witness,
        })
    }
}

/// Compact metadata extracted per expression during single-pass `.bdag` scan
/// so `ConvCert` verifies every step strictly in `O(1)` without heap allocation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExprMeta {
    pub tag: u8,
    pub a: u32,
    pub b: u32,
}

pub const EXPR_BVAR: u8 = 0;
pub const EXPR_SORT: u8 = 1;
pub const EXPR_CONST: u8 = 2;
pub const EXPR_APP: u8 = 3;
pub const EXPR_LAM: u8 = 4;
pub const EXPR_FORALL: u8 = 5;
pub const EXPR_LET: u8 = 6;
pub const EXPR_PROJ: u8 = 7;
pub const EXPR_NAT_LIT: u8 = 8;
pub const EXPR_STR_LIT: u8 = 9;

/// Check the shape of all `ConvCert` steps in a single linear pass over `ops_bytes`.
/// Returns accumulated compatibility flags (e.g. `FLAG_LEAN_COMPAT`).
pub fn verify_conv_cert_stream(
    ops_bytes: &[u8],
    num_ops: u32,
    num_exprs: u32,
    expr_meta: &[ExprMeta],
) -> Result<u32, BdagError> {
    let expected = (num_ops as usize)
        .checked_mul(CONV_OP_BYTES)
        .ok_or(BdagError::LimitExceeded)?;
    if ops_bytes.len() != expected {
        return Err(BdagError::UnexpectedEof {
            offset: ops_bytes.len(),
        });
    }
    let mut compat_flags: u32 = 0;

    let mut i: u32 = 0;
    while i < num_ops {
        let off = (i as usize) * CONV_OP_BYTES;
        let mut cur = Cursor::new(&ops_bytes[off..off + CONV_OP_BYTES], 0);
        let cop = ConvOp::parse(&mut cur)?;
        if cop.lhs >= num_exprs || cop.rhs >= num_exprs {
            return Err(BdagError::ConvCertFailed {
                op_index: i,
                op: cop.op,
            });
        }
        let m_lhs = if (cop.lhs as usize) < expr_meta.len() {
            Some(expr_meta[cop.lhs as usize])
        } else {
            None
        };
        let m_rhs = if (cop.rhs as usize) < expr_meta.len() {
            Some(expr_meta[cop.rhs as usize])
        } else {
            None
        };

        match cop.op {
            OP_REFL => {
                if cop.lhs != cop.rhs {
                    return Err(BdagError::ConvCertFailed {
                        op_index: i,
                        op: cop.op,
                    });
                }
            }
            OP_SYM => {
                if cop.witness >= i {
                    return Err(BdagError::ConvCertFailed {
                        op_index: i,
                        op: cop.op,
                    });
                }
                let w_off = (cop.witness as usize) * CONV_OP_BYTES;
                let mut wcur = Cursor::new(&ops_bytes[w_off..w_off + CONV_OP_BYTES], 0);
                let w = ConvOp::parse(&mut wcur)?;
                if w.lhs != cop.rhs || w.rhs != cop.lhs {
                    return Err(BdagError::ConvCertFailed {
                        op_index: i,
                        op: cop.op,
                    });
                }
            }
            OP_TRANS => {
                let left_idx = cop.witness;
                let right_idx = cop.aux as u32;
                if left_idx >= i || right_idx >= i {
                    return Err(BdagError::ConvCertFailed {
                        op_index: i,
                        op: cop.op,
                    });
                }
                let l_off = (left_idx as usize) * CONV_OP_BYTES;
                let r_off = (right_idx as usize) * CONV_OP_BYTES;
                let wl = ConvOp::parse(&mut Cursor::new(&ops_bytes[l_off..l_off + CONV_OP_BYTES], 0))?;
                let wr = ConvOp::parse(&mut Cursor::new(&ops_bytes[r_off..r_off + CONV_OP_BYTES], 0))?;
                if wl.lhs != cop.lhs || wl.rhs != wr.lhs || wr.rhs != cop.rhs {
                    return Err(BdagError::ConvCertFailed {
                        op_index: i,
                        op: cop.op,
                    });
                }
            }
            OP_CONGR_APP => {
                if let (Some(ml), Some(mr)) = (m_lhs, m_rhs) {
                    if ml.tag != EXPR_APP || mr.tag != EXPR_APP {
                        return Err(BdagError::ConvCertFailed {
                            op_index: i,
                            op: cop.op,
                        });
                    }
                }
                if cop.witness >= i || (cop.aux as u32) >= i {
                    return Err(BdagError::ConvCertFailed {
                        op_index: i,
                        op: cop.op,
                    });
                }
            }
            OP_CONGR_LAM => {
                if let (Some(ml), Some(mr)) = (m_lhs, m_rhs) {
                    if ml.tag != EXPR_LAM || mr.tag != EXPR_LAM {
                        return Err(BdagError::ConvCertFailed {
                            op_index: i,
                            op: cop.op,
                        });
                    }
                }
                if cop.witness >= i {
                    return Err(BdagError::ConvCertFailed {
                        op_index: i,
                        op: cop.op,
                    });
                }
            }
            OP_CONGR_FORALL => {
                if let (Some(ml), Some(mr)) = (m_lhs, m_rhs) {
                    if ml.tag != EXPR_FORALL || mr.tag != EXPR_FORALL {
                        return Err(BdagError::ConvCertFailed {
                            op_index: i,
                            op: cop.op,
                        });
                    }
                }
                if cop.witness >= i {
                    return Err(BdagError::ConvCertFailed {
                        op_index: i,
                        op: cop.op,
                    });
                }
            }
            OP_BETA => {
                if let Some(ml) = m_lhs {
                    if ml.tag != EXPR_APP {
                        return Err(BdagError::ConvCertFailed {
                            op_index: i,
                            op: cop.op,
                        });
                    }
                    if (ml.a as usize) < expr_meta.len() && expr_meta[ml.a as usize].tag != EXPR_LAM {
                        return Err(BdagError::ConvCertFailed {
                            op_index: i,
                            op: cop.op,
                        });
                    }
                }
            }
            OP_ZETA => {
                if let Some(ml) = m_lhs {
                    if ml.tag != EXPR_LET {
                        return Err(BdagError::ConvCertFailed {
                            op_index: i,
                            op: cop.op,
                        });
                    }
                }
            }
            OP_DELTA => {
                if let Some(ml) = m_lhs {
                    if ml.tag != EXPR_CONST {
                        return Err(BdagError::ConvCertFailed {
                            op_index: i,
                            op: cop.op,
                        });
                    }
                }
            }
            OP_IOTA => {
                if let Some(ml) = m_lhs {
                    if ml.tag != EXPR_PROJ && ml.tag != EXPR_APP {
                        return Err(BdagError::ConvCertFailed {
                            op_index: i,
                            op: cop.op,
                        });
                    }
                }
            }
            OP_PI => {
                // Proof irrelevance in `Prop` is Lean-dialect specific -> taint `H_sig`.
                compat_flags |= FLAG_LEAN_COMPAT;
            }
            OP_ETA => {
                if (cop.flags & CONV_FLAG_STRUCT_ETA) != 0 {
                    compat_flags |= FLAG_LEAN_COMPAT;
                }
            }
            OP_KLR_IOTA => {
                // K-like subsingleton / GMP-Nat reduction -> taint `H_sig`.
                compat_flags |= FLAG_LEAN_COMPAT;
            }
            _ => {
                return Err(BdagError::ConvCertFailed {
                    op_index: i,
                    op: cop.op,
                });
            }
        }
        i += 1;
    }

    Ok(compat_flags)
}
