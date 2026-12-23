//! Zero-copy `#![no_std]` binary `.bdag` v0.1 wire parser and header/cursor primitives.

use vm_pcbm_format::crc32_ieee;

pub const BDAG_MAGIC: [u8; 4] = *b"BDAG";
pub const BDAG_VERSION_1: u32 = 1;
pub const BDAG_HEADER_SIZE: usize = 112;
pub const BDAG_HEADER_CRC_OFFSET: usize = 44;

/// Transitive epistemic & portability flags hashed into `H_sig`.
pub const FLAG_LEAN_COMPAT: u32 = 1 << 0;
pub const FLAG_CLASSICAL: u32 = 1 << 1;
pub const FLAG_QUOT: u32 = 1 << 2;
pub const FLAG_OPAQUE: u32 = 1 << 3;
pub const FLAG_PRUNED_BOUNDARY: u32 = 1 << 4;
pub const FLAG_CUSTOM_AXIOM: u32 = 1 << 5;
pub const FLAG_LRAT_VERIFIED: u32 = 1 << 6;
pub const FLAG_REGVM_VERIFIED: u32 = 1 << 7;
pub const FLAG_ALL_KNOWN: u32 = FLAG_LEAN_COMPAT
    | FLAG_CLASSICAL
    | FLAG_QUOT
    | FLAG_OPAQUE
    | FLAG_PRUNED_BOUNDARY
    | FLAG_CUSTOM_AXIOM
    | FLAG_LRAT_VERIFIED
    | FLAG_REGVM_VERIFIED;

/// Maximum safe bounds preventing DoS on Wasm32 and bare-metal RV64GC.
pub const MAX_NAMES: u32 = 262_144;
pub const MAX_LEVELS: u32 = 65_536;
pub const MAX_EXPRS: u32 = 1_048_576;
pub const MAX_DECLS: u32 = 131_072;
pub const MAX_CONV_OPS: u32 = 524_288;
pub const MAX_REGVM_INSNS: u32 = 16_384;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BdagError {
    TruncatedHeader,
    BadMagic,
    UnsupportedVersion(u32),
    UnknownFlags(u32),
    HeaderCrcMismatch { expected: u32, actual: u32 },
    LimitExceeded,
    UnexpectedEof { offset: usize },
    TrailingBytes { remaining: usize },
    InvalidTag { section: u8, tag: u8, index: u32 },
    NonTopologicalIndex { section: u8, index: u32, target: u32 },
    InvalidUtf8 { name_index: u32 },
    SpoofedSingleComponentAxiom { name_index: u32 },
    DuplicateName { name_index: u32 },
    DuplicateDeclaration { name_index: u32 },
    UnknownDeclarationRef { expr_index: u32, name_index: u32 },
    InvalidRootDecl { root: u32, count: u32 },
    InvalidProjection { expr_index: u32, field_idx: u16 },
    UnsupportedNestedOrMutualInductive { decl_index: u32 },
    ConvCertFailed { op_index: u32, op: u8 },
    RegVmFailed { pc: u32, code: u8 },
    LratFailed,
    SigDigestMismatch,
    CertDigestMismatch,
    CustomAxiomRejected { decl_index: u32 },
    PrimitiveTypeMismatch { decl_index: u32 },
    HeaderFlagsMismatch { declared: u32, computed: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BdagHeader {
    pub version: u32,
    pub header_flags: u32,
    pub num_names: u32,
    pub num_levels: u32,
    pub num_exprs: u32,
    pub num_decls: u32,
    pub num_conv_ops: u32,
    pub num_regvm_insns: u32,
    pub lrat_bytes_len: u32,
    pub root_decl_idx: u32,
    pub header_crc32: u32,
    pub declared_h_sig: [u8; 32],
    pub declared_h_cert: [u8; 32],
}

impl BdagHeader {
    pub fn parse(bytes: &[u8]) -> Result<Self, BdagError> {
        if bytes.len() < BDAG_HEADER_SIZE {
            return Err(BdagError::TruncatedHeader);
        }
        if bytes[0..4] != BDAG_MAGIC {
            return Err(BdagError::BadMagic);
        }
        let version = read_u32_le(bytes, 4);
        if version != BDAG_VERSION_1 {
            return Err(BdagError::UnsupportedVersion(version));
        }
        let header_flags = read_u32_le(bytes, 8);
        if (header_flags & !FLAG_ALL_KNOWN) != 0 {
            return Err(BdagError::UnknownFlags(header_flags));
        }
        let num_names = read_u32_le(bytes, 12);
        let num_levels = read_u32_le(bytes, 16);
        let num_exprs = read_u32_le(bytes, 20);
        let num_decls = read_u32_le(bytes, 24);
        let num_conv_ops = read_u32_le(bytes, 28);
        let num_regvm_insns = read_u32_le(bytes, 32);
        let lrat_bytes_len = read_u32_le(bytes, 36);
        let root_decl_idx = read_u32_le(bytes, 40);
        let header_crc32 = read_u32_le(bytes, BDAG_HEADER_CRC_OFFSET);
        let actual_crc = crc32_ieee(&bytes[0..BDAG_HEADER_CRC_OFFSET]);
        if actual_crc != header_crc32 {
            return Err(BdagError::HeaderCrcMismatch {
                expected: header_crc32,
                actual: actual_crc,
            });
        }
        if num_names > MAX_NAMES
            || num_levels > MAX_LEVELS
            || num_exprs > MAX_EXPRS
            || num_decls > MAX_DECLS
            || num_conv_ops > MAX_CONV_OPS
            || num_regvm_insns > MAX_REGVM_INSNS
        {
            return Err(BdagError::LimitExceeded);
        }
        if num_decls == 0 || root_decl_idx >= num_decls {
            return Err(BdagError::InvalidRootDecl {
                root: root_decl_idx,
                count: num_decls,
            });
        }
        let mut declared_h_sig = [0u8; 32];
        declared_h_sig.copy_from_slice(&bytes[48..80]);
        let mut declared_h_cert = [0u8; 32];
        declared_h_cert.copy_from_slice(&bytes[80..112]);
        Ok(Self {
            version,
            header_flags,
            num_names,
            num_levels,
            num_exprs,
            num_decls,
            num_conv_ops,
            num_regvm_insns,
            lrat_bytes_len,
            root_decl_idx,
            header_crc32,
            declared_h_sig,
            declared_h_cert,
        })
    }
}

#[inline]
pub fn read_u32_le(bytes: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]])
}

/// Bounds-checked forward byte cursor over a `PROT_READ` slice.
pub struct Cursor<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub fn new(buf: &'a [u8], start: usize) -> Self {
        Self { buf, pos: start }
    }

    pub fn pos(&self) -> usize {
        self.pos
    }

    pub fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    pub fn read_u8(&mut self) -> Result<u8, BdagError> {
        if self.pos >= self.buf.len() {
            return Err(BdagError::UnexpectedEof { offset: self.pos });
        }
        let v = self.buf[self.pos];
        self.pos += 1;
        Ok(v)
    }

    pub fn read_u16_le(&mut self) -> Result<u16, BdagError> {
        let s = self.read_bytes(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    pub fn read_u32_le(&mut self) -> Result<u32, BdagError> {
        let s = self.read_bytes(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    pub fn read_u64_le(&mut self) -> Result<u64, BdagError> {
        let s = self.read_bytes(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    pub fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], BdagError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or(BdagError::UnexpectedEof { offset: self.pos })?;
        if end > self.buf.len() {
            return Err(BdagError::UnexpectedEof { offset: self.pos });
        }
        let out = &self.buf[self.pos..end];
        self.pos = end;
        Ok(out)
    }
}
