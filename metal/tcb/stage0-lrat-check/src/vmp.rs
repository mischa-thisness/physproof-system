//! Canonical `VMP1` self-contained proof container wire format (`#![no_std]`, zero heap).
//!
//! Layout (little-endian): `[0..4]` magic `"VMP1"`, `[4..6]` version `1`, `[6..8]` flags `0`,
//! `[8..12]` `num_vars`, `[12..16]` `num_orig_clauses`, `[16..20]` `cnf_bytes_len`,
//! `[20..24]` `lrat_bytes_len`, `[24..28]` `bound_text_crc32`, `[28..32]` `bound_header_crc32`,
//! `[32..36]` `container_crc32` (over `[0..32] || [36..end]`), followed by packed CNF & binary LRAT.

use crate::{
    DERIVED_TAG, LratError, LratScratch, OrigStore, checked_marks_len, decode_wire_lit,
    read_leb128, verify_binary_stream, with_default_scratch, write_leb128,
};

pub const VMP_MAGIC: [u8; 4] = *b"VMP1";
pub const VMP_VERSION_1: u16 = 1;
pub const VMP_HEADER_SIZE: usize = 36;

/// Parsed `VMP1` container header (36 bytes, little-endian wire layout).
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmpHeader {
    pub magic: [u8; 4],
    pub version: u16,
    pub flags: u16,
    pub num_vars: u32,
    pub num_orig_clauses: u32,
    pub cnf_bytes_len: u32,
    pub lrat_bytes_len: u32,
    pub bound_text_crc32: u32,
    pub bound_header_crc32: u32,
    pub container_crc32: u32,
}

const _: () = assert!(core::mem::size_of::<VmpHeader>() == VMP_HEADER_SIZE);

/// Explicit `VMP1` container parse, encode, binding, and LRAT verification errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmpError {
    Lrat(LratError),
    Truncated,
    InvalidMagic,
    UnsupportedVersion(u16),
    InvalidFlags(u16),
    LengthMismatch,
    ContainerCrcMismatch,
    TextBindingMismatch { expected: u32, actual: u32 },
    HeaderBindingMismatch { expected: u32, actual: u32 },
    NumVarsMismatch { expected: u32, actual: u32 },
    ExpectedCnfMismatch,
    OrigClauseCountMismatch,
    BufferTooSmall,
}

impl From<LratError> for VmpError {
    #[inline]
    fn from(err: LratError) -> Self { Self::Lrat(err) }
}

/// IEEE 802.3 CRC32 nibble lookup table (reflected polynomial `0xEDB8_8320`, 64 bytes).
const CRC32_NIBBLE_TBL: [u32; 16] = [
    0x0000_0000, 0x1DB7_1064, 0x3B6E_20C8, 0x26D9_30AC,
    0x76DC_4190, 0x6B6B_51F4, 0x4DB2_6158, 0x5005_713C,
    0xEDB8_8320, 0xF00F_9344, 0xD6D6_A3E8, 0xCB61_B38C,
    0x9B64_C2B0, 0x86D3_D2D4, 0xA00A_E278, 0xBDBD_F21C,
];

pub const fn crc32_ieee_update(mut crc: u32, data: &[u8]) -> u32 {
    let mut i = 0;
    while i < data.len() {
        let b = data[i] as u32;
        crc = CRC32_NIBBLE_TBL[((crc ^ b) & 0x0F) as usize] ^ (crc >> 4);
        crc = CRC32_NIBBLE_TBL[((crc ^ (b >> 4)) & 0x0F) as usize] ^ (crc >> 4);
        i += 1;
    }
    crc
}

pub const fn crc32_ieee(data: &[u8]) -> u32 { !crc32_ieee_update(0xFFFF_FFFF, data) }

pub const fn crc32_ieee_two(first: &[u8], second: &[u8]) -> u32 {
    !crc32_ieee_update(crc32_ieee_update(0xFFFF_FFFF, first), second)
}

#[inline]
const fn rd_u16(b: &[u8], o: usize) -> u16 { u16::from_le_bytes([b[o], b[o + 1]]) }

#[inline]
const fn rd_u32(b: &[u8], o: usize) -> u32 { u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]]) }

/// Parses and validates a `VMP1` header, exact container length, and `container_crc32`.
pub fn parse_vmp_header(bytes: &[u8]) -> Result<(VmpHeader, &[u8], &[u8]), VmpError> {
    if bytes.len() < VMP_HEADER_SIZE { return Err(VmpError::Truncated); }
    let magic = [bytes[0], bytes[1], bytes[2], bytes[3]];
    if magic != VMP_MAGIC { return Err(VmpError::InvalidMagic); }
    let version = rd_u16(bytes, 4);
    if version != VMP_VERSION_1 { return Err(VmpError::UnsupportedVersion(version)); }
    let flags = rd_u16(bytes, 6);
    if flags != 0 { return Err(VmpError::InvalidFlags(flags)); }
    let header = VmpHeader {
        magic, version, flags,
        num_vars: rd_u32(bytes, 8), num_orig_clauses: rd_u32(bytes, 12),
        cnf_bytes_len: rd_u32(bytes, 16), lrat_bytes_len: rd_u32(bytes, 20),
        bound_text_crc32: rd_u32(bytes, 24), bound_header_crc32: rd_u32(bytes, 28),
        container_crc32: rd_u32(bytes, 32),
    };
    let cnf_len = usize::try_from(header.cnf_bytes_len).map_err(|_| VmpError::LengthMismatch)?;
    let lrat_len = usize::try_from(header.lrat_bytes_len).map_err(|_| VmpError::LengthMismatch)?;
    let cnf_end = VMP_HEADER_SIZE.checked_add(cnf_len).ok_or(VmpError::LengthMismatch)?;
    let total_len = cnf_end.checked_add(lrat_len).ok_or(VmpError::LengthMismatch)?;
    if bytes.len() < total_len { return Err(VmpError::Truncated); }
    if bytes.len() != total_len { return Err(VmpError::LengthMismatch); }
    if crc32_ieee_two(&bytes[..32], &bytes[VMP_HEADER_SIZE..]) != header.container_crc32 {
        return Err(VmpError::ContainerCrcMismatch);
    }
    Ok((header, &bytes[VMP_HEADER_SIZE..cnf_end], &bytes[cnf_end..total_len]))
}

/// Encodes original CNF clauses into canonical `VMP1` packed LEB128 wire format in `out`.
pub fn encode_packed_cnf_into(num_vars: u32, orig_clauses: &[&[i32]], out: &mut [u8]) -> Result<usize, VmpError> {
    if orig_clauses.len() >= (DERIVED_TAG as usize) { return Err(VmpError::Lrat(LratError::CapacityExceeded)); }
    let mut pos = 0usize;
    for (idx, clause) in orig_clauses.iter().enumerate() {
        let cid = (idx as u32) + 1;
        for &lit in *clause {
            let var = lit.unsigned_abs();
            if lit == i32::MIN || var == 0 || var > num_vars {
                return Err(VmpError::Lrat(LratError::InvalidLiteral { clause_id: cid, lit }));
            }
            write_leb128(((var as u64) << 1) | ((lit < 0) as u64), out, &mut pos).map_err(|_| VmpError::BufferTooSmall)?;
        }
        write_leb128(0, out, &mut pos).map_err(|_| VmpError::BufferTooSmall)?;
    }
    Ok(pos)
}

/// Encodes original CNF clauses, binary LRAT stream, and `.text`/`.header` CRC32 bindings into `VMP1`.
pub fn encode_vmp_into(
    num_vars: u32,
    orig_clauses: &[&[i32]],
    lrat_bytes: &[u8],
    bound_text_crc32: u32,
    bound_header_crc32: u32,
    out: &mut [u8],
) -> Result<usize, VmpError> {
    if out.len() < VMP_HEADER_SIZE { return Err(VmpError::BufferTooSmall); }
    let cnf_written = encode_packed_cnf_into(num_vars, orig_clauses, &mut out[VMP_HEADER_SIZE..])?;
    let pos = VMP_HEADER_SIZE + cnf_written;
    let cnf_len = u32::try_from(cnf_written).map_err(|_| VmpError::Lrat(LratError::CapacityExceeded))?;
    let lrat_len = u32::try_from(lrat_bytes.len()).map_err(|_| VmpError::Lrat(LratError::CapacityExceeded))?;
    let total_len = pos.checked_add(lrat_bytes.len()).ok_or(VmpError::BufferTooSmall)?;
    if total_len > out.len() { return Err(VmpError::BufferTooSmall); }
    out[pos..total_len].copy_from_slice(lrat_bytes);
    out[0..4].copy_from_slice(&VMP_MAGIC);
    out[4..6].copy_from_slice(&VMP_VERSION_1.to_le_bytes());
    out[6..8].copy_from_slice(&0u16.to_le_bytes());
    for (i, w) in [num_vars, orig_clauses.len() as u32, cnf_len, lrat_len, bound_text_crc32, bound_header_crc32].into_iter().enumerate() {
        out[8 + i * 4..12 + i * 4].copy_from_slice(&w.to_le_bytes());
    }
    let crc = crc32_ieee_two(&out[..32], &out[VMP_HEADER_SIZE..total_len]);
    out[32..36].copy_from_slice(&crc.to_le_bytes());
    Ok(total_len)
}

fn verify_vmp_inner(
    vmp_bytes: &[u8],
    expected_text_crc32: Option<u32>,
    expected_header_crc32: Option<u32>,
    expected_vcg_cnf: Option<(u32, &[u8])>,
    scratch: &mut LratScratch<'_>,
) -> Result<VmpHeader, VmpError> {
    let (hdr, cnf_bytes, lrat_bytes) = parse_vmp_header(vmp_bytes)?;
    if let Some(expected) = expected_text_crc32 && hdr.bound_text_crc32 != expected {
        return Err(VmpError::TextBindingMismatch { expected, actual: hdr.bound_text_crc32 });
    }
    if let Some(expected) = expected_header_crc32 && hdr.bound_header_crc32 != expected {
        return Err(VmpError::HeaderBindingMismatch { expected, actual: hdr.bound_header_crc32 });
    }
    if let Some((expected_vars, expected_cnf)) = expected_vcg_cnf {
        if hdr.num_vars != expected_vars {
            return Err(VmpError::NumVarsMismatch { expected: expected_vars, actual: hdr.num_vars });
        }
        if cnf_bytes != expected_cnf { return Err(VmpError::ExpectedCnfMismatch); }
    }
    let marks_len = checked_marks_len(hdr.num_vars)?;
    let orig_count = usize::try_from(hdr.num_orig_clauses).map_err(|_| LratError::CapacityExceeded)?;
    if orig_count >= (DERIVED_TAG as usize)
        || cnf_bytes.len() >= (DERIVED_TAG as usize)
        || lrat_bytes.len() >= (DERIVED_TAG as usize)
        || scratch.lit_marks.len() < marks_len
        || scratch.clause_dir.len() <= orig_count
    {
        return Err(VmpError::Lrat(LratError::CapacityExceeded));
    }
    let marks = &mut scratch.lit_marks[..marks_len];
    marks.fill(0);
    let dir = &mut *scratch.clause_dir;
    dir[0] = 0;
    let mut cnf_pos = 0usize;
    for cid in 1..=hdr.num_orig_clauses {
        if cnf_pos >= cnf_bytes.len() { return Err(VmpError::OrigClauseCountMismatch); }
        let start = cnf_pos;
        loop {
            let raw = read_leb128(cnf_bytes, &mut cnf_pos)?;
            if raw == 0 { break; }
            decode_wire_lit(raw, hdr.num_vars, cid)?;
        }
        dir[cid as usize] = (start as u32) + 1;
    }
    if cnf_pos != cnf_bytes.len() { return Err(VmpError::OrigClauseCountMismatch); }
    verify_binary_stream(hdr.num_vars, OrigStore::PackedCnf(cnf_bytes), lrat_bytes, marks, dir, hdr.num_orig_clauses)?;
    Ok(hdr)
}

/// Verifies a self-contained `VMP1` proof container in-place with caller-provided scratch memory.
pub fn verify_vmp_container_with_scratch(
    vmp_bytes: &[u8],
    expected_text_crc32: Option<u32>,
    expected_header_crc32: Option<u32>,
    scratch: &mut LratScratch<'_>,
) -> Result<VmpHeader, VmpError> {
    verify_vmp_inner(vmp_bytes, expected_text_crc32, expected_header_crc32, None, scratch)
}

/// Verifies a self-contained `VMP1` proof container using bounded stack scratch memory.
pub fn verify_vmp_container(
    vmp_bytes: &[u8],
    expected_text_crc32: Option<u32>,
    expected_header_crc32: Option<u32>,
) -> Result<VmpHeader, VmpError> {
    with_default_scratch(|s| verify_vmp_inner(vmp_bytes, expected_text_crc32, expected_header_crc32, None, s))
}

/// Zero-trust Stage-0 TCB gate (`VCG -> CNF + LRAT`): enforces exact byte-for-byte `expected_packed_cnf`.
///
/// Closes the dummy-UNSAT CNF substitution vector (`[[1], [-1]]` with valid CRC32 bindings).
pub fn verify_vmp_container_against_vcg_cnf_with_scratch(
    vmp_bytes: &[u8],
    expected_text_crc32: u32,
    expected_header_crc32: u32,
    expected_num_vars: u32,
    expected_packed_cnf: &[u8],
    scratch: &mut LratScratch<'_>,
) -> Result<VmpHeader, VmpError> {
    verify_vmp_inner(
        vmp_bytes,
        Some(expected_text_crc32),
        Some(expected_header_crc32),
        Some((expected_num_vars, expected_packed_cnf)),
        scratch,
    )
}

/// Stack-backed wrapper around [`verify_vmp_container_against_vcg_cnf_with_scratch`].
pub fn verify_vmp_container_against_vcg_cnf(
    vmp_bytes: &[u8],
    expected_text_crc32: u32,
    expected_header_crc32: u32,
    expected_num_vars: u32,
    expected_packed_cnf: &[u8],
) -> Result<VmpHeader, VmpError> {
    with_default_scratch(|s| {
        verify_vmp_inner(
            vmp_bytes,
            Some(expected_text_crc32),
            Some(expected_header_crc32),
            Some((expected_num_vars, expected_packed_cnf)),
            s,
        )
    })
}
