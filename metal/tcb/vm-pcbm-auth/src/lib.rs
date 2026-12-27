#![no_std]
#![forbid(unsafe_code)]

//! Constant-time `#![no_std]` authentication envelope (`PCA1`) for `.pcbm` v1 bundles:
//! mandatory zero-axiom dual-key Wegman-Carter MAC over $\mathbb{F}_{2^{61}-1}$ (`P61`,
//! matching `PhysProofOS.P61Rv64Mac` bit-for-bit) + optional detached Ed25519 wrapper
//! pinning `ENGINE_ATTEST_PUBKEY` over the domain-separated transcript
//! `PCA1_ED25519_DOMAIN || pca1_hdr[..16] || raw_pcbm` (binding `magic`, `version`,
//! `flags`, and `key_id`).
//!
//! The MAC is a one-time MAC: use a [`WcP61Key`] for one bundle only.

use vm_pcbm_format::{PCBM_HEADER_SIZE, PcbmBundle, PcbmError, PcbmHeader};

pub const P61: u64 = 0x1FFF_FFFF_FFFF_FFFF;
pub const PCA1_MAGIC: [u8; 4] = *b"PCA1";
pub const PCA1_VERSION_1: u16 = 1;
pub const PCA1_HEADER_LEN: usize = 16;
pub const PCA1_ED25519_DOMAIN: [u8; 16] = *b"PCA1-ED25519-v1\0";
pub const PCA1_BASE_LEN: usize = 32;
pub const PCA1_ED25519_EXT_LEN: usize = 96;
pub const PCA1_DUAL_LEN: usize = PCA1_BASE_LEN + PCA1_ED25519_EXT_LEN;
pub const AUTH_FLAG_WC_P61: u16 = 1 << 0;
pub const AUTH_FLAG_ED25519: u16 = 1 << 1;
pub const AUTH_FLAGS_KNOWN: u16 = AUTH_FLAG_WC_P61 | AUTH_FLAG_ED25519;

/// Pinned raw 32-byte Ed25519 public key matching `physproof-live` `ENGINE_ATTEST_PUBKEY`
/// (`cb554d2ca0ddd3336c6149e243d0e0ffa1a07cc1c3d6668060f90871b3ec4313`).
pub const ENGINE_ATTEST_PUBKEY: [u8; 32] = [
    0xcb, 0x55, 0x4d, 0x2c, 0xa0, 0xdd, 0xd3, 0x33, 0x6c, 0x61, 0x49, 0xe2, 0x43, 0xd0, 0xe0, 0xff,
    0xa1, 0xa0, 0x7c, 0xc1, 0xc3, 0xd6, 0x66, 0x80, 0x60, 0xf9, 0x08, 0x71, 0xb3, 0xec, 0x43, 0x13,
];

/// One-time key. The tag is `H_k1(bundle, header) + k2` and nothing in it differs from message to
/// message, so tags for different bundles under one key give away `k1` and `k2`, and whoever has
/// them can authenticate any bundle. Take a fresh random key for every bundle. The crate does not
/// notice a key that is used twice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WcP61Key {
    pub key_id: u64,
    pub k1_a: u64,
    pub k2_a: u64,
    pub k1_b: u64,
    pub k2_b: u64,
}

impl WcP61Key {
    pub const fn is_valid(&self) -> bool {
        self.k1_a > 0 && self.k1_a < P61 && self.k2_a < P61
            && self.k1_b > 0 && self.k1_b < P61 && self.k2_b < P61
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PcbmAuthTrailer<'a> {
    pub version: u16,
    pub flags: u16,
    pub key_id: u64,
    pub wc_tag_a: u64,
    pub wc_tag_b: u64,
    pub ed25519: Option<(&'a [u8; 32], &'a [u8; 64])>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthenticatedPcbm<'a> {
    pub bundle: PcbmBundle<'a>,
    pub raw_pcbm: &'a [u8],
    pub trailer: PcbmAuthTrailer<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PcbmAuthError {
    Pcbm(PcbmError),
    InvalidKey,
    TruncatedEnvelope,
    InvalidMagic,
    UnsupportedVersion(u16),
    InvalidFlags(u16),
    TrailerLengthMismatch { expected: usize, actual: usize },
    KeyIdMismatch { expected: u64, actual: u64 },
    NonCanonicalTag,
    MacMismatch,
    Ed25519Required,
    Ed25519VerifierMissing,
    Ed25519PubkeyMismatch,
    Ed25519SignatureInvalid,
    BufferTooSmall { required: usize, provided: usize },
}

impl From<PcbmError> for PcbmAuthError {
    #[inline]
    fn from(err: PcbmError) -> Self { Self::Pcbm(err) }
}

/// Branchless conditional subtraction `x mod P61` for `x < 2 * P61` (`P61Rv64Mac.p61CondSub`).
#[inline]
pub const fn p61_cond_sub(x: u64) -> u64 {
    let mask = ((x < P61) as u64).wrapping_sub(1) & P61;
    x.wrapping_sub(mask)
}

/// Branchless Mersenne field multiply `(a * b) mod (2^61 - 1)` (`P61Rv64Mac.p61MulBv`).
#[inline]
pub const fn p61_mul(a: u64, b: u64) -> u64 {
    let prod = (a as u128) * (b as u128);
    let (lo, hi) = (prod as u64, (prod >> 64) as u64);
    let s = (lo & P61) + ((hi << 3) | (lo >> 61));
    p61_cond_sub((s & P61) + (s >> 61))
}

#[inline]
pub const fn p61_add(a: u64, b: u64) -> u64 { p61_cond_sub(a + b) }

#[inline]
pub const fn wc_mac61_block(k1: u64, k2: u64, msg: u64) -> u64 { p61_add(p61_mul(k1, msg), k2) }

#[inline]
pub const fn ct_eq_u64(a: u64, b: u64) -> bool {
    let d = a ^ b;
    ((d | d.wrapping_neg()) >> 63) == 0
}

pub const fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    let (mut acc, mut i) = (0u8, 0usize);
    while i < a.len() { acc |= a[i] ^ b[i]; i += 1; }
    acc == 0
}

#[inline]
const fn horner_feed(mut acc: u64, k1: u64, data: &[u8]) -> u64 {
    let mut i = 0;
    while i < data.len() {
        let (mut limb, mut j) = (0u64, 0usize);
        while j < 7 && i + j < data.len() { limb |= (data[i + j] as u64) << (j * 8); j += 1; }
        acc = p61_add(p61_mul(acc, k1), limb);
        i += 7;
    }
    acc
}

pub const fn wc_poly_mac61_two(k1: u64, k2: u64, first: &[u8], second: &[u8]) -> u64 {
    let acc = horner_feed(horner_feed(0, k1, first), k1, second);
    let len_limb = ((first.len() as u64) ^ ((second.len() as u64) << 32)) & P61;
    p61_add(p61_mul(p61_add(p61_mul(acc, k1), len_limb), k1), k2)
}

#[inline]
const fn rd_u64(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3], b[o + 4], b[o + 5], b[o + 6], b[o + 7]])
}

#[inline]
const fn wr_u64(buf: &mut [u8], off: usize, v: u64) {
    let b = v.to_le_bytes();
    let mut i = 0;
    while i < 8 { buf[off + i] = b[i]; i += 1; }
}

pub const fn build_pca1_header(flags: u16, key_id: u64) -> [u8; PCA1_HEADER_LEN] {
    let mut hdr = [0u8; PCA1_HEADER_LEN];
    let (v, fl) = (PCA1_VERSION_1.to_le_bytes(), flags.to_le_bytes());
    hdr[0] = PCA1_MAGIC[0]; hdr[1] = PCA1_MAGIC[1]; hdr[2] = PCA1_MAGIC[2]; hdr[3] = PCA1_MAGIC[3];
    hdr[4] = v[0]; hdr[5] = v[1]; hdr[6] = fl[0]; hdr[7] = fl[1];
    wr_u64(&mut hdr, 8, key_id);
    hdr
}

/// Domain-separated Ed25519 signing transcript chunks: `PCA1_ED25519_DOMAIN || pca1_hdr[..16] || raw_pcbm`.
pub const fn ed25519_signing_chunks<'a>(
    pca1_hdr: &'a [u8; PCA1_HEADER_LEN],
    raw_pcbm: &'a [u8],
) -> [&'a [u8]; 3] {
    [&PCA1_ED25519_DOMAIN, pca1_hdr, raw_pcbm]
}

/// Materialize `PCA1_ED25519_DOMAIN || build_pca1_header(flags, key_id) || raw_pcbm` into `out`.
pub fn encode_ed25519_transcript_into(
    flags: u16,
    key_id: u64,
    raw_pcbm: &[u8],
    out: &mut [u8],
) -> Result<usize, PcbmAuthError> {
    let prefix_len = PCA1_ED25519_DOMAIN.len() + PCA1_HEADER_LEN;
    let required = raw_pcbm.len().checked_add(prefix_len)
        .ok_or(PcbmAuthError::Pcbm(PcbmError::AddressOverflow))?;
    if out.len() < required {
        return Err(PcbmAuthError::BufferTooSmall { required, provided: out.len() });
    }
    let hdr = build_pca1_header(flags, key_id);
    out[..PCA1_ED25519_DOMAIN.len()].copy_from_slice(&PCA1_ED25519_DOMAIN);
    out[PCA1_ED25519_DOMAIN.len()..prefix_len].copy_from_slice(&hdr);
    out[prefix_len..required].copy_from_slice(raw_pcbm);
    Ok(required)
}

/// Computes the trailer for `pcbm`. Use each `key` for one bundle only, see [`WcP61Key`].
pub const fn build_wc61_trailer(pcbm: &[u8], flags: u16, key: &WcP61Key) -> [u8; PCA1_BASE_LEN] {
    let mut out = [0u8; PCA1_BASE_LEN];
    let meta = build_pca1_header(flags, key.key_id);
    let mut i = 0;
    while i < PCA1_HEADER_LEN { out[i] = meta[i]; i += 1; }
    wr_u64(&mut out, 16, wc_poly_mac61_two(key.k1_a, key.k2_a, pcbm, &meta));
    wr_u64(&mut out, 24, wc_poly_mac61_two(key.k1_b, key.k2_b, pcbm, &meta));
    out
}

/// Appends the trailer to `pcbm`. Use each `key` for one bundle only, see [`WcP61Key`].
pub fn encode_wc61_envelope_into(pcbm: &[u8], key: &WcP61Key, out: &mut [u8]) -> Result<usize, PcbmAuthError> {
    if !key.is_valid() { return Err(PcbmAuthError::InvalidKey); }
    PcbmBundle::parse(pcbm)?;
    let required = pcbm.len() + PCA1_BASE_LEN;
    if out.len() < required { return Err(PcbmAuthError::BufferTooSmall { required, provided: out.len() }); }
    out[..pcbm.len()].copy_from_slice(pcbm);
    out[pcbm.len()..required].copy_from_slice(&build_wc61_trailer(pcbm, AUTH_FLAG_WC_P61, key));
    Ok(required)
}

/// Appends the MAC trailer and the signature. Use each `key` for one bundle only, see [`WcP61Key`].
pub fn encode_dual_envelope_into(
    pcbm: &[u8], key: &WcP61Key, ed25519_pubkey: &[u8; 32], ed25519_sig: &[u8; 64], out: &mut [u8],
) -> Result<usize, PcbmAuthError> {
    if !key.is_valid() { return Err(PcbmAuthError::InvalidKey); }
    PcbmBundle::parse(pcbm)?;
    let required = pcbm.len() + PCA1_DUAL_LEN;
    if out.len() < required { return Err(PcbmAuthError::BufferTooSmall { required, provided: out.len() }); }
    let base_end = pcbm.len() + PCA1_BASE_LEN;
    out[..pcbm.len()].copy_from_slice(pcbm);
    out[pcbm.len()..base_end].copy_from_slice(&build_wc61_trailer(pcbm, AUTH_FLAG_WC_P61 | AUTH_FLAG_ED25519, key));
    out[base_end..base_end + 32].copy_from_slice(ed25519_pubkey);
    out[base_end + 32..required].copy_from_slice(ed25519_sig);
    Ok(required)
}

pub fn verify_authenticated_pcbm<'a, F>(
    envelope: &'a [u8],
    key: &WcP61Key,
    require_ed25519: bool,
    expected_pubkey: &'a [u8; 32],
    ed25519_verify: Option<F>,
) -> Result<AuthenticatedPcbm<'a>, PcbmAuthError>
where
    F: FnOnce(&[u8; 32], &[&[u8]], &[u8; 64]) -> bool,
{
    if !key.is_valid() { return Err(PcbmAuthError::InvalidKey); }
    if envelope.len() < PCBM_HEADER_SIZE + PCA1_BASE_LEN { return Err(PcbmAuthError::TruncatedEnvelope); }
    let hdr_bytes: &[u8; PCBM_HEADER_SIZE] = envelope[..PCBM_HEADER_SIZE].try_into().map_err(|_| PcbmAuthError::TruncatedEnvelope)?;
    let hdr = PcbmHeader::from_le_bytes(hdr_bytes);
    let pcbm_len = PCBM_HEADER_SIZE
        .checked_add(hdr.text_size as usize)
        .and_then(|n| n.checked_add(hdr.proof_size as usize))
        .ok_or(PcbmAuthError::Pcbm(PcbmError::AddressOverflow))?;
    if envelope.len() < pcbm_len + PCA1_BASE_LEN { return Err(PcbmAuthError::TruncatedEnvelope); }

    let (raw_pcbm, t) = (&envelope[..pcbm_len], &envelope[pcbm_len..]);
    if t[0..4] != PCA1_MAGIC { return Err(PcbmAuthError::InvalidMagic); }
    let version = u16::from_le_bytes([t[4], t[5]]);
    if version != PCA1_VERSION_1 { return Err(PcbmAuthError::UnsupportedVersion(version)); }
    let flags = u16::from_le_bytes([t[6], t[7]]);
    if (flags & !AUTH_FLAGS_KNOWN) != 0 || (flags & AUTH_FLAG_WC_P61) == 0 {
        return Err(PcbmAuthError::InvalidFlags(flags));
    }
    let has_ed = (flags & AUTH_FLAG_ED25519) != 0;
    let expected = if has_ed { PCA1_DUAL_LEN } else { PCA1_BASE_LEN };
    if t.len() != expected {
        return Err(PcbmAuthError::TrailerLengthMismatch { expected, actual: t.len() });
    }
    let key_id = rd_u64(t, 8);
    if key_id != key.key_id { return Err(PcbmAuthError::KeyIdMismatch { expected: key.key_id, actual: key_id }); }
    let (wc_tag_a, wc_tag_b) = (rd_u64(t, 16), rd_u64(t, 24));
    if wc_tag_a >= P61 || wc_tag_b >= P61 { return Err(PcbmAuthError::NonCanonicalTag); }
    let calc_a = wc_poly_mac61_two(key.k1_a, key.k2_a, raw_pcbm, &t[..16]);
    let calc_b = wc_poly_mac61_two(key.k1_b, key.k2_b, raw_pcbm, &t[..16]);
    if !(ct_eq_u64(wc_tag_a, calc_a) & ct_eq_u64(wc_tag_b, calc_b)) {
        return Err(PcbmAuthError::MacMismatch);
    }

    let ed25519 = if has_ed {
        let pk: &[u8; 32] = t[32..64].try_into().map_err(|_| PcbmAuthError::TruncatedEnvelope)?;
        let sig: &[u8; 64] = t[64..128].try_into().map_err(|_| PcbmAuthError::TruncatedEnvelope)?;
        if !ct_eq_bytes(pk, expected_pubkey) { return Err(PcbmAuthError::Ed25519PubkeyMismatch); }
        let verify_fn = ed25519_verify.ok_or(PcbmAuthError::Ed25519VerifierMissing)?;
        let pca1_hdr: &[u8; PCA1_HEADER_LEN] = t[..PCA1_HEADER_LEN].try_into().map_err(|_| PcbmAuthError::TruncatedEnvelope)?;
        let transcript = ed25519_signing_chunks(pca1_hdr, raw_pcbm);
        if !verify_fn(pk, &transcript, sig) { return Err(PcbmAuthError::Ed25519SignatureInvalid); }
        Some((pk, sig))
    } else if require_ed25519 {
        return Err(PcbmAuthError::Ed25519Required);
    } else {
        None
    };

    let bundle = PcbmBundle::parse(raw_pcbm)?;
    Ok(AuthenticatedPcbm {
        bundle, raw_pcbm,
        trailer: PcbmAuthTrailer { version, flags, key_id, wc_tag_a, wc_tag_b, ed25519 },
    })
}

pub fn verify_wc61_pcbm<'a>(envelope: &'a [u8], key: &WcP61Key) -> Result<AuthenticatedPcbm<'a>, PcbmAuthError> {
    verify_authenticated_pcbm(
        envelope, key, false, &ENGINE_ATTEST_PUBKEY,
        None::<fn(&[u8; 32], &[&[u8]], &[u8; 64]) -> bool>,
    )
}
