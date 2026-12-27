#![no_std]
#![forbid(unsafe_code)]

//! `noetheron-ext-edag` — Minimal `<= 450`-LOC `#![no_std]` `#![forbid(unsafe_code)]`
//! empirical certificate verifier (`CNL-20261220-3702` Fault Line 2 / Wave 1B).
//!
//! Enforces five non-Lean physical-epistemic invariants with zero floats and zero heap:
//! 1. Concrete `Z^7` SI dimensional tag balance (`pred_dim == meas_dim`).
//! 2. `Stoch_QBS` `CalAncestors` pairwise DAG disjointness (copy-naturality).
//! 3. `> 3.0 sigma` `BranchedConstant` quarantine enforcement (exact integer cross-mul).
//! 4. `ProspectivePreCommitted` OED lock + non-zero pre-ADC `ApparatusModel` systematic bound.
//! 5. Exact `ArbBall` (`DyadicLBInt`) positivity & compositional SAVI e-process wealth product.

use noetheron_core_bdag::blake3_mini::Blake3Hasher;
use noetheron_core_bdag::wire::Cursor;
use vm_pcbm_format::crc32_ieee;

pub const EDAG_MAGIC: [u8; 4] = *b"EDAG";
pub const EDAG_VERSION_1: u32 = 1;
pub const EDAG_HEADER_SIZE: usize = 52;

/// Epistemic class codes matching `physproof-live` / `Autophysis` live stream protocol.
pub const CLASS_C_AMBER: u16 = 0x0005;
pub const CLASS_A_GREEN: u16 = 0x0007;

/// Causal provenance codes matching `PhysProof.Validation.RawData.E4DischargeCore`.
pub const CAUSAL_RETROSPECTIVE_CANONICAL: u8 = 1;
pub const CAUSAL_PROSPECTIVE_PRECOMMITTED: u8 = 2;
pub const CAUSAL_UNREGISTERED_EXPLORATORY: u8 = 3;

/// Branched constant disposition codes.
pub const BRANCH_RESOLVED_SINGLE: u8 = 0;
pub const BRANCH_QUARANTINED_TENSION: u8 = 1;

pub const MAX_CHANNELS: usize = 16;
pub const MAX_ANCESTORS_PER_CH: usize = 8;
pub const MAX_TOTAL_ANCESTORS: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EdagError {
    Truncated,
    BadMagic,
    UnsupportedVersion(u32),
    HeaderCrcMismatch,
    TrailingBytes,
    InvalidEpistemicClass(u16),
    InvalidCausalStatus(u8),
    UnknownFlags(u8),
    InvalidBranchDisposition(u8),
    DimensionMismatch,
    VacuousDimensionlessRejected,
    ZeroAnalogSystematicRejected,
    ZeroAdcBitDepthRejected,
    ClassARequiresProspectivePreCommitted,
    EmptyCalAncestors { channel: u8 },
    CalAncestorOverlap { ch_a: u8, ch_b: u8 },
    UnquarantinedBranchTension,
    ArbBallNotStrictlyPositive,
    InvalidSaviFactor { channel: u8 },
    SaviThresholdNotMet,
    /// Denominator zero, or a Class A threshold of at most 1, which needs no evidence.
    InvalidSaviThreshold,
    Overflow,
    TooManyChannels,
    TooManyAncestors,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EdagReceipt {
    pub content_digest: [u8; 32],
    pub epistemic_class: u16,
    pub causal_status: u8,
    pub num_channels: u8,
    pub savi_wealth_num: u128,
    pub savi_wealth_den: u128,
    pub arb_lower_bound_scaled: i64,
    pub branch_quarantined: bool,
}

#[inline]
fn read_i16_le(cur: &mut Cursor<'_>) -> Result<i16, EdagError> {
    Ok(cur.read_u16_le().map_err(|_| EdagError::Truncated)? as i16)
}

#[inline]
fn read_i64_le(cur: &mut Cursor<'_>) -> Result<i64, EdagError> {
    Ok(cur.read_u64_le().map_err(|_| EdagError::Truncated)? as i64)
}

#[inline]
fn read_dim7(cur: &mut Cursor<'_>) -> Result<[i16; 7], EdagError> {
    let mut d = [0i16; 7];
    let mut i = 0;
    while i < 7 {
        d[i] = read_i16_le(cur)?;
        i += 1;
    }
    Ok(d)
}

/// Exact integer check: `|diff_num / diff_den| > 3 * (sigma_num / sigma_den)`.
/// Avoids all floating-point arithmetic via exact `u128` cross-multiplication.
#[inline]
pub fn exceeds_three_sigma(
    diff_num: i64,
    diff_den: u64,
    sigma_num: u64,
    sigma_den: u64,
) -> Result<bool, EdagError> {
    if diff_den == 0 || sigma_den == 0 || sigma_num == 0 {
        return Err(EdagError::Overflow);
    }
    let lhs_base = (diff_num.unsigned_abs() as u128)
        .checked_mul(sigma_den as u128)
        .ok_or(EdagError::Overflow)?;
    let lhs = lhs_base.checked_mul(lhs_base).ok_or(EdagError::Overflow)?;
    let rhs_base = (sigma_num as u128)
        .checked_mul(diff_den as u128)
        .ok_or(EdagError::Overflow)?;
    let rhs_sq = rhs_base.checked_mul(rhs_base).ok_or(EdagError::Overflow)?;
    let rhs = rhs_sq.checked_mul(9).ok_or(EdagError::Overflow)?;
    Ok(lhs > rhs)
}

/// Exact integer check that `a_num / a_den >= b_num / b_den` for positive denominators.
#[inline]
pub fn rat_ge(a_num: u128, a_den: u128, b_num: u128, b_den: u128) -> Result<bool, EdagError> {
    if a_den == 0 || b_den == 0 {
        return Err(EdagError::Overflow);
    }
    let lhs = a_num.checked_mul(b_den).ok_or(EdagError::Overflow)?;
    let rhs = b_num.checked_mul(a_den).ok_or(EdagError::Overflow)?;
    Ok(lhs >= rhs)
}

/// Verify a canonical binary `.edag` v0.1 certificate strictly from a `PROT_READ` slice.
///
/// Binary layout (all little-endian):
/// - Header (`52 B`):
///   - `0..4`:   `b"EDAG"`
///   - `4..8`:   `version` (`1`)
///   - `8..10`:  `epistemic_class` (`0x0005` Class C or `0x0007` Class A)
///   - `10`:     `causal_status` (`1` Retro, `2` ProspectivePreCommitted, `3` Exploratory)
///   - `11`:     `flags` (`bit 0 = require_non_dimensionless`, `bit 1 = require_arb_positive`)
///   - `12`:     `branch_disposition` (`0` single, `1` quarantined)
///   - `13`:     `num_channels` (`1..=16`)
///   - `14..16`: `adc_bit_depth` (`> 0`)
///   - `16..24`: `analog_systematic_half_width` (`u64`, `> 0`)
///   - `24..32`: `savi_threshold_num` (`u64`, greater than the denominator in Class A). The issuer
///     picks the threshold. Compare the wealth in the receipt with your own.
///   - `32..40`: `savi_threshold_den` (`u64`, `> 0`)
///   - `40..48`: `arb_mid` (`i64`)
///   - `48..52`: `header_crc32` (`crc32_ieee(&bytes[0..48])`)
/// - Body:
///   - `arb_rad: u64`, `arb_exp: i32`
///   - `pred_dim: [i16; 7]`, `meas_dim: [i16; 7]`
///   - `branch_diff_num: i64`, `branch_diff_den: u64`, `branch_sigma_num: u64`, `branch_sigma_den: u64`
///   - `num_channels` channel records, each:
///     - `e_num: u64`, `e_den: u64` (exact rational SAVI e-value `> 0`)
///     - `num_ancestors: u8` (`1..=8`)
///     - `ancestor_hashes: [u64; num_ancestors]` (64-bit calibration lineage IDs)
pub fn verify_edag_slice(bytes: &[u8]) -> Result<EdagReceipt, EdagError> {
    if bytes.len() < EDAG_HEADER_SIZE {
        return Err(EdagError::Truncated);
    }
    if bytes[0..4] != EDAG_MAGIC {
        return Err(EdagError::BadMagic);
    }
    let mut cur = Cursor::new(bytes, 4);
    let version = cur.read_u32_le().map_err(|_| EdagError::Truncated)?;
    if version != EDAG_VERSION_1 {
        return Err(EdagError::UnsupportedVersion(version));
    }
    let epistemic_class = cur.read_u16_le().map_err(|_| EdagError::Truncated)?;
    if epistemic_class != CLASS_C_AMBER && epistemic_class != CLASS_A_GREEN {
        return Err(EdagError::InvalidEpistemicClass(epistemic_class));
    }
    let causal_status = cur.read_u8().map_err(|_| EdagError::Truncated)?;
    let flags = cur.read_u8().map_err(|_| EdagError::Truncated)?;
    let branch_disposition = cur.read_u8().map_err(|_| EdagError::Truncated)?;
    if !(CAUSAL_RETROSPECTIVE_CANONICAL..=CAUSAL_UNREGISTERED_EXPLORATORY).contains(&causal_status) {
        return Err(EdagError::InvalidCausalStatus(causal_status));
    }
    if (flags & !0b11) != 0 {
        return Err(EdagError::UnknownFlags(flags));
    }
    if branch_disposition > BRANCH_QUARANTINED_TENSION {
        return Err(EdagError::InvalidBranchDisposition(branch_disposition));
    }
    let num_channels = cur.read_u8().map_err(|_| EdagError::Truncated)?;
    let adc_bit_depth = cur.read_u16_le().map_err(|_| EdagError::Truncated)?;
    let analog_sys = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
    let savi_thresh_num = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
    let savi_thresh_den = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
    let arb_mid = read_i64_le(&mut cur)?;
    let header_crc = cur.read_u32_le().map_err(|_| EdagError::Truncated)?;
    if crc32_ieee(&bytes[0..48]) != header_crc {
        return Err(EdagError::HeaderCrcMismatch);
    }

    if savi_thresh_den == 0
        || (epistemic_class == CLASS_A_GREEN && savi_thresh_num <= savi_thresh_den)
    {
        return Err(EdagError::InvalidSaviThreshold);
    }

    // ApparatusModel pre-ADC systematic & ADC non-degeneracy checks
    if analog_sys == 0 {
        return Err(EdagError::ZeroAnalogSystematicRejected);
    }
    if adc_bit_depth == 0 {
        return Err(EdagError::ZeroAdcBitDepthRejected);
    }
    // ProspectivePreCommitted OED lock for Class A promotion
    if epistemic_class == CLASS_A_GREEN && causal_status != CAUSAL_PROSPECTIVE_PRECOMMITTED {
        return Err(EdagError::ClassARequiresProspectivePreCommitted);
    }
    if num_channels == 0 || (num_channels as usize) > MAX_CHANNELS {
        return Err(EdagError::TooManyChannels);
    }

    let arb_rad = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
    let _arb_exp = cur.read_u32_le().map_err(|_| EdagError::Truncated)? as i32;
    let pred_dim = read_dim7(&mut cur)?;
    let meas_dim = read_dim7(&mut cur)?;

    // Z^7 observable-tag balance
    if pred_dim != meas_dim {
        return Err(EdagError::DimensionMismatch);
    }
    if (flags & 1) != 0 && pred_dim == [0i16; 7] {
        return Err(EdagError::VacuousDimensionlessRejected);
    }

    // ArbBall DyadicLBInt strict lower-bound check (`mid - rad > 0`)
    let arb_rad_i64 = i64::try_from(arb_rad).map_err(|_| EdagError::Overflow)?;
    let arb_lb = arb_mid.checked_sub(arb_rad_i64).ok_or(EdagError::Overflow)?;
    if ((flags & 2) != 0 || epistemic_class == CLASS_A_GREEN) && arb_lb <= 0 {
        return Err(EdagError::ArbBallNotStrictlyPositive);
    }

    // BranchedConstant (> 3.0 sigma) quarantine enforcement
    let diff_num = read_i64_le(&mut cur)?;
    let diff_den = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
    let sigma_num = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
    let sigma_den = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
    let has_branch_tension = exceeds_three_sigma(diff_num, diff_den, sigma_num, sigma_den)?;
    if has_branch_tension && branch_disposition != BRANCH_QUARANTINED_TENSION {
        return Err(EdagError::UnquarantinedBranchTension);
    }

    // Compositional SAVI e-process product + Stoch_QBS CalAncestors DAG disjointness
    let mut seen_ancestors = [(0u64, 0u8); MAX_TOTAL_ANCESTORS];
    let mut seen_count: usize = 0;
    let mut wealth_num: u128 = 1;
    let mut wealth_den: u128 = 1;

    let mut ch: u8 = 0;
    while ch < num_channels {
        let e_num = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
        let e_den = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
        if e_num == 0 || e_den == 0 {
            return Err(EdagError::InvalidSaviFactor { channel: ch });
        }
        wealth_num = wealth_num
            .checked_mul(e_num as u128)
            .ok_or(EdagError::Overflow)?;
        wealth_den = wealth_den
            .checked_mul(e_den as u128)
            .ok_or(EdagError::Overflow)?;
        // Keep fractions reduced by GCD to prevent intermediate u128 overflow
        let g = gcd_u128(wealth_num, wealth_den);
        if g > 1 {
            wealth_num /= g;
            wealth_den /= g;
        }

        let n_anc = cur.read_u8().map_err(|_| EdagError::Truncated)?;
        if n_anc == 0 {
            return Err(EdagError::EmptyCalAncestors { channel: ch });
        }
        if (n_anc as usize) > MAX_ANCESTORS_PER_CH {
            return Err(EdagError::TooManyAncestors);
        }
        let mut ai: u8 = 0;
        while ai < n_anc {
            let aid = cur.read_u64_le().map_err(|_| EdagError::Truncated)?;
            // Enforce pairwise disjointness across distinct channels
            let mut si = 0;
            while si < seen_count {
                let (prev_id, prev_ch) = seen_ancestors[si];
                if prev_id == aid && prev_ch != ch {
                    return Err(EdagError::CalAncestorOverlap {
                        ch_a: prev_ch,
                        ch_b: ch,
                    });
                }
                si += 1;
            }
            if seen_count >= MAX_TOTAL_ANCESTORS {
                return Err(EdagError::TooManyAncestors);
            }
            seen_ancestors[seen_count] = (aid, ch);
            seen_count += 1;
            ai += 1;
        }
        ch += 1;
    }

    if cur.remaining() != 0 {
        return Err(EdagError::TrailingBytes);
    }

    if epistemic_class == CLASS_A_GREEN
        && !rat_ge(
            wealth_num,
            wealth_den,
            savi_thresh_num as u128,
            savi_thresh_den as u128,
        )?
    {
        return Err(EdagError::SaviThresholdNotMet);
    }

    let mut hasher = Blake3Hasher::new();
    hasher.update(b"NOETHERON_EDAG_V1");
    hasher.update(bytes);
    let content_digest = hasher.finalize();

    Ok(EdagReceipt {
        content_digest,
        epistemic_class,
        causal_status,
        num_channels,
        savi_wealth_num: wealth_num,
        savi_wealth_den: wealth_den,
        arb_lower_bound_scaled: arb_lb,
        branch_quarantined: has_branch_tension,
    })
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
