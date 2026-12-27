//! Undefined codes and thresholds that ask for no evidence are refused.

use noetheron_ext_edag::{CLASS_A_GREEN, CLASS_C_AMBER, EdagError, EdagReceipt, verify_edag_slice};
use vm_pcbm_format::crc32_ieee;

struct Header {
    class: u16,
    causal: u8,
    flags: u8,
    branch: u8,
    threshold: (u64, u64),
}

/// One channel, no branch tension, positive lower bound.
fn verify(h: Header, e_value: (u64, u64)) -> Result<EdagReceipt, EdagError> {
    let mut out = b"EDAG".to_vec();
    out.extend(1u32.to_le_bytes());
    out.extend(h.class.to_le_bytes());
    out.extend([h.causal, h.flags, h.branch, 1]);
    out.extend(16u16.to_le_bytes()); // adc_bit_depth
    out.extend(12u64.to_le_bytes()); // analog_systematic_half_width
    out.extend(h.threshold.0.to_le_bytes());
    out.extend(h.threshold.1.to_le_bytes());
    out.extend(1000i64.to_le_bytes()); // arb_mid
    out.extend(crc32_ieee(&out).to_le_bytes());
    out.extend(1u64.to_le_bytes()); // arb_rad
    out.extend(0i32.to_le_bytes()); // arb_exp
    out.extend([0u8; 28]); // pred_dim, meas_dim
    for v in [0u64, 1, 1, 1] {
        out.extend(v.to_le_bytes()); // branch difference 0, sigma 1
    }
    out.extend(e_value.0.to_le_bytes());
    out.extend(e_value.1.to_le_bytes());
    out.push(1);
    out.extend(0x1111u64.to_le_bytes());
    verify_edag_slice(&out)
}

fn class_a(threshold: (u64, u64)) -> Header {
    Header { class: CLASS_A_GREEN, causal: 2, flags: 0, branch: 0, threshold }
}

fn class_c() -> Header {
    Header { class: CLASS_C_AMBER, causal: 1, flags: 0, branch: 0, threshold: (20, 1) }
}

#[test]
fn class_a_needs_a_threshold_above_one() {
    assert!(verify(class_a((20, 1)), (28, 1)).is_ok());
    assert_eq!(verify(class_a((20, 1)), (19, 1)), Err(EdagError::SaviThresholdNotMet));
    for threshold in [(0, 1), (1, 2), (1, 1), (20, 0)] {
        assert_eq!(verify(class_a(threshold), (1, 1000)), Err(EdagError::InvalidSaviThreshold));
        assert_eq!(verify(class_a(threshold), (28, 1)), Err(EdagError::InvalidSaviThreshold));
    }
}

#[test]
fn undefined_codes_are_refused_in_class_c_too() {
    for causal in 1..=3 {
        assert!(verify(Header { causal, ..class_c() }, (1, 1)).is_ok());
    }
    for causal in [0, 4, 99] {
        assert_eq!(verify(Header { causal, ..class_c() }, (1, 1)), Err(EdagError::InvalidCausalStatus(causal)));
    }
    assert_eq!(verify(Header { flags: 0xF0, ..class_c() }, (1, 1)), Err(EdagError::UnknownFlags(0xF0)));
    assert_eq!(verify(Header { branch: 7, ..class_c() }, (1, 1)), Err(EdagError::InvalidBranchDisposition(7)));
    assert_eq!(
        verify(Header { threshold: (20, 0), ..class_c() }, (1, 1)),
        Err(EdagError::InvalidSaviThreshold)
    );
}
