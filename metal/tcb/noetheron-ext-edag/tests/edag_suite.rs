use noetheron_ext_edag::{
    BRANCH_QUARANTINED_TENSION, BRANCH_RESOLVED_SINGLE, CAUSAL_PROSPECTIVE_PRECOMMITTED,
    CAUSAL_RETROSPECTIVE_CANONICAL, CLASS_A_GREEN, CLASS_C_AMBER, EDAG_MAGIC, EDAG_VERSION_1,
    EdagError, verify_edag_slice,
};
use vm_pcbm_format::crc32_ieee;

struct EdagSpec {
    epistemic_class: u16,
    causal_status: u8,
    flags: u8,
    branch_disposition: u8,
    adc_bit_depth: u16,
    analog_sys: u64,
    savi_thresh_num: u64,
    savi_thresh_den: u64,
    arb_mid: i64,
    arb_rad: u64,
    arb_exp: i32,
    pred_dim: [i16; 7],
    meas_dim: [i16; 7],
    diff_num: i64,
    diff_den: u64,
    sigma_num: u64,
    sigma_den: u64,
    channels: Vec<(u64, u64, Vec<u64>)>,
}

impl EdagSpec {
    fn valid_class_a_rb_cs() -> Self {
        Self {
            epistemic_class: CLASS_A_GREEN,
            causal_status: CAUSAL_PROSPECTIVE_PRECOMMITTED,
            flags: 0b10, // require_arb_positive; alpha is dimensionless
            branch_disposition: BRANCH_QUARANTINED_TENSION,
            adc_bit_depth: 16,
            analog_sys: 12,
            savi_thresh_num: 20,
            savi_thresh_den: 1,
            arb_mid: 1_850_000,
            arb_rad: 240_000,
            arb_exp: -20,
            pred_dim: [0; 7],
            meas_dim: [0; 7],
            diff_num: 549, // 5.49 sigma Rb-Cs tension -> > 3.0 sigma
            diff_den: 100,
            sigma_num: 1,
            sigma_den: 1,
            channels: vec![
                (7, 2, vec![0x1111, 0x2222]), // 3.5x
                (8, 1, vec![0x3333, 0x4444]), // 8.0x -> product 28.0 >= 20.0
            ],
        }
    }

    fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&EDAG_MAGIC);
        out.extend_from_slice(&EDAG_VERSION_1.to_le_bytes());
        out.extend_from_slice(&self.epistemic_class.to_le_bytes());
        out.push(self.causal_status);
        out.push(self.flags);
        out.push(self.branch_disposition);
        out.push(self.channels.len() as u8);
        out.extend_from_slice(&self.adc_bit_depth.to_le_bytes());
        out.extend_from_slice(&self.analog_sys.to_le_bytes());
        out.extend_from_slice(&self.savi_thresh_num.to_le_bytes());
        out.extend_from_slice(&self.savi_thresh_den.to_le_bytes());
        out.extend_from_slice(&self.arb_mid.to_le_bytes());
        let crc = crc32_ieee(&out[0..48]);
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&self.arb_rad.to_le_bytes());
        out.extend_from_slice(&(self.arb_exp as u32).to_le_bytes());
        for d in self.pred_dim {
            out.extend_from_slice(&(d as u16).to_le_bytes());
        }
        for d in self.meas_dim {
            out.extend_from_slice(&(d as u16).to_le_bytes());
        }
        out.extend_from_slice(&self.diff_num.to_le_bytes());
        out.extend_from_slice(&self.diff_den.to_le_bytes());
        out.extend_from_slice(&self.sigma_num.to_le_bytes());
        out.extend_from_slice(&self.sigma_den.to_le_bytes());
        for (en, ed, ancs) in &self.channels {
            out.extend_from_slice(&en.to_le_bytes());
            out.extend_from_slice(&ed.to_le_bytes());
            out.push(ancs.len() as u8);
            for a in ancs {
                out.extend_from_slice(&a.to_le_bytes());
            }
        }
        out
    }
}

#[test]
fn accepts_valid_class_a_rb_cs_witness_and_wp25_class_c_control() {
    let rb = EdagSpec::valid_class_a_rb_cs();
    let rec = verify_edag_slice(&rb.encode()).unwrap();
    assert_eq!(rec.epistemic_class, CLASS_A_GREEN);
    assert_eq!(rec.savi_wealth_num, 28);
    assert_eq!(rec.savi_wealth_den, 1);
    assert_eq!(rec.arb_lower_bound_scaled, 1_610_000);
    assert!(rec.branch_quarantined);

    // 0.60 sigma WP25 muon g-2 null control -> Class C amber allowed without tension quarantine
    let mut wp25 = EdagSpec::valid_class_a_rb_cs();
    wp25.epistemic_class = CLASS_C_AMBER;
    wp25.causal_status = CAUSAL_RETROSPECTIVE_CANONICAL;
    wp25.flags = 0;
    wp25.branch_disposition = BRANCH_RESOLVED_SINGLE;
    wp25.arb_mid = 100;
    wp25.arb_rad = 250; // lower bound <= 0 -> holds at Class C!
    wp25.diff_num = 60; // 0.60 sigma
    wp25.channels = vec![(1, 1, vec![0x9999])];
    let rec_c = verify_edag_slice(&wp25.encode()).unwrap();
    assert_eq!(rec_c.epistemic_class, CLASS_C_AMBER);
    assert!(!rec_c.branch_quarantined);
}

#[test]
fn kills_all_eight_adversarial_edag_mutants() {
    // M1: Dimensional mismatch (L^1 M^1 T^-2 vs L^2 M^1 T^-2)
    let mut m1 = EdagSpec::valid_class_a_rb_cs();
    m1.pred_dim = [1, 1, -2, 0, 0, 0, 0];
    m1.meas_dim = [2, 1, -2, 0, 0, 0, 0];
    assert_eq!(verify_edag_slice(&m1.encode()), Err(EdagError::DimensionMismatch));

    // M2: Vacuous d=0 when non-dimensionless required
    let mut m2 = EdagSpec::valid_class_a_rb_cs();
    m2.flags |= 1;
    assert_eq!(verify_edag_slice(&m2.encode()), Err(EdagError::VacuousDimensionlessRejected));

    // M3: Zero pre-ADC analog systematic interval
    let mut m3 = EdagSpec::valid_class_a_rb_cs();
    m3.analog_sys = 0;
    assert_eq!(verify_edag_slice(&m3.encode()), Err(EdagError::ZeroAnalogSystematicRejected));

    // M4: Class A promotion on retrospective split (bypassing ProspectivePreCommitted lock)
    let mut m4 = EdagSpec::valid_class_a_rb_cs();
    m4.causal_status = CAUSAL_RETROSPECTIVE_CANONICAL;
    assert_eq!(verify_edag_slice(&m4.encode()), Err(EdagError::ClassARequiresProspectivePreCommitted));

    // M5: Shared CalAncestor across two "independent" e-process channels (Stoch_QBS violation)
    let mut m5 = EdagSpec::valid_class_a_rb_cs();
    m5.channels[1].2.push(0x2222);
    assert_eq!(
        verify_edag_slice(&m5.encode()),
        Err(EdagError::CalAncestorOverlap { ch_a: 0, ch_b: 1 })
    );

    // M6: >3.0 sigma tension NOT quarantined as BranchedConstant
    let mut m6 = EdagSpec::valid_class_a_rb_cs();
    m6.branch_disposition = BRANCH_RESOLVED_SINGLE;
    assert_eq!(verify_edag_slice(&m6.encode()), Err(EdagError::UnquarantinedBranchTension));

    // M7: ArbBall lower bound crosses zero (`mid <= rad`)
    let mut m7 = EdagSpec::valid_class_a_rb_cs();
    m7.arb_rad = 1_850_000;
    assert_eq!(verify_edag_slice(&m7.encode()), Err(EdagError::ArbBallNotStrictlyPositive));

    // M8: SAVI wealth product below threshold (14.0 < 20.0)
    let mut m8 = EdagSpec::valid_class_a_rb_cs();
    m8.channels[1].0 = 4;
    assert_eq!(verify_edag_slice(&m8.encode()), Err(EdagError::SaviThresholdNotMet));
}
