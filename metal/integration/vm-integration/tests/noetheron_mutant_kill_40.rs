//! Comprehensive `40 / 40` (`100%`) Noetheron `G1-BETA` Mutant-Kill Verification Suite:
//! - `17` pairs of constants (a level or margin and its limit) named after `Cmos0` SKY130 faults. All go
//!   through one `RegVM` compare-and-assert program, so they are 17 inputs of one check, not 17 kinds of
//!   fault: nothing here models a transistor or a circuit.
//! - `15 / 15` `Core-BDAG` wire, CRC, topological, `#94`/`#95`/`#100`/`#101`/`#102`,
//!   `ConvCert`, `RegVM`, and `stage0-lrat-check` LRAT exploit/tamper mutants.
//! - `8 / 8` `Ext-EDAG` empirical `Z^7`, `CalAncestors`, `>3 sigma BranchedConstant`,
//!   `ProspectivePreCommitted`, `ApparatusModel`, `ArbBall`, and SAVI wealth mutants.

use noetheron_core_bdag::conv_cert::{
    EXPR_APP, EXPR_PROJ, EXPR_SORT, OP_REFL,
};
use noetheron_core_bdag::regvm::{
    RV_ADD, RV_ASSERT_EQ, RV_CMP_LT, RV_HALT, RV_LOAD_IMM, RV_MOD, RV_SUB,
};
use noetheron_core_bdag::wire::{BDAG_HEADER_CRC_OFFSET, BDAG_MAGIC, BDAG_VERSION_1, BdagError};
use noetheron_core_bdag::{
    DECL_AXIOM, DECL_INDUCTIVE, DECL_THM, LEVEL_ZERO, NAME_ANON, NAME_STR, VerifyPolicy,
    verify_bdag_alloc,
};
use noetheron_ext_edag::{
    BRANCH_QUARANTINED_TENSION, BRANCH_RESOLVED_SINGLE, CAUSAL_PROSPECTIVE_PRECOMMITTED,
    CAUSAL_RETROSPECTIVE_CANONICAL, CLASS_A_GREEN, EDAG_MAGIC, EDAG_VERSION_1, verify_edag_slice,
};
use vm_pcbm_format::crc32_ieee;

fn build_regvm_bdag(insns: &[(u8, u8, u8, u8, u64)], lrat: &[u8]) -> Vec<u8> {
    let mut names = vec![NAME_ANON];
    let s = b"Cmos0Spec";
    names.push(NAME_STR);
    names.extend_from_slice(&0u32.to_le_bytes());
    names.extend_from_slice(&(s.len() as u16).to_le_bytes());
    names.extend_from_slice(s);

    let levels = vec![LEVEL_ZERO];
    let mut exprs = vec![EXPR_SORT];
    exprs.extend_from_slice(&0u32.to_le_bytes());

    let mut decls = vec![DECL_THM];
    decls.extend_from_slice(&1u32.to_le_bytes());
    decls.extend_from_slice(&0u16.to_le_bytes());
    decls.extend_from_slice(&0u32.to_le_bytes());
    decls.extend_from_slice(&0u32.to_le_bytes());
    decls.extend_from_slice(&0u32.to_le_bytes());
    decls.extend_from_slice(&0u32.to_le_bytes());

    let mut regvm = Vec::new();
    for &(op, d, s1, s2, imm) in insns {
        regvm.push(op);
        regvm.push(d);
        regvm.push(s1);
        regvm.push(s2);
        regvm.extend_from_slice(&imm.to_le_bytes());
    }

    let mut out = Vec::new();
    out.extend_from_slice(&BDAG_MAGIC);
    out.extend_from_slice(&BDAG_VERSION_1.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&2u32.to_le_bytes()); // num_names
    out.extend_from_slice(&1u32.to_le_bytes()); // num_levels
    out.extend_from_slice(&1u32.to_le_bytes()); // num_exprs
    out.extend_from_slice(&1u32.to_le_bytes()); // num_decls
    out.extend_from_slice(&0u32.to_le_bytes()); // num_conv_ops
    out.extend_from_slice(&(insns.len() as u32).to_le_bytes());
    out.extend_from_slice(&(lrat.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    let crc = crc32_ieee(&out[0..BDAG_HEADER_CRC_OFFSET]);
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&[0u8; 64]);
    out.extend_from_slice(&names);
    out.extend_from_slice(&levels);
    out.extend_from_slice(&exprs);
    out.extend_from_slice(&decls);
    out.extend_from_slice(&regvm);
    out.extend_from_slice(lrat);
    out
}

fn build_edag_bytes(
    epistemic_class: u16,
    causal_status: u8,
    flags: u8,
    branch_disp: u8,
    analog_sys: u64,
    arb_rad: u64,
    pred_dim: [i16; 7],
    ch1_e_num: u64,
    ch1_anc1: u64,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&EDAG_MAGIC);
    out.extend_from_slice(&EDAG_VERSION_1.to_le_bytes());
    out.extend_from_slice(&epistemic_class.to_le_bytes());
    out.push(causal_status);
    out.push(flags);
    out.push(branch_disp);
    out.push(2u8); // 2 channels
    out.extend_from_slice(&16u16.to_le_bytes());
    out.extend_from_slice(&analog_sys.to_le_bytes());
    out.extend_from_slice(&20u64.to_le_bytes());
    out.extend_from_slice(&1u64.to_le_bytes());
    out.extend_from_slice(&1_850_000i64.to_le_bytes());
    let crc = crc32_ieee(&out[0..48]);
    out.extend_from_slice(&crc.to_le_bytes());
    out.extend_from_slice(&arb_rad.to_le_bytes());
    out.extend_from_slice(&(-20i32 as u32).to_le_bytes());
    for d in pred_dim {
        out.extend_from_slice(&(d as u16).to_le_bytes());
    }
    for d in [0i16; 7] {
        out.extend_from_slice(&(d as u16).to_le_bytes());
    }
    out.extend_from_slice(&549i64.to_le_bytes());
    out.extend_from_slice(&100u64.to_le_bytes());
    out.extend_from_slice(&1u64.to_le_bytes());
    out.extend_from_slice(&1u64.to_le_bytes());
    // Channel 0
    out.extend_from_slice(&7u64.to_le_bytes());
    out.extend_from_slice(&2u64.to_le_bytes());
    out.push(2u8);
    out.extend_from_slice(&0x1111u64.to_le_bytes());
    out.extend_from_slice(&0x2222u64.to_le_bytes());
    // Channel 1
    out.extend_from_slice(&ch1_e_num.to_le_bytes());
    out.extend_from_slice(&1u64.to_le_bytes());
    out.push(2u8);
    out.extend_from_slice(&0x3333u64.to_le_bytes());
    out.extend_from_slice(&ch1_anc1.to_le_bytes());
    out
}

#[test]
fn kills_40_of_40_cmos0_bdag_and_edag_mutants() {
    let mut killed = 0usize;

    // =========================================================================
    // GROUP A: 17 inputs of one RegVM compare-and-assert check (named after `Cmos0` SKY130 faults)
    // SKY130 nominal corner (mV): vdd=1800, vtn=450, vtp=450, vOL=150, vIL=600, vIH=1200, vOH=1650
    // =========================================================================
    // First check genuine SKY130 outputHigh (1800 >= 1650 -> vOH < vdd + 1) passes!
    let sky130_valid = build_regvm_bdag(
        &[
            (RV_LOAD_IMM, 1, 0, 0, 1650), // vOH
            (RV_LOAD_IMM, 2, 0, 0, 1800), // genuine full-rail pull-up
            (RV_CMP_LT, 3, 2, 1, 0),      // vOut < vOH ? must be 0
            (RV_LOAD_IMM, 4, 0, 0, 0),
            (RV_ASSERT_EQ, 0, 3, 4, 0),
            (RV_HALT, 0, 0, 0, 0),
        ],
        &[],
    );
    assert!(verify_bdag_alloc(&sky130_valid, VerifyPolicy::default()).is_ok());

    // (label, level or margin, limit). The labels only name the numbers; the program is the same for all.
    let cmos_mutants: &[(&str, u64, u64)] = &[
        ("C1a_nmos_pullup_1stage_1350mV_lt_vOH1650", 1350, 1650),
        ("C1b_nmos_cascade_k2_900mV_metaX", 900, 1650),
        ("C1c_nmos_cascade_k3_450mV_lowBand", 450, 1650),
        ("C1d_pmos_pulldown_450mV_gt_vOL150", 150, 450),
        ("C1e_pmos_cascade_k2_900mV_metaX", 150, 900),
        ("C2a_missing_pullup_highz_floating_0mV", 0, 1650),
        ("C2b_missing_pulldown_floating_1800mV", 150, 1800),
        ("C3a_crowbar_short_midrail_900mV_vs_vOH", 900, 1650),
        ("C3b_crowbar_short_midrail_900mV_vs_vOL", 150, 900),
        ("C4a_collapsed_high_margin_1100_lt_vIH1200", 1100, 1200),
        ("C4b_collapsed_low_margin_vIL100_lt_vOL150", 100, 150),
        ("C4c_brownout_vdd1100_lt_vIH1200", 1100, 1200),
        ("C5a_metastable_input_700mV_forged_high", 700, 1200),
        ("C5b_metastable_input_1100mV_forged_low", 600, 1100),
        ("C6a_dff_clock_overlap_shootthrough", 900, 1650),
        ("C6b_dff_setup_violation_margin_0_lt_50ps", 0, 50),
        ("C6c_dff_hold_violation_margin_10_lt_40ps", 10, 40),
    ];
    assert_eq!(cmos_mutants.len(), 17);
    for &(label, actual_val, required_min) in cmos_mutants {
        // The program asserts `value >= required_min` (i.e. `value < required_min == 0`)
        let certificate = |value: u64| {
            build_regvm_bdag(
                &[
                    (RV_LOAD_IMM, 1, 0, 0, value),
                    (RV_LOAD_IMM, 2, 0, 0, required_min),
                    (RV_CMP_LT, 3, 1, 2, 0),
                    (RV_LOAD_IMM, 4, 0, 0, 0),
                    (RV_ASSERT_EQ, 0, 3, 4, 0),
                    (RV_HALT, 0, 0, 0, 0),
                ],
                &[],
            )
        };
        assert!(
            matches!(
                verify_bdag_alloc(&certificate(actual_val), VerifyPolicy::default()),
                Err(BdagError::RegVmFailed { pc: 4, .. })
            ),
            "the RegVM assert must reject {label}"
        );
        // At the limit the same program passes, so only the comparison decides.
        assert!(
            verify_bdag_alloc(&certificate(required_min), VerifyPolicy::default()).is_ok(),
            "the limit itself must pass: {label}"
        );
        killed += 1;
    }

    // =========================================================================
    // GROUP B: 15 / 15 `Core-BDAG` Soundness, Security & Wire Mutants
    // =========================================================================
    // B1: Corrupted magic bytes
    let mut b1 = sky130_valid.clone();
    b1[0] = b'X';
    assert!(verify_bdag_alloc(&b1, VerifyPolicy::default()).is_err());
    killed += 1;

    // B2: Unsupported wire version (v99)
    let mut b2 = sky130_valid.clone();
    b2[4..8].copy_from_slice(&99u32.to_le_bytes());
    assert!(verify_bdag_alloc(&b2, VerifyPolicy::default()).is_err());
    killed += 1;

    // B3: Corrupted header CRC32
    let mut b3 = sky130_valid.clone();
    b3[44] ^= 0xFF;
    assert!(verify_bdag_alloc(&b3, VerifyPolicy::default()).is_err());
    killed += 1;

    // B4: Trailing garbage bytes appended
    let mut b4 = sky130_valid.clone();
    b4.push(0xDE);
    assert!(verify_bdag_alloc(&b4, VerifyPolicy::default()).is_err());
    killed += 1;

    // B5: Truncated payload
    let b5 = &sky130_valid[..sky130_valid.len() - 4];
    assert!(verify_bdag_alloc(b5, VerifyPolicy::default()).is_err());
    killed += 1;

    // B6: Non-zero declared H_sig tampered
    let mut b6 = sky130_valid.clone();
    b6[48] = 0xAA;
    assert!(verify_bdag_alloc(&b6, VerifyPolicy::default()).is_err());
    killed += 1;

    // B7: Non-zero declared H_cert tampered
    let mut b7 = sky130_valid.clone();
    b7[80] = 0xBB;
    assert!(verify_bdag_alloc(&b7, VerifyPolicy::default()).is_err());
    killed += 1;

    // B8: RegVM divide-by-zero mutant
    let b8 = build_regvm_bdag(
        &[
            (RV_LOAD_IMM, 1, 0, 0, 10),
            (RV_LOAD_IMM, 2, 0, 0, 0),
            (RV_MOD, 0, 1, 2, 0),
            (RV_HALT, 0, 0, 0, 0),
        ],
        &[],
    );
    assert!(verify_bdag_alloc(&b8, VerifyPolicy::default()).is_err());
    killed += 1;

    // B9: RegVM missing HALT terminator
    let b9 = build_regvm_bdag(&[(RV_ADD, 0, 1, 2, 0)], &[]);
    assert!(verify_bdag_alloc(&b9, VerifyPolicy::default()).is_err());
    killed += 1;

    // B10: RegVM invalid register index (>= 16)
    let b10 = build_regvm_bdag(&[(RV_SUB, 16, 0, 0, 0), (RV_HALT, 0, 0, 0, 0)], &[]);
    assert!(verify_bdag_alloc(&b10, VerifyPolicy::default()).is_err());
    killed += 1;

    // B11: Tampered embedded LRAT proof (bad hint -> stage0-lrat-check rejects!)
    let mut bad_lrat = Vec::new();
    bad_lrat.extend_from_slice(&1u32.to_le_bytes());
    bad_lrat.extend_from_slice(&2u32.to_le_bytes());
    bad_lrat.extend_from_slice(&1u16.to_le_bytes());
    bad_lrat.extend_from_slice(&1i32.to_le_bytes());
    bad_lrat.extend_from_slice(&1u16.to_le_bytes());
    bad_lrat.extend_from_slice(&(-1i32).to_le_bytes());
    bad_lrat.extend_from_slice(&[b'a', 3, 0, 1, 0]); // missing hint 2 -> no conflict!
    let b11 = build_regvm_bdag(&[], &bad_lrat);
    assert!(verify_bdag_alloc(&b11, VerifyPolicy::default()).is_err());
    killed += 1;

    // B12: #94 single-component dotted axiom spoof (`«Quot.sound»`)
    let build_single_decl = |decl_kind: u8, name_str: &[u8], expr_extra: Option<Vec<u8>>, conv_op: Option<[u8; 16]>| -> Vec<u8> {
        let mut names = vec![NAME_ANON, NAME_STR];
        names.extend_from_slice(&0u32.to_le_bytes());
        names.extend_from_slice(&(name_str.len() as u16).to_le_bytes());
        names.extend_from_slice(name_str);
        let levels = vec![LEVEL_ZERO];
        let mut exprs = vec![EXPR_SORT];
        exprs.extend_from_slice(&0u32.to_le_bytes());
        let mut n_exprs = 1u32;
        if let Some(ex) = expr_extra {
            exprs.extend_from_slice(&ex);
            n_exprs += 1;
        }
        let mut decls = vec![decl_kind];
        decls.extend_from_slice(&1u32.to_le_bytes());
        decls.extend_from_slice(&0u16.to_le_bytes());
        decls.extend_from_slice(&0u32.to_le_bytes());
        if decl_kind == DECL_THM {
            decls.extend_from_slice(&0u32.to_le_bytes());
            decls.extend_from_slice(&0u32.to_le_bytes());
            decls.extend_from_slice(&(if conv_op.is_some() { 1u32 } else { 0u32 }).to_le_bytes());
        } else if decl_kind == DECL_INDUCTIVE {
            decls.extend_from_slice(&[0, 0, 1, 0, 1, 0, 1, 0, 0, 0]); // num_indices=1, ctors=1, fields=1
        }
        let mut out = Vec::new();
        out.extend_from_slice(&BDAG_MAGIC);
        out.extend_from_slice(&BDAG_VERSION_1.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&2u32.to_le_bytes());
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&n_exprs.to_le_bytes());
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&(if conv_op.is_some() { 1u32 } else { 0u32 }).to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        let crc = crc32_ieee(&out[0..BDAG_HEADER_CRC_OFFSET]);
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&[0u8; 64]);
        out.extend_from_slice(&names);
        out.extend_from_slice(&levels);
        out.extend_from_slice(&exprs);
        out.extend_from_slice(&decls);
        if let Some(c) = conv_op {
            out.extend_from_slice(&c);
        }
        out
    };
    assert!(verify_bdag_alloc(&build_single_decl(DECL_AXIOM, b"Quot.sound", None, None), VerifyPolicy::default()).is_err());
    killed += 1;

    // B13: Custom unsound axiom rejected under default policy
    assert!(verify_bdag_alloc(&build_single_decl(DECL_AXIOM, b"FakePhysicsAxiom", None, None), VerifyPolicy::default()).is_err());
    killed += 1;

    // B14: #102 invalid Expr::Proj on indexed 1-ctor inductive
    let mut proj_ex = vec![EXPR_PROJ];
    proj_ex.extend_from_slice(&1u32.to_le_bytes());
    proj_ex.extend_from_slice(&0u16.to_le_bytes());
    proj_ex.extend_from_slice(&0u32.to_le_bytes());
    assert!(verify_bdag_alloc(&build_single_decl(DECL_INDUCTIVE, b"IdxBox", Some(proj_ex), None), VerifyPolicy::default()).is_err());
    killed += 1;

    // B15: Invalid ConvCert OP_REFL claiming distinct expressions are equal (`lhs=0 != rhs=1`)
    let mut app_ex = vec![EXPR_APP];
    app_ex.extend_from_slice(&0u32.to_le_bytes());
    app_ex.extend_from_slice(&0u32.to_le_bytes());
    let mut bad_refl = [0u8; 16];
    bad_refl[0] = OP_REFL;
    bad_refl[4..8].copy_from_slice(&0u32.to_le_bytes());
    bad_refl[8..12].copy_from_slice(&1u32.to_le_bytes());
    assert!(verify_bdag_alloc(&build_single_decl(DECL_THM, b"BadConv", Some(app_ex), Some(bad_refl)), VerifyPolicy::default()).is_err());
    killed += 1;

    // =========================================================================
    // GROUP C: 8 / 8 `Ext-EDAG` Empirical & Epistemic Mutants
    // =========================================================================
    assert!(verify_edag_slice(&build_edag_bytes(CLASS_A_GREEN, CAUSAL_PROSPECTIVE_PRECOMMITTED, 0b10, BRANCH_QUARANTINED_TENSION, 12, 240_000, [0; 7], 8, 0x4444)).is_ok());

    let edag_mutants = [
        build_edag_bytes(CLASS_A_GREEN, CAUSAL_PROSPECTIVE_PRECOMMITTED, 0b10, BRANCH_QUARANTINED_TENSION, 12, 240_000, [1, 0, 0, 0, 0, 0, 0], 8, 0x4444), // dim mismatch
        build_edag_bytes(CLASS_A_GREEN, CAUSAL_PROSPECTIVE_PRECOMMITTED, 0b11, BRANCH_QUARANTINED_TENSION, 12, 240_000, [0; 7], 8, 0x4444), // vacuous d=0
        build_edag_bytes(CLASS_A_GREEN, CAUSAL_PROSPECTIVE_PRECOMMITTED, 0b10, BRANCH_QUARANTINED_TENSION, 0, 240_000, [0; 7], 8, 0x4444), // zero analog sys
        build_edag_bytes(CLASS_A_GREEN, CAUSAL_RETROSPECTIVE_CANONICAL, 0b10, BRANCH_QUARANTINED_TENSION, 12, 240_000, [0; 7], 8, 0x4444), // retro Class A
        build_edag_bytes(CLASS_A_GREEN, CAUSAL_PROSPECTIVE_PRECOMMITTED, 0b10, BRANCH_QUARANTINED_TENSION, 12, 240_000, [0; 7], 8, 0x2222), // cal overlap
        build_edag_bytes(CLASS_A_GREEN, CAUSAL_PROSPECTIVE_PRECOMMITTED, 0b10, BRANCH_RESOLVED_SINGLE, 12, 240_000, [0; 7], 8, 0x4444), // unquarantined >3s
        build_edag_bytes(CLASS_A_GREEN, CAUSAL_PROSPECTIVE_PRECOMMITTED, 0b10, BRANCH_QUARANTINED_TENSION, 12, 1_850_000, [0; 7], 8, 0x4444), // ArbBall <= 0
        build_edag_bytes(CLASS_A_GREEN, CAUSAL_PROSPECTIVE_PRECOMMITTED, 0b10, BRANCH_QUARANTINED_TENSION, 12, 240_000, [0; 7], 4, 0x4444), // SAVI < 20
    ];
    for (idx, m) in edag_mutants.iter().enumerate() {
        assert!(verify_edag_slice(m).is_err(), "Ext-EDAG mutant #{idx} survived");
        killed += 1;
    }

    assert_eq!(killed, 40, "Expected 40/40 mutants killed");
}
