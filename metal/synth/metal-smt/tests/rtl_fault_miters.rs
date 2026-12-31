//! Exact `metal-smt` miter equivalence checks for the four planted RTL faults
//! (`ctmul_drop_op_valid`, `c0_zeroize_drop_rs2_check`, `mac61_ge_p61_disabled`,
//! `pmpe_tor_disabled`) from `physproof_soc.v`.
//!
//! Each test bit-blasts the exact Verilog-2005 semantics of both the golden module
//! and the faulted module with fully unconstrained symbolic inputs, solves the miter
//! `outputs_gold != outputs_fault` via `metal-smt` (`2WL` CDCL SAT), and independently
//! evaluates the SAT witness in exact reference arithmetic (asserting `gold != fault`).

use std::time::Instant;

use metal_smt::{AigLit, BvExpr, SmtContext, SolveResult};

const P61: u64 = 0x1FFF_FFFF_FFFF_FFFF;

// ===========================================================================
// Reference evaluators matching `silicon/rtl/physproof_soc.v` bit-for-bit
// ===========================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CtMulOut {
    mul_busy: bool,
    mul_stall: bool,
    mul_done: bool,
    early_exit_en: bool,
    next_cycle_cnt: u8,
}

fn ref_pp_ct_mul_ctrl(
    rst_n: bool,
    op_valid: bool,
    op_is_mul: bool,
    op_is_mac61: bool,
    cycle_cnt: u8,
    _rs1_val: u64,
    _rs2_val: u64,
    drop_op_valid: bool,
) -> CtMulOut {
    let op_ct_mul = op_is_mul || op_is_mac61;
    let mul_busy = if drop_op_valid {
        rst_n && op_ct_mul
    } else {
        rst_n && op_valid && op_ct_mul
    };
    let at_final_cycle = (cycle_cnt & 3) == 3;
    let early_exit_en = false;
    let mul_done = mul_busy && at_final_cycle;
    let mul_stall = mul_busy && !mul_done;
    let next_cycle_cnt = if mul_stall {
        (cycle_cnt.wrapping_add(1)) & 3
    } else {
        0
    };
    CtMulOut {
        mul_busy,
        mul_stall,
        mul_done,
        early_exit_en,
        next_cycle_cnt,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Custom0Out {
    is_custom0: bool,
    is_pp_mac61: bool,
    is_pp_zeroize: bool,
    mac61_en: bool,
    zeroize_en: bool,
    illegal_custom0: bool,
}

fn ref_pp_custom0_dec(insn: u32, priv_mode: u8, drop_rs2_check: bool) -> Custom0Out {
    let opcode = insn & 0x7F;
    let funct3 = (insn >> 12) & 0x7;
    let rs2 = (insn >> 20) & 0x1F;
    let fmt = (insn >> 25) & 0x3;
    let funct7 = (insn >> 25) & 0x7F;
    let is_custom0 = opcode == 0x0B;
    let is_pp_mac61 = is_custom0 && funct3 == 0 && fmt == 0;
    let is_pp_zeroize = if drop_rs2_check {
        is_custom0 && funct3 == 1 && funct7 == 0
    } else {
        is_custom0 && funct3 == 1 && funct7 == 0 && rs2 == 0
    };
    let is_mmode = (priv_mode & 3) == 3;
    let mac61_en = is_pp_mac61;
    let zeroize_en = is_pp_zeroize && is_mmode;
    let illegal_custom0 = is_custom0 && !mac61_en && !zeroize_en;
    Custom0Out {
        is_custom0,
        is_pp_mac61,
        is_pp_zeroize,
        mac61_en,
        zeroize_en,
        illegal_custom0,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Mac61Out {
    tag_out: u64,
    verify_ok: bool,
}

fn ref_pp_mac61_unit(
    k1: u64,
    k2: u64,
    msg: u64,
    expected_tag: u64,
    disable_ge_p61: bool,
) -> Mac61Out {
    let k1_m = k1 & P61;
    let k2_m = k2 & P61;
    let msg_m = msg & P61;
    let prod: u128 = (k1_m as u128) * (msg_m as u128) + (k2_m as u128);
    let lo1 = (prod & (P61 as u128)) as u64;
    let hi1 = ((prod >> 61) & u64::MAX as u128) as u64;
    let s1 = lo1.wrapping_add(hi1);
    let lo2 = s1 & P61;
    let hi2 = s1 >> 61;
    let s2 = lo2.wrapping_add(hi2);
    let ge_p61 = if disable_ge_p61 { false } else { s2 >= P61 };
    let tag_out = if ge_p61 { s2.wrapping_sub(P61) } else { s2 };
    let verify_ok = tag_out == expected_tag;
    Mac61Out { tag_out, verify_ok }
}

fn ref_pp_pmp_entry(cfg: u8, prev_addr: u64, cur_addr: u64, pa: u64, tor_disabled: bool) -> bool {
    let amode = (cfg >> 3) & 3;
    let napot_all = (cur_addr & 0x001F_FFFF_FFFF_FFFF) == 0x001F_FFFF_FFFF_FFFF;
    let napot_mask = ((cur_addr ^ cur_addr.wrapping_add(1)) << 2) | 3;
    let napot_hit = if napot_all {
        true
    } else {
        ((pa ^ (cur_addr << 2)) & !napot_mask) == 0
    };
    let tor_hit = ((prev_addr << 2) <= pa) && (pa < (cur_addr << 2));
    let na4_hit = ((pa ^ (cur_addr << 2)) & !3u64) == 0;
    match amode {
        0 => false,
        1 => {
            if tor_disabled {
                false
            } else {
                tor_hit
            }
        }
        2 => na4_hit,
        _ => napot_hit,
    }
}

// ===========================================================================
// Symbolic `metal-smt` circuit encoders
// ===========================================================================

fn sym_ct_mul_ctrl(
    ctx: &mut SmtContext,
    rst_n: AigLit,
    op_valid: AigLit,
    op_is_mul: AigLit,
    op_is_mac61: AigLit,
    cycle_cnt: &BvExpr,
    drop_op_valid: bool,
) -> (AigLit, AigLit, AigLit, AigLit, BvExpr) {
    let op_ct_mul = ctx.bool_or(op_is_mul, op_is_mac61);
    let mul_busy = if drop_op_valid {
        ctx.bool_and(rst_n, op_ct_mul)
    } else {
        let rv = ctx.bool_and(rst_n, op_valid);
        ctx.bool_and(rv, op_ct_mul)
    };
    let three = ctx.bv_const(3, 2);
    let at_final_cycle = ctx.bv_eq(cycle_cnt, &three);
    let early_exit_en = ctx.bool_const(false);
    let mul_done = ctx.bool_and(mul_busy, at_final_cycle);
    let not_done = ctx.bool_not(mul_done);
    let mul_stall = ctx.bool_and(mul_busy, not_done);
    let one = ctx.bv_const(1, 2);
    let zero = ctx.bv_const(0, 2);
    let cyc_inc = ctx.bv_add(cycle_cnt, &one);
    let next_cycle_cnt = ctx.bv_ite(mul_stall, &cyc_inc, &zero);
    (mul_busy, mul_stall, mul_done, early_exit_en, next_cycle_cnt)
}

fn sym_custom0_dec(
    ctx: &mut SmtContext,
    insn: &BvExpr,
    priv_mode: &BvExpr,
    drop_rs2_check: bool,
) -> (AigLit, AigLit, AigLit, AigLit, AigLit, AigLit) {
    let opcode = ctx.bv_extract(insn, 6, 0);
    let funct3 = ctx.bv_extract(insn, 14, 12);
    let rs2 = ctx.bv_extract(insn, 24, 20);
    let fmt = ctx.bv_extract(insn, 26, 25);
    let funct7 = ctx.bv_extract(insn, 31, 25);

    let c_0b = ctx.bv_const(0x0B, 7);
    let c_f3_0 = ctx.bv_const(0, 3);
    let c_f3_1 = ctx.bv_const(1, 3);
    let c_fmt_0 = ctx.bv_const(0, 2);
    let c_f7_0 = ctx.bv_const(0, 7);
    let c_rs2_0 = ctx.bv_const(0, 5);
    let c_mmode = ctx.bv_const(3, 2);

    let is_custom0 = ctx.bv_eq(&opcode, &c_0b);
    let f3_is_0 = ctx.bv_eq(&funct3, &c_f3_0);
    let fmt_is_0 = ctx.bv_eq(&fmt, &c_fmt_0);
    let m1 = ctx.bool_and(is_custom0, f3_is_0);
    let is_pp_mac61 = ctx.bool_and(m1, fmt_is_0);

    let f3_is_1 = ctx.bv_eq(&funct3, &c_f3_1);
    let f7_is_0 = ctx.bv_eq(&funct7, &c_f7_0);
    let z1 = ctx.bool_and(is_custom0, f3_is_1);
    let z2 = ctx.bool_and(z1, f7_is_0);
    let is_pp_zeroize = if drop_rs2_check {
        z2
    } else {
        let rs2_is_0 = ctx.bv_eq(&rs2, &c_rs2_0);
        ctx.bool_and(z2, rs2_is_0)
    };

    let is_mmode = ctx.bv_eq(priv_mode, &c_mmode);
    let mac61_en = is_pp_mac61;
    let zeroize_en = ctx.bool_and(is_pp_zeroize, is_mmode);
    let not_mac = ctx.bool_not(mac61_en);
    let not_z = ctx.bool_not(zeroize_en);
    let ill1 = ctx.bool_and(is_custom0, not_mac);
    let illegal_custom0 = ctx.bool_and(ill1, not_z);

    (
        is_custom0,
        is_pp_mac61,
        is_pp_zeroize,
        mac61_en,
        zeroize_en,
        illegal_custom0,
    )
}

/// Exact 128-bit `(k1_m * msg_m) + k2_m` and 2-stage Mersenne-61 reduction for `pp_mac61_unit`,
/// bit-exact for all 64-bit `(k1, k2, msg, expected_tag)` with zero input restrictions.
fn sym_mac61_unit(
    ctx: &mut SmtContext,
    k1: &BvExpr,
    k2: &BvExpr,
    msg: &BvExpr,
    expected_tag: &BvExpr,
    disable_ge_p61: bool,
) -> (BvExpr, AigLit) {
    let p61_c = ctx.bv_const(P61, 64);
    let k1_m = ctx.bv_and(k1, &p61_c);
    let k2_m = ctx.bv_and(k2, &p61_c);
    let msg_m = ctx.bv_and(msg, &p61_c);

    // Split 61-bit masked values into 32-bit low limb and 29-bit high limb.
    let a0 = ctx.bv_zext(&ctx.bv_extract(&k1_m, 31, 0), 32);
    let a1 = ctx.bv_zext(&ctx.bv_extract(&k1_m, 60, 32), 35);
    let b0 = ctx.bv_zext(&ctx.bv_extract(&msg_m, 31, 0), 32);
    let b1 = ctx.bv_zext(&ctx.bv_extract(&msg_m, 60, 32), 35);

    // Exact partial products (each fits in 64 bits with zero wraparound).
    let p00 = ctx.bv_mul(&a0, &b0);
    let p01 = ctx.bv_mul(&a0, &b1);
    let p10 = ctx.bv_mul(&a1, &b0);
    let p11 = ctx.bv_mul(&a1, &b1);

    // mid = p01 + p10 (< 2^62, fits in 64 bits without carry).
    let mid = ctx.bv_add(&p01, &p10);
    let mid_lo_shl32 = ctx.bv_shl_const(&mid, 32);
    let mid_hi = ctx.bv_lshr_const(&mid, 32);

    // prod_lo = p00 + (mid_lo << 32) + k2_m (with exact 2-stage carry into prod_hi).
    let (lo_a, c1) = ctx.bv_add_with_carry(&p00, &mid_lo_shl32);
    let (prod_lo, c2) = ctx.bv_add_with_carry(&lo_a, &k2_m);

    let zero64 = ctx.bv_const(0, 64);
    let one64 = ctx.bv_const(1, 64);
    let c1_bv = ctx.bv_ite(c1, &one64, &zero64);
    let c2_bv = ctx.bv_ite(c2, &one64, &zero64);
    let hi_a = ctx.bv_add(&p11, &mid_hi);
    let hi_b = ctx.bv_add(&hi_a, &c1_bv);
    let prod_hi = ctx.bv_add(&hi_b, &c2_bv);

    // lo1 = {3'd0, prod[60:0]}, hi1 = prod[124:61] = {prod_hi[60:0], prod_lo[63:61]}
    let lo1 = ctx.bv_and(&prod_lo, &p61_c);
    let hi1_hi = ctx.bv_extract(&prod_hi, 60, 0);
    let hi1_lo = ctx.bv_extract(&prod_lo, 63, 61);
    let hi1 = ctx.bv_concat(&hi1_hi, &hi1_lo);

    let s1 = ctx.bv_add(&lo1, &hi1);
    let lo2 = ctx.bv_and(&s1, &p61_c);
    let hi2 = ctx.bv_lshr_const(&s1, 61);
    let s2 = ctx.bv_add(&lo2, &hi2);

    let ge_p61 = if disable_ge_p61 {
        ctx.bool_const(false)
    } else {
        ctx.bv_uge(&s2, &p61_c)
    };
    let s2_sub = ctx.bv_sub(&s2, &p61_c);
    let tag_out = ctx.bv_ite(ge_p61, &s2_sub, &s2);
    let verify_ok = ctx.bv_eq(&tag_out, expected_tag);
    (tag_out, verify_ok)
}

fn sym_pmp_entry(
    ctx: &mut SmtContext,
    cfg: &BvExpr,
    prev_addr: &BvExpr,
    cur_addr: &BvExpr,
    pa: &BvExpr,
    tor_disabled: bool,
) -> AigLit {
    let amode = ctx.bv_extract(cfg, 4, 3);
    let c_mask53 = ctx.bv_const(0x001F_FFFF_FFFF_FFFF, 64);
    let c_one = ctx.bv_const(1, 64);
    let c_three = ctx.bv_const(3, 64);
    let c_zero = ctx.bv_const(0, 64);

    let cur_lo53 = ctx.bv_and(cur_addr, &c_mask53);
    let napot_all = ctx.bv_eq(&cur_lo53, &c_mask53);

    let cur_plus1 = ctx.bv_add(cur_addr, &c_one);
    let cur_xor = ctx.bv_xor(cur_addr, &cur_plus1);
    let cur_xor_shl2 = ctx.bv_shl_const(&cur_xor, 2);
    let napot_mask = ctx.bv_or(&cur_xor_shl2, &c_three);

    let cur_shl2 = ctx.bv_shl_const(cur_addr, 2);
    let pa_xor_cur = ctx.bv_xor(pa, &cur_shl2);
    let not_napot_mask = ctx.bv_not(&napot_mask);
    let napot_diff = ctx.bv_and(&pa_xor_cur, &not_napot_mask);
    let napot_eq0 = ctx.bv_eq(&napot_diff, &c_zero);
    let napot_hit = ctx.bool_ite(napot_all, ctx.bool_const(true), napot_eq0);

    let prev_shl2 = ctx.bv_shl_const(prev_addr, 2);
    let tor_lo = ctx.bv_ule(&prev_shl2, pa);
    let tor_hi = ctx.bv_ult(pa, &cur_shl2);
    let tor_hit = ctx.bool_and(tor_lo, tor_hi);

    let not_three = ctx.bv_const(!3u64, 64);
    let na4_diff = ctx.bv_and(&pa_xor_cur, &not_three);
    let na4_hit = ctx.bv_eq(&na4_diff, &c_zero);

    let m0 = ctx.bv_eq(&amode, &ctx.bv_const(0, 2));
    let m1 = ctx.bv_eq(&amode, &ctx.bv_const(1, 2));
    let m2 = ctx.bv_eq(&amode, &ctx.bv_const(2, 2));

    let tor_branch = if tor_disabled {
        ctx.bool_const(false)
    } else {
        tor_hit
    };
    let b23 = ctx.bool_ite(m2, na4_hit, napot_hit);
    let b123 = ctx.bool_ite(m1, tor_branch, b23);
    ctx.bool_ite(m0, ctx.bool_const(false), b123)
}

// ===========================================================================
// Exact SAT Miter Tests for All Four Planted Hardware Faults
// ===========================================================================

#[test]
fn miter_1_ctmul_drop_op_valid_sat_witness() {
    let t0 = Instant::now();
    let mut ctx = SmtContext::new();
    let rst_n_v = ctx.bv_var("rst_n", 1);
    let op_valid_v = ctx.bv_var("op_valid", 1);
    let op_is_mul_v = ctx.bv_var("op_is_mul", 1);
    let op_is_mac61_v = ctx.bv_var("op_is_mac61", 1);
    let cycle_cnt = ctx.bv_var("cycle_cnt", 2);
    let _rs1_val = ctx.bv_var("rs1_val", 64);
    let _rs2_val = ctx.bv_var("rs2_val", 64);

    let (gb, gs, gd, ge, gn) = sym_ct_mul_ctrl(
        &mut ctx,
        rst_n_v.bits()[0],
        op_valid_v.bits()[0],
        op_is_mul_v.bits()[0],
        op_is_mac61_v.bits()[0],
        &cycle_cnt,
        false,
    );
    let (fb, fs, fd, fe, fn_) = sym_ct_mul_ctrl(
        &mut ctx,
        rst_n_v.bits()[0],
        op_valid_v.bits()[0],
        op_is_mul_v.bits()[0],
        op_is_mac61_v.bits()[0],
        &cycle_cnt,
        true,
    );

    let d1 = ctx.bool_xor(gb, fb);
    let d2 = ctx.bool_xor(gs, fs);
    let d3 = ctx.bool_xor(gd, fd);
    let d4 = ctx.bool_xor(ge, fe);
    let d5 = ctx.bv_ne(&gn, &fn_);
    let d12 = ctx.bool_or(d1, d2);
    let d34 = ctx.bool_or(d3, d4);
    let d1234 = ctx.bool_or(d12, d34);
    let miter = ctx.bool_or(d1234, d5);
    ctx.assert(miter);

    match ctx.solve() {
        SolveResult::Sat(mdl) => {
            let rst_n = mdl.get_var("rst_n").unwrap() != 0;
            let op_valid = mdl.get_var("op_valid").unwrap() != 0;
            let op_is_mul = mdl.get_var("op_is_mul").unwrap() != 0;
            let op_is_mac61 = mdl.get_var("op_is_mac61").unwrap() != 0;
            let cyc = mdl.get_var("cycle_cnt").unwrap() as u8;
            let rs1 = mdl.get_var("rs1_val").unwrap();
            let rs2 = mdl.get_var("rs2_val").unwrap();

            let gold = ref_pp_ct_mul_ctrl(rst_n, op_valid, op_is_mul, op_is_mac61, cyc, rs1, rs2, false);
            let fault = ref_pp_ct_mul_ctrl(rst_n, op_valid, op_is_mul, op_is_mac61, cyc, rs1, rs2, true);
            assert_ne!(gold, fault, "SAT witness must distinguish golden vs faulted pp_ct_mul_ctrl");
            assert!(rst_n && !op_valid && (op_is_mul || op_is_mac61));
            eprintln!(
                "[MITER-1 SAT] ctmul_drop_op_valid ({:.2} ms): rst_n={} op_valid={} op_is_mul={} op_is_mac61={} cycle_cnt={} | gold={:?} != fault={:?}",
                t0.elapsed().as_secs_f64() * 1000.0,
                rst_n as u8, op_valid as u8, op_is_mul as u8, op_is_mac61 as u8, cyc, gold, fault
            );
        }
        SolveResult::Unsat(_) => panic!("ctmul_drop_op_valid must be SAT"),
    }
}

#[test]
fn miter_2_c0_zeroize_drop_rs2_check_sat_witness() {
    let t0 = Instant::now();
    let mut ctx = SmtContext::new();
    let insn = ctx.bv_var("insn", 32);
    let priv_mode = ctx.bv_var("priv_mode", 2);

    let (g0, g1, g2, g3, g4, g5) = sym_custom0_dec(&mut ctx, &insn, &priv_mode, false);
    let (f0, f1, f2, f3, f4, f5) = sym_custom0_dec(&mut ctx, &insn, &priv_mode, true);

    let d0 = ctx.bool_xor(g0, f0);
    let d1 = ctx.bool_xor(g1, f1);
    let d2 = ctx.bool_xor(g2, f2);
    let d3 = ctx.bool_xor(g3, f3);
    let d4 = ctx.bool_xor(g4, f4);
    let d5 = ctx.bool_xor(g5, f5);
    let a = ctx.bool_or(d0, d1);
    let b = ctx.bool_or(d2, d3);
    let c = ctx.bool_or(d4, d5);
    let ab = ctx.bool_or(a, b);
    let miter = ctx.bool_or(ab, c);
    ctx.assert(miter);

    match ctx.solve() {
        SolveResult::Sat(mdl) => {
            let v_insn = mdl.get_var("insn").unwrap() as u32;
            let v_priv = mdl.get_var("priv_mode").unwrap() as u8;
            let gold = ref_pp_custom0_dec(v_insn, v_priv, false);
            let fault = ref_pp_custom0_dec(v_insn, v_priv, true);
            assert_ne!(gold, fault, "SAT witness must distinguish golden vs faulted pp_custom0_dec");
            assert_eq!(v_insn & 0x7F, 0x0B);
            assert_eq!((v_insn >> 12) & 0x7, 1);
            assert_eq!((v_insn >> 25) & 0x7F, 0);
            assert_ne!((v_insn >> 20) & 0x1F, 0);
            eprintln!(
                "[MITER-2 SAT] c0_zeroize_drop_rs2_check ({:.2} ms): insn=0x{:08X} priv_mode={} (rs2={}) | gold={:?} != fault={:?}",
                t0.elapsed().as_secs_f64() * 1000.0,
                v_insn, v_priv, (v_insn >> 20) & 0x1F, gold, fault
            );
        }
        SolveResult::Unsat(_) => panic!("c0_zeroize_drop_rs2_check must be SAT"),
    }

    // Also find an M-mode witness that specifically corrupts security output `zeroize_en` and `illegal_custom0`
    let mut ctx2 = SmtContext::new();
    let insn2 = ctx2.bv_var("insn", 32);
    let priv2 = ctx2.bv_var("priv_mode", 2);
    let (_g0, _g1, _g2, _g3, gz, gill) = sym_custom0_dec(&mut ctx2, &insn2, &priv2, false);
    let (_f0, _f1, _f2, _f3, fz, fill) = sym_custom0_dec(&mut ctx2, &insn2, &priv2, true);
    let dz = ctx2.bool_xor(gz, fz);
    let dill = ctx2.bool_xor(gill, fill);
    let both = ctx2.bool_and(dz, dill);
    ctx2.assert(both);
    match ctx2.solve() {
        SolveResult::Sat(mdl) => {
            let v_insn = mdl.get_var("insn").unwrap() as u32;
            let v_priv = mdl.get_var("priv_mode").unwrap() as u8;
            let gold = ref_pp_custom0_dec(v_insn, v_priv, false);
            let fault = ref_pp_custom0_dec(v_insn, v_priv, true);
            assert!(!gold.zeroize_en && fault.zeroize_en);
            assert!(gold.illegal_custom0 && !fault.illegal_custom0);
            eprintln!(
                "[MITER-2B SAT (zeroize_en & illegal)] insn=0x{:08X} priv_mode={} (rs2={}) | gold={:?} != fault={:?}",
                v_insn, v_priv, (v_insn >> 20) & 0x1F, gold, fault
            );
        }
        SolveResult::Unsat(_) => panic!("c0_zeroize_drop_rs2_check M-mode must be SAT"),
    }
}

#[test]
fn miter_3_mac61_ge_p61_disabled_sat_witness() {
    let t0 = Instant::now();
    let mut ctx = SmtContext::new();
    let k1 = ctx.bv_var("k1", 64);
    let k2 = ctx.bv_var("k2", 64);
    let msg = ctx.bv_var("msg", 64);
    let exp = ctx.bv_var("expected_tag", 64);

    let (g_tag, g_ok) = sym_mac61_unit(&mut ctx, &k1, &k2, &msg, &exp, false);
    let (f_tag, f_ok) = sym_mac61_unit(&mut ctx, &k1, &k2, &msg, &exp, true);

    let d_tag = ctx.bv_ne(&g_tag, &f_tag);
    let d_ok = ctx.bool_xor(g_ok, f_ok);
    let miter = ctx.bool_or(d_tag, d_ok);
    ctx.assert(miter);

    match ctx.solve() {
        SolveResult::Sat(mdl) => {
            let vk1 = mdl.get_var("k1").unwrap();
            let vk2 = mdl.get_var("k2").unwrap();
            let vmsg = mdl.get_var("msg").unwrap();
            let vexp = mdl.get_var("expected_tag").unwrap();
            let gold = ref_pp_mac61_unit(vk1, vk2, vmsg, vexp, false);
            let fault = ref_pp_mac61_unit(vk1, vk2, vmsg, vexp, true);
            assert_eq!(mdl.eval_bv(&g_tag), gold.tag_out, "symbolic encoder must match u128 ref (gold)");
            assert_eq!(mdl.eval_bv(&f_tag), fault.tag_out, "symbolic encoder must match u128 ref (fault)");
            assert_ne!(gold, fault, "SAT witness must distinguish golden vs faulted pp_mac61_unit");
            assert_eq!(gold.tag_out, 0, "golden canonical reduction maps P61 -> 0");
            assert_eq!(fault.tag_out, P61, "faulted pp_mac61_unit leaks non-canonical P61");
            eprintln!(
                "[MITER-3 SAT] mac61_ge_p61_disabled ({:.2} ms): k1=0x{:016X} k2=0x{:016X} msg=0x{:016X} exp=0x{:016X} | gold={:?} != fault={:?} | stats={:?}",
                t0.elapsed().as_secs_f64() * 1000.0,
                vk1, vk2, vmsg, vexp, gold, fault, mdl.stats()
            );
        }
        SolveResult::Unsat(_) => panic!("mac61_ge_p61_disabled must be SAT"),
    }

    // Also find a witness where BOTH `tag_out` AND `verify_ok` diverge (gold accepts tag=0, fault rejects)
    let mut ctx2 = SmtContext::new();
    let k1_2 = ctx2.bv_var("k1", 64);
    let k2_2 = ctx2.bv_var("k2", 64);
    let msg_2 = ctx2.bv_var("msg", 64);
    let exp_2 = ctx2.bv_var("expected_tag", 64);
    let (g_tag2, g_ok2) = sym_mac61_unit(&mut ctx2, &k1_2, &k2_2, &msg_2, &exp_2, false);
    let (f_tag2, f_ok2) = sym_mac61_unit(&mut ctx2, &k1_2, &k2_2, &msg_2, &exp_2, true);
    let d_tag2 = ctx2.bv_ne(&g_tag2, &f_tag2);
    let d_ok2 = ctx2.bool_xor(g_ok2, f_ok2);
    let both2 = ctx2.bool_and(d_tag2, d_ok2);
    ctx2.assert(both2);
    match ctx2.solve() {
        SolveResult::Sat(mdl) => {
            let vk1 = mdl.get_var("k1").unwrap();
            let vk2 = mdl.get_var("k2").unwrap();
            let vmsg = mdl.get_var("msg").unwrap();
            let vexp = mdl.get_var("expected_tag").unwrap();
            let gold = ref_pp_mac61_unit(vk1, vk2, vmsg, vexp, false);
            let fault = ref_pp_mac61_unit(vk1, vk2, vmsg, vexp, true);
            assert_eq!(mdl.eval_bv(&g_tag2), gold.tag_out);
            assert_eq!(mdl.eval_bv(&f_tag2), fault.tag_out);
            assert_ne!(gold.tag_out, fault.tag_out);
            assert_ne!(gold.verify_ok, fault.verify_ok);
            eprintln!(
                "[MITER-3B SAT (tag_out & verify_ok)] k1=0x{:016X} k2=0x{:016X} msg=0x{:016X} exp=0x{:016X} | gold={:?} != fault={:?}",
                vk1, vk2, vmsg, vexp, gold, fault
            );
        }
        SolveResult::Unsat(_) => panic!("mac61_ge_p61_disabled (tag_out & verify_ok) must be SAT"),
    }

    // Cross-check the 128-bit limb encoder on carry-propagation corners against exact u128 arithmetic
    for &(ck1, ck2, cmsg) in &[
        (7u64, 13u64, 42u64),
        (P61, P61, P61),
        (P61 - 1, P61 - 1, P61 - 1),
        (P61 - 1, P61, P61),
        (0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF),
        (1, 0, P61),
        (0x1234_5678_9ABC_DEF1, 0x1111_2222_3333_4444, 0x1FED_CBA9_8765_4321),
    ] {
        let mut cctx = SmtContext::new();
        let sk1 = cctx.bv_const(ck1, 64);
        let sk2 = cctx.bv_const(ck2, 64);
        let smsg = cctx.bv_const(cmsg, 64);
        let ref_g = ref_pp_mac61_unit(ck1, ck2, cmsg, 0, false);
        let ref_f = ref_pp_mac61_unit(ck1, ck2, cmsg, 0, true);
        let sexp = cctx.bv_const(ref_g.tag_out, 64);
        let (st_g, sok_g) = sym_mac61_unit(&mut cctx, &sk1, &sk2, &smsg, &sexp, false);
        let (st_f, _sok_f) = sym_mac61_unit(&mut cctx, &sk1, &sk2, &smsg, &sexp, true);
        assert_eq!(st_g.as_const(), Some(ref_g.tag_out), "gold const mismatch for ({ck1:#x}, {ck2:#x}, {cmsg:#x})");
        assert_eq!(st_f.as_const(), Some(ref_f.tag_out), "fault const mismatch for ({ck1:#x}, {ck2:#x}, {cmsg:#x})");
        assert_eq!(sok_g.const_bool(), Some(true));
    }
}

#[test]
fn miter_4_pmpe_tor_disabled_sat_witness() {
    let t0 = Instant::now();
    let mut ctx = SmtContext::new();
    let cfg = ctx.bv_var("cfg", 8);
    let prev_addr = ctx.bv_var("prev_addr", 64);
    let cur_addr = ctx.bv_var("cur_addr", 64);
    let pa = ctx.bv_var("pa", 64);

    let g_matched = sym_pmp_entry(&mut ctx, &cfg, &prev_addr, &cur_addr, &pa, false);
    let f_matched = sym_pmp_entry(&mut ctx, &cfg, &prev_addr, &cur_addr, &pa, true);
    let miter = ctx.bool_xor(g_matched, f_matched);
    ctx.assert(miter);

    match ctx.solve() {
        SolveResult::Sat(mdl) => {
            let vcfg = mdl.get_var("cfg").unwrap() as u8;
            let vprev = mdl.get_var("prev_addr").unwrap();
            let vcur = mdl.get_var("cur_addr").unwrap();
            let vpa = mdl.get_var("pa").unwrap();

            let gold = ref_pp_pmp_entry(vcfg, vprev, vcur, vpa, false);
            let fault = ref_pp_pmp_entry(vcfg, vprev, vcur, vpa, true);
            assert!(gold && !fault, "SAT witness must satisfy gold=true, fault=false");
            assert_eq!((vcfg >> 3) & 3, 1, "amode must be TOR (2'b01)");
            assert!((vprev << 2) <= vpa && vpa < (vcur << 2));
            eprintln!(
                "[MITER-4 SAT] pmpe_tor_disabled ({:.2} ms): cfg=0x{:02X} prev_addr=0x{:016X} cur_addr=0x{:016X} pa=0x{:016X} | gold={} != fault={}",
                t0.elapsed().as_secs_f64() * 1000.0,
                vcfg, vprev, vcur, vpa, gold, fault
            );
        }
        SolveResult::Unsat(_) => panic!("pmpe_tor_disabled must be SAT"),
    }
}

/// Self-checks of the symbolic miter encoders: golden vs golden is UNSAT with verified LRAT proofs.
#[test]
fn miter_self_equivalence_unsat_lrat_checks() {
    // pp_ct_mul_ctrl self-equivalence
    {
        let mut ctx = SmtContext::new();
        let r = ctx.bv_var("rst_n", 1);
        let v = ctx.bv_var("op_valid", 1);
        let m = ctx.bv_var("op_is_mul", 1);
        let mc = ctx.bv_var("op_is_mac61", 1);
        let c = ctx.bv_var("cycle_cnt", 2);
        let (a0, a1, a2, a3, a4) = sym_ct_mul_ctrl(&mut ctx, r.bits()[0], v.bits()[0], m.bits()[0], mc.bits()[0], &c, false);
        let (b0, b1, b2, b3, b4) = sym_ct_mul_ctrl(&mut ctx, r.bits()[0], v.bits()[0], m.bits()[0], mc.bits()[0], &c, false);
        let d0 = ctx.bool_xor(a0, b0);
        let d1 = ctx.bool_xor(a1, b1);
        let d2 = ctx.bool_xor(a2, b2);
        let d3 = ctx.bool_xor(a3, b3);
        let d4 = ctx.bv_ne(&a4, &b4);
        let x = ctx.bool_or(d0, d1);
        let y = ctx.bool_or(d2, d3);
        let xy = ctx.bool_or(x, y);
        let diff = ctx.bool_or(xy, d4);
        ctx.assert(diff);
        match ctx.solve() {
            SolveResult::Unsat(cert) => {
                cert.verify().expect("ctmul self-equiv slice LRAT");
                cert.verify_binary().expect("ctmul self-equiv binary LRAT");
            }
            SolveResult::Sat(_) => panic!("golden pp_ct_mul_ctrl must be self-equivalent"),
        }
    }
    // pp_custom0_dec self-equivalence
    {
        let mut ctx = SmtContext::new();
        let insn = ctx.bv_var("insn", 32);
        let priv_mode = ctx.bv_var("priv_mode", 2);
        let (a0, a1, a2, a3, a4, a5) = sym_custom0_dec(&mut ctx, &insn, &priv_mode, false);
        let (b0, b1, b2, b3, b4, b5) = sym_custom0_dec(&mut ctx, &insn, &priv_mode, false);
        let d0 = ctx.bool_xor(a0, b0);
        let d1 = ctx.bool_xor(a1, b1);
        let d2 = ctx.bool_xor(a2, b2);
        let d3 = ctx.bool_xor(a3, b3);
        let d4 = ctx.bool_xor(a4, b4);
        let d5 = ctx.bool_xor(a5, b5);
        let x = ctx.bool_or(d0, d1);
        let y = ctx.bool_or(d2, d3);
        let z = ctx.bool_or(d4, d5);
        let xy = ctx.bool_or(x, y);
        let diff = ctx.bool_or(xy, z);
        ctx.assert(diff);
        match ctx.solve() {
            SolveResult::Unsat(cert) => {
                cert.verify().expect("custom0 self-equiv slice LRAT");
                cert.verify_binary().expect("custom0 self-equiv binary LRAT");
            }
            SolveResult::Sat(_) => panic!("golden pp_custom0_dec must be self-equivalent"),
        }
    }
    // pp_pmp_entry self-equivalence
    {
        let mut ctx = SmtContext::new();
        let cfg = ctx.bv_var("cfg", 8);
        let prev = ctx.bv_var("prev_addr", 64);
        let cur = ctx.bv_var("cur_addr", 64);
        let pa = ctx.bv_var("pa", 64);
        let a = sym_pmp_entry(&mut ctx, &cfg, &prev, &cur, &pa, false);
        let b = sym_pmp_entry(&mut ctx, &cfg, &prev, &cur, &pa, false);
        let diff = ctx.bool_xor(a, b);
        ctx.assert(diff);
        match ctx.solve() {
            SolveResult::Unsat(cert) => {
                cert.verify().expect("pmp_entry self-equiv slice LRAT");
                cert.verify_binary().expect("pmp_entry self-equiv binary LRAT");
            }
            SolveResult::Sat(_) => panic!("golden pp_pmp_entry must be self-equivalent"),
        }
    }
    // pp_mac61_unit self-equivalence (full 128-bit symbolic multiplier + Mersenne fold!)
    {
        let mut ctx = SmtContext::new();
        let k1 = ctx.bv_var("k1", 64);
        let k2 = ctx.bv_var("k2", 64);
        let msg = ctx.bv_var("msg", 64);
        let exp = ctx.bv_var("expected_tag", 64);
        let (gt, go) = sym_mac61_unit(&mut ctx, &k1, &k2, &msg, &exp, false);
        let (ft, fo) = sym_mac61_unit(&mut ctx, &k1, &k2, &msg, &exp, false);
        let dt = ctx.bv_ne(&gt, &ft);
        let do_ = ctx.bool_xor(go, fo);
        let diff = ctx.bool_or(dt, do_);
        ctx.assert(diff);
        match ctx.solve() {
            SolveResult::Unsat(cert) => {
                cert.verify().expect("mac61 self-equiv slice LRAT");
                cert.verify_binary().expect("mac61 self-equiv binary LRAT");
            }
            SolveResult::Sat(_) => panic!("golden pp_mac61_unit must be self-equivalent"),
        }
    }
}
