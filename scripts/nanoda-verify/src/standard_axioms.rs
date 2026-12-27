//! Checks that `propext`, `Classical.choice` and `Quot.sound` state what they state in Lean. The kernel accepts any type
//! for an axiom, so a file could declare `axiom propext : False`. Same code as in `physproof-live/crates/physproof-kernel`.

use nanoda_lib::env::{Declar, DeclarInfo};
use nanoda_lib::expr::Expr;
use nanoda_lib::level::Level;
use nanoda_lib::name::Name;
use nanoda_lib::util::{ExportFile, ExprPtr, LevelPtr, NamePtr, TcCtx};

enum NameSeg {
    Str(String),
    Num,
}

fn collect_name_segments<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, mut ptr: NamePtr<'t>) -> Vec<NameSeg> {
    let mut rev = Vec::new();
    loop {
        match ctx.read_name(ptr) {
            Name::Anon => break,
            Name::Str(pre, s, _) => {
                rev.push(NameSeg::Str(ctx.read_string(s).as_ref().to_string()));
                ptr = pre;
            }
            Name::Num(pre, _, _) => {
                rev.push(NameSeg::Num);
                ptr = pre;
            }
        }
    }
    rev.reverse();
    rev
}

fn name_matches_str_path<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, ptr: NamePtr<'t>, expected: &[&str]) -> bool {
    let segs = collect_name_segments(ctx, ptr);
    if segs.len() != expected.len() {
        return false;
    }
    segs.iter().zip(expected.iter()).all(|(seg, &exp)| matches!(seg, NameSeg::Str(s) if s == exp))
}

fn is_level_zero<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, l: LevelPtr<'t>) -> bool {
    matches!(ctx.read_level(l), Level::Zero)
}

fn is_level_one<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, l: LevelPtr<'t>) -> bool {
    match ctx.read_level(l) {
        Level::Succ(pred, _) => is_level_zero(ctx, pred),
        _ => false,
    }
}

fn is_level_param<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, l: LevelPtr<'t>, expected: LevelPtr<'t>) -> bool {
    match (ctx.read_level(l), ctx.read_level(expected)) {
        (Level::Param(a, _), Level::Param(b, _)) => a == b,
        _ => false,
    }
}

fn is_sort_zero<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, e: ExprPtr<'t>) -> bool {
    matches!(ctx.read_expr(e), Expr::Sort { level, .. } if is_level_zero(ctx, level))
}

fn is_sort_param<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, e: ExprPtr<'t>, u: LevelPtr<'t>) -> bool {
    matches!(ctx.read_expr(e), Expr::Sort { level, .. } if is_level_param(ctx, level, u))
}

fn is_var<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, e: ExprPtr<'t>, idx: u16) -> bool {
    matches!(ctx.read_expr(e), Expr::Var { dbj_idx, .. } if dbj_idx == idx)
}

fn as_pi<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, e: ExprPtr<'t>) -> Option<(ExprPtr<'t>, ExprPtr<'t>)> {
    match ctx.read_expr(e) {
        Expr::Pi { binder_type, body, .. } => Some((binder_type, body)),
        _ => None,
    }
}

fn as_app<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, e: ExprPtr<'t>) -> Option<(ExprPtr<'t>, ExprPtr<'t>)> {
    match ctx.read_expr(e) {
        Expr::App { fun, arg, .. } => Some((fun, arg)),
        _ => None,
    }
}

fn as_const_apps<'t, 'p: 't>(
    ctx: &TcCtx<'t, 'p>,
    mut e: ExprPtr<'t>,
) -> Option<(NamePtr<'t>, Vec<LevelPtr<'t>>, Vec<ExprPtr<'t>>)> {
    let mut args = Vec::new();
    while let Some((fun, arg)) = as_app(ctx, e) {
        args.push(arg);
        e = fun;
    }
    args.reverse();
    match ctx.read_expr(e) {
        Expr::Const { name, levels, .. } => {
            let lvls = ctx.read_levels(levels).to_vec();
            Some((name, lvls, args))
        }
        _ => None,
    }
}

fn is_rel_type<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, e: ExprPtr<'t>, left_var: u16, right_var: u16) -> bool {
    let Some((t1, b1)) = as_pi(ctx, e) else { return false };
    let Some((t2, b2)) = as_pi(ctx, b1) else { return false };
    is_var(ctx, t1, left_var) && is_var(ctx, t2, right_var) && is_sort_zero(ctx, b2)
}

fn is_const_eq_app<'t, 'p: 't>(
    ctx: &TcCtx<'t, 'p>,
    e: ExprPtr<'t>,
    check_lvl: impl FnOnce(&TcCtx<'t, 'p>, LevelPtr<'t>) -> bool,
) -> Option<(ExprPtr<'t>, ExprPtr<'t>, ExprPtr<'t>)> {
    let (name, lvls, args) = as_const_apps(ctx, e)?;
    if !name_matches_str_path(ctx, name, &["Eq"]) || lvls.len() != 1 || args.len() != 3 {
        return None;
    }
    if !check_lvl(ctx, lvls[0]) {
        return None;
    }
    Some((args[0], args[1], args[2]))
}

fn is_const_iff_app<'t, 'p: 't>(ctx: &TcCtx<'t, 'p>, e: ExprPtr<'t>) -> Option<(ExprPtr<'t>, ExprPtr<'t>)> {
    let (name, lvls, args) = as_const_apps(ctx, e)?;
    if !name_matches_str_path(ctx, name, &["Iff"]) || !lvls.is_empty() || args.len() != 2 {
        return None;
    }
    Some((args[0], args[1]))
}

fn is_const_nonempty_app<'t, 'p: 't>(
    ctx: &TcCtx<'t, 'p>,
    e: ExprPtr<'t>,
    u: LevelPtr<'t>,
) -> Option<ExprPtr<'t>> {
    let (name, lvls, args) = as_const_apps(ctx, e)?;
    if !name_matches_str_path(ctx, name, &["Nonempty"]) || lvls.len() != 1 || args.len() != 1 {
        return None;
    }
    if !is_level_param(ctx, lvls[0], u) {
        return None;
    }
    Some(args[0])
}

fn is_const_quot_app<'t, 'p: 't>(
    ctx: &TcCtx<'t, 'p>,
    e: ExprPtr<'t>,
    u: LevelPtr<'t>,
) -> Option<(ExprPtr<'t>, ExprPtr<'t>)> {
    let (name, lvls, args) = as_const_apps(ctx, e)?;
    if !name_matches_str_path(ctx, name, &["Quot"]) || lvls.len() != 1 || args.len() != 2 {
        return None;
    }
    if !is_level_param(ctx, lvls[0], u) {
        return None;
    }
    Some((args[0], args[1]))
}

fn is_const_quot_mk_app<'t, 'p: 't>(
    ctx: &TcCtx<'t, 'p>,
    e: ExprPtr<'t>,
    u: LevelPtr<'t>,
) -> Option<(ExprPtr<'t>, ExprPtr<'t>, ExprPtr<'t>)> {
    let (name, lvls, args) = as_const_apps(ctx, e)?;
    if !name_matches_str_path(ctx, name, &["Quot", "mk"]) || lvls.len() != 1 || args.len() != 3 {
        return None;
    }
    if !is_level_param(ctx, lvls[0], u) {
        return None;
    }
    Some((args[0], args[1], args[2]))
}

fn find_single_decl_by_path<'a, 't, 'p: 't>(
    export_file: &'a ExportFile<'p>,
    ctx: &TcCtx<'t, 'p>,
    path: &[&str],
) -> Option<(NamePtr<'p>, &'a Declar<'p>)> {
    let mut found = None;
    for (ptr, decl) in export_file.declars.iter() {
        if name_matches_str_path(ctx, *ptr, path) {
            if found.is_some() {
                return None;
            }
            found = Some((*ptr, decl));
        }
    }
    found
}

fn verify_canonical_eq_inductive<'t, 'p: 't>(export_file: &ExportFile<'p>, ctx: &TcCtx<'t, 'p>) -> bool {
    let Some((ind_ptr, Declar::Inductive(_))) = find_single_decl_by_path(export_file, ctx, &["Eq"]) else {
        return false;
    };
    let ind_info = export_file.declars.get(&ind_ptr).unwrap().info();
    let uparams = ctx.read_levels(ind_info.uparams);
    if uparams.len() != 1 {
        return false;
    }
    let u = uparams[0];
    // Eq.{u} : Sort u -> #0 -> #1 -> Prop
    let Some((t0, b0)) = as_pi(ctx, ind_info.ty) else { return false };
    if !is_sort_param(ctx, t0, u) || !is_rel_type(ctx, b0, 0, 1) {
        return false;
    }
    // Strictly 1 constructor targeting Eq: Eq.refl.{u} : Sort u -> #0 -> Eq.{u} #1 #0 #0
    let mut ctors = Vec::new();
    for (_, decl) in export_file.declars.iter() {
        if let Declar::Constructor(c) = decl {
            if c.inductive_name == ind_ptr {
                ctors.push(c);
            }
        }
    }
    if ctors.len() != 1 {
        return false;
    }
    let c = ctors[0];
    if !name_matches_str_path(ctx, c.info.name, &["Eq", "refl"]) || c.num_params != 2 || c.num_fields != 0 {
        return false;
    }
    let c_ups = ctx.read_levels(c.info.uparams);
    if c_ups.len() != 1 {
        return false;
    }
    let cu = c_ups[0];
    let Some((ct0, cb0)) = as_pi(ctx, c.info.ty) else { return false };
    let Some((ct1, cb1)) = as_pi(ctx, cb0) else { return false };
    if !is_sort_param(ctx, ct0, cu) || !is_var(ctx, ct1, 0) {
        return false;
    }
    let Some((eq_ty, eq_l, eq_r)) = is_const_eq_app(ctx, cb1, |ctx, l| is_level_param(ctx, l, cu)) else {
        return false;
    };
    is_var(ctx, eq_ty, 1) && is_var(ctx, eq_l, 0) && is_var(ctx, eq_r, 0)
}

fn verify_canonical_iff_inductive<'t, 'p: 't>(export_file: &ExportFile<'p>, ctx: &TcCtx<'t, 'p>) -> bool {
    let Some((ind_ptr, Declar::Inductive(_))) = find_single_decl_by_path(export_file, ctx, &["Iff"]) else {
        return false;
    };
    let ind_info = export_file.declars.get(&ind_ptr).unwrap().info();
    if !ctx.read_levels(ind_info.uparams).is_empty() {
        return false;
    }
    // Iff : Prop -> Prop -> Prop
    let Some((t0, b0)) = as_pi(ctx, ind_info.ty) else { return false };
    let Some((t1, b1)) = as_pi(ctx, b0) else { return false };
    if !is_sort_zero(ctx, t0) || !is_sort_zero(ctx, t1) || !is_sort_zero(ctx, b1) {
        return false;
    }
    // Strictly 1 constructor: Iff.intro : Prop -> Prop -> (#1 -> #1) -> (#1 -> #3) -> Iff #3 #2
    let mut ctors = Vec::new();
    for (_, decl) in export_file.declars.iter() {
        if let Declar::Constructor(c) = decl {
            if c.inductive_name == ind_ptr {
                ctors.push(c);
            }
        }
    }
    if ctors.len() != 1 {
        return false;
    }
    let c = ctors[0];
    if !name_matches_str_path(ctx, c.info.name, &["Iff", "intro"])
        || c.num_params != 2
        || c.num_fields != 2
        || !ctx.read_levels(c.info.uparams).is_empty()
    {
        return false;
    }
    let Some((ct0, cb0)) = as_pi(ctx, c.info.ty) else { return false };
    let Some((ct1, cb1)) = as_pi(ctx, cb0) else { return false };
    let Some((ct2, cb2)) = as_pi(ctx, cb1) else { return false };
    let Some((ct3, cb3)) = as_pi(ctx, cb2) else { return false };
    if !is_sort_zero(ctx, ct0) || !is_sort_zero(ctx, ct1) {
        return false;
    }
    let Some((mp_a, mp_b)) = as_pi(ctx, ct2) else { return false };
    let Some((mpr_b, mpr_a)) = as_pi(ctx, ct3) else { return false };
    if !(is_var(ctx, mp_a, 1) && is_var(ctx, mp_b, 1) && is_var(ctx, mpr_b, 1) && is_var(ctx, mpr_a, 3)) {
        return false;
    }
    let Some((iff_a, iff_b)) = is_const_iff_app(ctx, cb3) else { return false };
    is_var(ctx, iff_a, 3) && is_var(ctx, iff_b, 2)
}

fn verify_canonical_nonempty_inductive<'t, 'p: 't>(export_file: &ExportFile<'p>, ctx: &TcCtx<'t, 'p>) -> bool {
    let Some((ind_ptr, Declar::Inductive(_))) = find_single_decl_by_path(export_file, ctx, &["Nonempty"]) else {
        return false;
    };
    let ind_info = export_file.declars.get(&ind_ptr).unwrap().info();
    let uparams = ctx.read_levels(ind_info.uparams);
    if uparams.len() != 1 {
        return false;
    }
    let u = uparams[0];
    // Nonempty.{u} : Sort u -> Prop
    let Some((t0, b0)) = as_pi(ctx, ind_info.ty) else { return false };
    if !is_sort_param(ctx, t0, u) || !is_sort_zero(ctx, b0) {
        return false;
    }
    let mut ctors = Vec::new();
    for (_, decl) in export_file.declars.iter() {
        if let Declar::Constructor(c) = decl {
            if c.inductive_name == ind_ptr {
                ctors.push(c);
            }
        }
    }
    if ctors.len() != 1 {
        return false;
    }
    let c = ctors[0];
    if !name_matches_str_path(ctx, c.info.name, &["Nonempty", "intro"]) || c.num_params != 1 || c.num_fields != 1 {
        return false;
    }
    let c_ups = ctx.read_levels(c.info.uparams);
    if c_ups.len() != 1 {
        return false;
    }
    let cu = c_ups[0];
    let Some((ct0, cb0)) = as_pi(ctx, c.info.ty) else { return false };
    let Some((ct1, cb1)) = as_pi(ctx, cb0) else { return false };
    if !is_sort_param(ctx, ct0, cu) || !is_var(ctx, ct1, 0) {
        return false;
    }
    let Some(ne_arg) = is_const_nonempty_app(ctx, cb1, cu) else { return false };
    is_var(ctx, ne_arg, 1)
}

fn verify_canonical_quot_decls<'t, 'p: 't>(export_file: &ExportFile<'p>, ctx: &TcCtx<'t, 'p>) -> bool {
    let Some((_, Declar::Quot { info: q_info })) = find_single_decl_by_path(export_file, ctx, &["Quot"]) else {
        return false;
    };
    let q_ups = ctx.read_levels(q_info.uparams);
    if q_ups.len() != 1 {
        return false;
    }
    let qu = q_ups[0];
    let Some((qt0, qb0)) = as_pi(ctx, q_info.ty) else { return false };
    let Some((qt1, qb1)) = as_pi(ctx, qb0) else { return false };
    if !is_sort_param(ctx, qt0, qu) || !is_rel_type(ctx, qt1, 0, 1) || !is_sort_param(ctx, qb1, qu) {
        return false;
    }

    let Some((_, Declar::Quot { info: mk_info })) = find_single_decl_by_path(export_file, ctx, &["Quot", "mk"]) else {
        return false;
    };
    let mk_ups = ctx.read_levels(mk_info.uparams);
    if mk_ups.len() != 1 {
        return false;
    }
    let mu = mk_ups[0];
    let Some((mt0, mb0)) = as_pi(ctx, mk_info.ty) else { return false };
    let Some((mt1, mb1)) = as_pi(ctx, mb0) else { return false };
    let Some((mt2, mb2)) = as_pi(ctx, mb1) else { return false };
    if !is_sort_param(ctx, mt0, mu) || !is_rel_type(ctx, mt1, 0, 1) || !is_var(ctx, mt2, 1) {
        return false;
    }
    let Some((qa, qr)) = is_const_quot_app(ctx, mb2, mu) else { return false };
    is_var(ctx, qa, 2) && is_var(ctx, qr, 1)
}

/// Whether the axiom is one of Lean's three standard ones by its type, and the types that it names are Lean's too.
pub fn is_canonical_standard_axiom<'t, 'p: 't>(
    export_file: &ExportFile<'p>,
    ctx: &TcCtx<'t, 'p>,
    info: &DeclarInfo<'p>,
) -> bool {
    if name_matches_str_path(ctx, info.name, &["propext"]) {
        if !ctx.read_levels(info.uparams).is_empty() {
            return false;
        }
        // propext : ∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b
        let Some((t0, b0)) = as_pi(ctx, info.ty) else { return false };
        let Some((t1, b1)) = as_pi(ctx, b0) else { return false };
        let Some((t2, b2)) = as_pi(ctx, b1) else { return false };
        if !is_sort_zero(ctx, t0) || !is_sort_zero(ctx, t1) {
            return false;
        }
        let Some((ia, ib)) = is_const_iff_app(ctx, t2) else { return false };
        if !is_var(ctx, ia, 1) || !is_var(ctx, ib, 0) {
            return false;
        }
        let Some((eq_ty, eq_l, eq_r)) = is_const_eq_app(ctx, b2, is_level_one) else { return false };
        if !(is_sort_zero(ctx, eq_ty) && is_var(ctx, eq_l, 2) && is_var(ctx, eq_r, 1)) {
            return false;
        }
        return verify_canonical_iff_inductive(export_file, ctx)
            && verify_canonical_eq_inductive(export_file, ctx);
    }

    if name_matches_str_path(ctx, info.name, &["Classical", "choice"]) {
        let uparams = ctx.read_levels(info.uparams);
        if uparams.len() != 1 {
            return false;
        }
        let u = uparams[0];
        // Classical.choice.{u} : ∀ {α : Sort u}, Nonempty.{u} α → α
        let Some((t0, b0)) = as_pi(ctx, info.ty) else { return false };
        let Some((t1, b1)) = as_pi(ctx, b0) else { return false };
        if !is_sort_param(ctx, t0, u) || !is_var(ctx, b1, 1) {
            return false;
        }
        let Some(ne_arg) = is_const_nonempty_app(ctx, t1, u) else { return false };
        if !is_var(ctx, ne_arg, 0) {
            return false;
        }
        return verify_canonical_nonempty_inductive(export_file, ctx);
    }

    if name_matches_str_path(ctx, info.name, &["Quot", "sound"]) {
        let uparams = ctx.read_levels(info.uparams);
        if uparams.len() != 1 {
            return false;
        }
        let u = uparams[0];
        // Quot.sound.{u} : ∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b)
        let Some((t0, b0)) = as_pi(ctx, info.ty) else { return false };
        let Some((t1, b1)) = as_pi(ctx, b0) else { return false };
        let Some((t2, b2)) = as_pi(ctx, b1) else { return false };
        let Some((t3, b3)) = as_pi(ctx, b2) else { return false };
        let Some((t4, b4)) = as_pi(ctx, b3) else { return false };
        if !is_sort_param(ctx, t0, u)
            || !is_rel_type(ctx, t1, 0, 1)
            || !is_var(ctx, t2, 1)
            || !is_var(ctx, t3, 2)
        {
            return false;
        }
        let Some((rab_f, rab_b)) = as_app(ctx, t4) else { return false };
        let Some((rab_r, rab_a)) = as_app(ctx, rab_f) else { return false };
        if !(is_var(ctx, rab_r, 2) && is_var(ctx, rab_a, 1) && is_var(ctx, rab_b, 0)) {
            return false;
        }
        let Some((eq_ty, eq_l, eq_r)) =
            is_const_eq_app(ctx, b4, |ctx, l| is_level_param(ctx, l, u))
        else {
            return false;
        };
        let Some((qa, qr)) = is_const_quot_app(ctx, eq_ty, u) else { return false };
        let Some((la, lr, lv)) = is_const_quot_mk_app(ctx, eq_l, u) else { return false };
        let Some((ra, rr, rv)) = is_const_quot_mk_app(ctx, eq_r, u) else { return false };
        if !(is_var(ctx, qa, 4)
            && is_var(ctx, qr, 3)
            && is_var(ctx, la, 4)
            && is_var(ctx, lr, 3)
            && is_var(ctx, lv, 2)
            && is_var(ctx, ra, 4)
            && is_var(ctx, rr, 3)
            && is_var(ctx, rv, 1))
        {
            return false;
        }
        return verify_canonical_eq_inductive(export_file, ctx)
            && verify_canonical_quot_decls(export_file, ctx);
    }

    false
}
