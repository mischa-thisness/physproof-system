use noetheron_core_bdag::blake3_mini;
use noetheron_core_bdag::conv_cert::{
    CONV_FLAG_STRUCT_ETA, ExprMeta, EXPR_APP, EXPR_BVAR, EXPR_CONST, EXPR_FORALL, EXPR_LAM, EXPR_NAT_LIT,
    EXPR_PROJ, EXPR_SORT, OP_BETA, OP_CONGR_APP, OP_ETA, OP_KLR_IOTA, OP_PI, OP_REFL, OP_SYM, OP_TRANS,
};
use noetheron_core_bdag::regvm::{
    P61_MODULUS, RV_ADD, RV_ASSERT_EQ, RV_HALT, RV_LOAD_IMM, RV_MUL_MOD_P61,
};
use noetheron_core_bdag::wire::{
    BDAG_HEADER_CRC_OFFSET, BDAG_MAGIC, BDAG_VERSION_1, BdagError, FLAG_CLASSICAL,
    FLAG_LEAN_COMPAT, FLAG_LRAT_VERIFIED, FLAG_PRUNED_BOUNDARY, FLAG_QUOT,
    FLAG_REGVM_VERIFIED,
};
use noetheron_core_bdag::{
    BdagScratch, DECL_AXIOM, DECL_INDUCTIVE, DECL_OPAQUE_BOUNDARY, DECL_QUOT, DECL_THM, LEVEL_IMAX, LEVEL_PARAM,
    LEVEL_SUCC, LEVEL_ZERO, NAME_ANON,
    NAME_STR, VerifyPolicy, VerifyReceipt, verify_bdag_small_nostd, verify_bdag_with_scratch,
};
use stage0_lrat_check::{StepKind, encode_lrat_step};
use vm_pcbm_format::crc32_ieee;

struct BdagBuilder {
    flags: u32,
    names: Vec<Vec<u8>>,
    levels: Vec<Vec<u8>>,
    exprs: Vec<Vec<u8>>,
    decls: Vec<Vec<u8>>,
    conv_ops: Vec<[u8; 16]>,
    regvm: Vec<[u8; 12]>,
    lrat: Vec<u8>,
    root_decl_idx: u32,
}

impl BdagBuilder {
    fn new() -> Self {
        Self {
            flags: 0,
            names: Vec::new(),
            levels: Vec::new(),
            exprs: Vec::new(),
            decls: Vec::new(),
            conv_ops: Vec::new(),
            regvm: Vec::new(),
            lrat: Vec::new(),
            root_decl_idx: 0,
        }
    }

    fn add_name_anon(&mut self) -> u32 {
        let id = self.names.len() as u32;
        self.names.push(vec![NAME_ANON]);
        id
    }

    fn add_name_str(&mut self, parent: u32, s: &str) -> u32 {
        let id = self.names.len() as u32;
        let mut b = vec![NAME_STR];
        b.extend_from_slice(&parent.to_le_bytes());
        b.extend_from_slice(&(s.len() as u16).to_le_bytes());
        b.extend_from_slice(s.as_bytes());
        self.names.push(b);
        id
    }

    fn add_level_zero(&mut self) -> u32 {
        let id = self.levels.len() as u32;
        self.levels.push(vec![LEVEL_ZERO]);
        id
    }

    fn add_level_imax(&mut self, u: u32, v: u32) -> u32 {
        let id = self.levels.len() as u32;
        let mut b = vec![LEVEL_IMAX];
        b.extend_from_slice(&u.to_le_bytes());
        b.extend_from_slice(&v.to_le_bytes());
        self.levels.push(b);
        id
    }

    fn add_expr_sort(&mut self, lvl: u32) -> u32 {
        let id = self.exprs.len() as u32;
        let mut b = vec![EXPR_SORT];
        b.extend_from_slice(&lvl.to_le_bytes());
        self.exprs.push(b);
        id
    }

    fn add_expr_bvar(&mut self, idx: u32) -> u32 {
        let id = self.exprs.len() as u32;
        let mut b = vec![EXPR_BVAR];
        b.extend_from_slice(&idx.to_le_bytes());
        self.exprs.push(b);
        id
    }

    fn add_expr_const(&mut self, name: u32) -> u32 {
        let id = self.exprs.len() as u32;
        let mut b = vec![EXPR_CONST];
        b.extend_from_slice(&name.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes());
        self.exprs.push(b);
        id
    }

    fn add_expr_lam(&mut self, bname: u32, ty: u32, body: u32) -> u32 {
        let id = self.exprs.len() as u32;
        let mut b = vec![EXPR_LAM];
        b.extend_from_slice(&bname.to_le_bytes());
        b.extend_from_slice(&ty.to_le_bytes());
        b.extend_from_slice(&body.to_le_bytes());
        b.push(0);
        self.exprs.push(b);
        id
    }

    fn add_expr_forall(&mut self, bname: u32, ty: u32, body: u32) -> u32 {
        let id = self.add_expr_lam(bname, ty, body);
        self.exprs[id as usize][0] = EXPR_FORALL;
        id
    }

    fn add_expr_nat(&mut self, val: u64) -> u32 {
        let id = self.exprs.len() as u32;
        let mut b = vec![EXPR_NAT_LIT];
        b.extend_from_slice(&val.to_le_bytes());
        self.exprs.push(b);
        id
    }

    fn add_expr_app(&mut self, f: u32, a: u32) -> u32 {
        let id = self.exprs.len() as u32;
        let mut b = vec![EXPR_APP];
        b.extend_from_slice(&f.to_le_bytes());
        b.extend_from_slice(&a.to_le_bytes());
        self.exprs.push(b);
        id
    }

    fn add_expr_proj(&mut self, sname: u32, field_idx: u16, sexpr: u32) -> u32 {
        let id = self.exprs.len() as u32;
        let mut b = vec![EXPR_PROJ];
        b.extend_from_slice(&sname.to_le_bytes());
        b.extend_from_slice(&field_idx.to_le_bytes());
        b.extend_from_slice(&sexpr.to_le_bytes());
        self.exprs.push(b);
        id
    }

    fn add_decl_axiom(&mut self, name: u32, ty: u32) -> u32 {
        let id = self.decls.len() as u32;
        let mut b = vec![DECL_AXIOM];
        b.extend_from_slice(&name.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes());
        b.extend_from_slice(&ty.to_le_bytes());
        self.decls.push(b);
        id
    }

    fn add_decl_thm(&mut self, name: u32, ty: u32, val: u32, conv_start: u32, conv_len: u32) -> u32 {
        let id = self.decls.len() as u32;
        let mut b = vec![DECL_THM];
        b.extend_from_slice(&name.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes());
        b.extend_from_slice(&ty.to_le_bytes());
        b.extend_from_slice(&val.to_le_bytes());
        b.extend_from_slice(&conv_start.to_le_bytes());
        b.extend_from_slice(&conv_len.to_le_bytes());
        self.decls.push(b);
        id
    }

    fn add_decl_inductive(
        &mut self,
        name: u32,
        ty: u32,
        num_indices: u16,
        num_ctors: u16,
        num_fields: u16,
    ) -> u32 {
        let id = self.decls.len() as u32;
        let mut b = vec![DECL_INDUCTIVE];
        b.extend_from_slice(&name.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes());
        b.extend_from_slice(&ty.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes()); // num_params
        b.extend_from_slice(&num_indices.to_le_bytes());
        b.extend_from_slice(&num_ctors.to_le_bytes());
        b.extend_from_slice(&num_fields.to_le_bytes());
        b.push(0); // is_nested
        b.push(0); // is_mutual
        self.decls.push(b);
        id
    }

    fn add_decl_boundary(&mut self, name: u32, ty: u32, upstream_sig: [u8; 32], upstream_flags: u32) -> u32 {
        let id = self.decls.len() as u32;
        let mut b = vec![DECL_OPAQUE_BOUNDARY];
        b.extend_from_slice(&name.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes());
        b.extend_from_slice(&ty.to_le_bytes());
        b.extend_from_slice(&upstream_sig);
        b.extend_from_slice(&upstream_flags.to_le_bytes());
        self.decls.push(b);
        id
    }

    fn add_conv(&mut self, op: u8, flags: u8, aux: u16, lhs: u32, rhs: u32, witness: u32) -> u32 {
        let id = self.conv_ops.len() as u32;
        let mut rec = [0u8; 16];
        rec[0] = op;
        rec[1] = flags;
        rec[2..4].copy_from_slice(&aux.to_le_bytes());
        rec[4..8].copy_from_slice(&lhs.to_le_bytes());
        rec[8..12].copy_from_slice(&rhs.to_le_bytes());
        rec[12..16].copy_from_slice(&witness.to_le_bytes());
        self.conv_ops.push(rec);
        id
    }

    fn add_regvm(&mut self, op: u8, dst: u8, src1: u8, src2: u8, imm: u64) {
        let mut rec = [0u8; 12];
        rec[0] = op;
        rec[1] = dst;
        rec[2] = src1;
        rec[3] = src2;
        rec[4..12].copy_from_slice(&imm.to_le_bytes());
        self.regvm.push(rec);
    }

    fn finish(self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&BDAG_MAGIC);
        out.extend_from_slice(&BDAG_VERSION_1.to_le_bytes());
        out.extend_from_slice(&self.flags.to_le_bytes());
        out.extend_from_slice(&(self.names.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.levels.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.exprs.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.decls.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.conv_ops.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.regvm.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.lrat.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.root_decl_idx.to_le_bytes());
        let crc = crc32_ieee(&out[0..BDAG_HEADER_CRC_OFFSET]);
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&[0u8; 32]); // declared_h_sig (auto)
        out.extend_from_slice(&[0u8; 32]); // declared_h_cert (auto)
        for n in &self.names {
            out.extend_from_slice(n);
        }
        for l in &self.levels {
            out.extend_from_slice(l);
        }
        for e in &self.exprs {
            out.extend_from_slice(e);
        }
        for d in &self.decls {
            out.extend_from_slice(d);
        }
        for c in &self.conv_ops {
            out.extend_from_slice(c);
        }
        for r in &self.regvm {
            out.extend_from_slice(r);
        }
        out.extend_from_slice(&self.lrat);
        out
    }
}

#[test]
fn blake3_matches_official_empty_and_multichunk_vectors() {
    // Official BLAKE3 test vectors (`BLAKE3-team/BLAKE3/test_vectors/test_vectors.json`)
    let vectors: &[(usize, [u8; 32])] = &[
        (
            0,
            [
                0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
                0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
                0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
                0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62,
            ],
        ),
        (
            3,
            [
                0xe1, 0xbe, 0x4d, 0x7a, 0x8a, 0xb5, 0x56, 0x0a,
                0xa4, 0x19, 0x9e, 0xea, 0x33, 0x98, 0x49, 0xba,
                0x8e, 0x29, 0x3d, 0x55, 0xca, 0x0a, 0x81, 0x00,
                0x67, 0x26, 0xd1, 0x84, 0x51, 0x9e, 0x64, 0x7f,
            ],
        ),
        (
            64,
            [
                0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4,
                0xb7, 0x88, 0x60, 0x6b, 0xd2, 0x3f, 0x46, 0xe2,
                0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d,
                0x1f, 0x4c, 0x6d, 0xc7, 0xf2, 0x51, 0x1b, 0x98,
            ],
        ),
        (
            1024,
            [
                0x42, 0x21, 0x47, 0x39, 0xf0, 0x95, 0xa4, 0x06,
                0xf3, 0xfc, 0x83, 0xde, 0xb8, 0x89, 0x74, 0x4a,
                0xc0, 0x0d, 0xf8, 0x31, 0xc1, 0x0d, 0xaa, 0x55,
                0x18, 0x9b, 0x5d, 0x12, 0x1c, 0x85, 0x5a, 0xf7,
            ],
        ),
        (
            1025,
            [
                0xd0, 0x02, 0x78, 0xae, 0x47, 0xeb, 0x27, 0xb3,
                0x4f, 0xae, 0xcf, 0x67, 0xb4, 0xfe, 0x26, 0x3f,
                0x82, 0xd5, 0x41, 0x29, 0x16, 0xc1, 0xff, 0xd9,
                0x7c, 0x8c, 0xb7, 0xfb, 0x81, 0x4b, 0x84, 0x44,
            ],
        ),
        (
            2048,
            [
                0xe7, 0x76, 0xb6, 0x02, 0x8c, 0x7c, 0xd2, 0x2a,
                0x4d, 0x0b, 0xa1, 0x82, 0xa8, 0xbf, 0x62, 0x20,
                0x5d, 0x2e, 0xf5, 0x76, 0x46, 0x7e, 0x83, 0x8e,
                0xd6, 0xf2, 0x52, 0x9b, 0x85, 0xfb, 0xa2, 0x4a,
            ],
        ),
    ];
    for &(n, expected) in vectors {
        let mut seq = Vec::with_capacity(n);
        for i in 0..n {
            seq.push((i % 251) as u8);
        }
        assert_eq!(blake3_mini::hash(&seq), expected, "mismatch at len={n}");
    }
}

#[test]
fn pure_cic0_theorem_with_regvm_p61_and_lrat_verifies_nostd() {
    let mut b = BdagBuilder::new();
    let n0 = b.add_name_anon();
    let n_thm = b.add_name_str(n0, "DualP61Theorem");
    let l0 = b.add_level_zero();
    let e_prop = b.add_expr_sort(l0);
    let e_bv = b.add_expr_bvar(0);
    let e_lam = b.add_expr_lam(n0, e_prop, e_bv);
    let e_app = b.add_expr_app(e_lam, e_prop);

    let c0 = b.add_conv(OP_REFL, 0, 0, e_prop, e_prop, 0);
    let c1 = b.add_conv(OP_BETA, 0, 0, e_app, e_prop, 0);
    let _c2 = b.add_conv(OP_TRANS, 0, c0 as u16, e_app, e_prop, c1);
    let _c3 = b.add_conv(OP_SYM, 0, 0, e_prop, e_app, c1);
    let _c4 = b.add_conv(OP_CONGR_APP, 0, c0 as u16, e_app, e_app, c0);

    b.root_decl_idx = b.add_decl_thm(n_thm, e_prop, e_app, 0, 5);

    // RegVM check: (k1 * msg + b1) mod P61 == expected
    let k1: u64 = 0x1234_5678_9abc;
    let m: u64 = 0x0fed_cba9_8765;
    let b1: u64 = 42;
    let expected = ((((k1 as u128) * (m as u128)) % (P61_MODULUS as u128)) as u64 + b1) % P61_MODULUS;
    b.add_regvm(RV_LOAD_IMM, 1, 0, 0, k1);
    b.add_regvm(RV_LOAD_IMM, 2, 0, 0, m);
    b.add_regvm(RV_MUL_MOD_P61, 3, 1, 2, 0);
    b.add_regvm(RV_LOAD_IMM, 4, 0, 0, b1);
    b.add_regvm(RV_ADD, 0, 3, 4, 0);
    b.add_regvm(RV_LOAD_IMM, 5, 0, 0, expected);
    b.add_regvm(RV_ASSERT_EQ, 0, 0, 5, 0);
    b.add_regvm(RV_HALT, 0, 0, 0, 0);

    // Embed UNSAT LRAT proof: (x1) ∧ (¬x1) -> ⊥ via hints [1, 2]
    let mut lrat_sec = Vec::new();
    lrat_sec.extend_from_slice(&1u32.to_le_bytes()); // num_vars
    lrat_sec.extend_from_slice(&2u32.to_le_bytes()); // num_orig
    lrat_sec.extend_from_slice(&1u16.to_le_bytes());
    lrat_sec.extend_from_slice(&1i32.to_le_bytes());
    lrat_sec.extend_from_slice(&1u16.to_le_bytes());
    lrat_sec.extend_from_slice(&(-1i32).to_le_bytes());
    let mut lrat_bin = [0u8; 64];
    let step = StepKind::Add {
        id: 3,
        lits: &[],
        hints: &[1, 2],
    };
    let lrat_len = encode_lrat_step(&step, &mut lrat_bin).unwrap();
    lrat_sec.extend_from_slice(&lrat_bin[..lrat_len]);
    b.lrat = lrat_sec;

    let blob = b.finish();
    let rec = verify_bdag_small_nostd(&blob, VerifyPolicy::default()).unwrap();
    assert!(rec.is_pure_cic0());
    assert!(!rec.is_lean_compat_tainted());
    assert_eq!(rec.regvm_r0, expected);
    assert!(rec.lrat_checked);
    assert_ne!(rec.computed_flags & FLAG_REGVM_VERIFIED, 0);
    assert_ne!(rec.computed_flags & FLAG_LRAT_VERIFIED, 0);
}

#[test]
fn rejects_nanoda_94_single_component_dotted_axiom_spoof() {
    let mut b = BdagBuilder::new();
    let n0 = b.add_name_anon();
    // Single-component `«Quot.sound»` attached directly to Anon!
    let n_spoof = b.add_name_str(n0, "Quot.sound");
    let l0 = b.add_level_zero();
    let e_prop = b.add_expr_sort(l0);
    b.root_decl_idx = b.add_decl_axiom(n_spoof, e_prop);
    let blob = b.finish();
    let err = verify_bdag_small_nostd(&blob, VerifyPolicy::default()).unwrap_err();
    assert_eq!(err, BdagError::SpoofedSingleComponentAxiom { name_index: n_spoof });
}

/// Terms used to write down the types of the Lean primitives.
impl BdagBuilder {
    /// Name with components separated by dots, `""` for the anonymous one. Reuses entries.
    fn name(&mut self, dotted: &str) -> u32 {
        if self.names.is_empty() {
            self.add_name_anon();
        }
        if dotted.is_empty() {
            return 0;
        }
        dotted.split('.').fold(0, |parent, part| {
            let new = self.add_name_str(parent, part);
            let first = self.names.iter().position(|n| *n == self.names[new as usize]).unwrap();
            self.names.truncate(new.max(first as u32 + 1) as usize);
            first as u32
        })
    }

    fn param(&mut self, name: &str) -> u32 {
        let name = self.name(name);
        self.levels.push([&[LEVEL_PARAM][..], &name.to_le_bytes()].concat());
        self.levels.len() as u32 - 1
    }

    fn constant(&mut self, name: &str, levels: &[u32], args: &[u32]) -> u32 {
        let name = self.name(name);
        let head = self.add_expr_const(name);
        let e = &mut self.exprs[head as usize];
        e[5..7].copy_from_slice(&(levels.len() as u16).to_le_bytes());
        e.extend(levels.iter().flat_map(|l| l.to_le_bytes()));
        args.iter().fold(head, |f, &a| self.add_expr_app(f, a))
    }

    /// `∀ _ : doms[0], ∀ _ : doms[1], …, body`
    fn pis(&mut self, doms: &[u32], body: u32) -> u32 {
        doms.iter().rev().fold(body, |b, &d| self.add_expr_forall(0, d, b))
    }

    fn declare(&mut self, kind: u8, name: &str, lparams: u16, ty: u32) -> u32 {
        let name = self.name(name);
        let id = self.add_decl_axiom(name, ty);
        self.decls[id as usize][0] = kind;
        self.decls[id as usize][5..7].copy_from_slice(&lparams.to_le_bytes());
        id
    }
}

const PRIMITIVES: [(u8, &str, u16); 7] = [
    (DECL_AXIOM, "propext", 0),
    (DECL_AXIOM, "Classical.choice", 1),
    (DECL_AXIOM, "Quot.sound", 1),
    (DECL_QUOT, "Quot", 1),
    (DECL_QUOT, "Quot.mk", 1),
    (DECL_QUOT, "Quot.lift", 2),
    (DECL_QUOT, "Quot.ind", 1),
];

/// The type a primitive has in Lean core, written with de Bruijn indices.
fn primitive_type(b: &mut BdagBuilder, name: &str) -> u32 {
    b.name("");
    let (u, v, zero) = (b.param("u"), b.param("v"), b.add_level_zero());
    b.levels.push([&[LEVEL_SUCC][..], &zero.to_le_bytes()].concat());
    let one = zero + 1;
    let (sort_u, sort_v) = (b.add_expr_sort(u), b.add_expr_sort(v));
    let prop = b.add_expr_sort(zero);
    let x: Vec<u32> = (0..6).map(|i| b.add_expr_bvar(i)).collect();
    let rel = b.pis(&[x[0], x[1]], prop); // α → α → Prop, right behind α
    match name {
        "propext" => {
            // ∀ {a b : Prop}, (a ↔ b) → a = b
            let iff = b.constant("Iff", &[], &[x[1], x[0]]);
            let eq = b.constant("Eq", &[one], &[prop, x[2], x[1]]);
            b.pis(&[prop, prop, iff], eq)
        }
        "Classical.choice" => {
            // {α : Sort u} → Nonempty α → α
            let nonempty = b.constant("Nonempty", &[u], &[x[0]]);
            b.pis(&[sort_u, nonempty], x[1])
        }
        "Quot.sound" => {
            // ∀ {α} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b
            let r_a = b.add_expr_app(x[2], x[1]);
            let r_a_b = b.add_expr_app(r_a, x[0]);
            let quot = b.constant("Quot", &[u], &[x[4], x[3]]);
            let mk_a = b.constant("Quot.mk", &[u], &[x[4], x[3], x[2]]);
            let mk_b = b.constant("Quot.mk", &[u], &[x[4], x[3], x[1]]);
            let eq = b.constant("Eq", &[u], &[quot, mk_a, mk_b]);
            b.pis(&[sort_u, rel, x[1], x[2], r_a_b], eq)
        }
        "Quot" => b.pis(&[sort_u, rel], sort_u),
        "Quot.mk" => {
            let quot = b.constant("Quot", &[u], &[x[2], x[1]]);
            b.pis(&[sort_u, rel, x[1]], quot)
        }
        "Quot.lift" => {
            // {α} → {r} → {β : Sort v} → (f : α → β) → (∀ a b, r a b → f a = f b) → Quot r → β
            let f = b.pis(&[x[2]], x[1]);
            let r_a = b.add_expr_app(x[4], x[1]);
            let r_a_b = b.add_expr_app(r_a, x[0]);
            let (f_a, f_b) = (b.add_expr_app(x[3], x[2]), b.add_expr_app(x[3], x[1]));
            let eq = b.constant("Eq", &[v], &[x[4], f_a, f_b]);
            let h = b.pis(&[x[3], x[4], r_a_b], eq);
            let quot = b.constant("Quot", &[u], &[x[4], x[3]]);
            b.pis(&[sort_u, rel, sort_v, f, h, quot], x[3])
        }
        "Quot.ind" => {
            // ∀ {α} {r} {β : Quot r → Prop}, (∀ a, β (Quot.mk r a)) → ∀ q, β q
            let quot = b.constant("Quot", &[u], &[x[1], x[0]]);
            let motive = b.pis(&[quot], prop);
            let mk = b.constant("Quot.mk", &[u], &[x[3], x[2], x[0]]);
            let motive_mk = b.add_expr_app(x[1], mk);
            let step = b.pis(&[x[2]], motive_mk);
            let quot = b.constant("Quot", &[u], &[x[3], x[2]]);
            let motive_q = b.add_expr_app(x[2], x[0]);
            b.pis(&[sort_u, rel, motive, step, quot], motive_q)
        }
        _ => unreachable!(),
    }
}

/// A file that declares `name` with kind `kind` and the type of the primitive `ty`.
fn primitive(kind: u8, name: &str, lparams: u16, ty: &str) -> Result<VerifyReceipt, BdagError> {
    let mut b = BdagBuilder::new();
    let ty = primitive_type(&mut b, ty);
    let prop = b.exprs.iter().position(|e| e[0] == EXPR_SORT).unwrap() as u32;
    for dep in ["Iff", "Eq", "Nonempty", "Quot", "Quot.mk"] {
        if dep != name {
            let dep = b.name(dep);
            b.add_decl_boundary(dep, prop, [0; 32], 0);
        }
    }
    b.root_decl_idx = b.declare(kind, name, lparams, ty);
    small(b)
}

#[test]
fn accepts_primitives_only_with_the_types_they_have_in_lean() {
    for (kind, name, lparams) in PRIMITIVES {
        let rec = primitive(kind, name, lparams, name).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let flag = if name.starts_with("Quot") { FLAG_QUOT } else { FLAG_CLASSICAL };
        assert_eq!(rec.computed_flags & !FLAG_LEAN_COMPAT, flag | FLAG_PRUNED_BOUNDARY, "{name}");

        let mismatch = |r| matches!(r, Err(BdagError::PrimitiveTypeMismatch { .. }));
        assert!(mismatch(primitive(kind, name, lparams + 1, name)), "{name}: universe parameters");
        let other = if name == "propext" { "Quot" } else { "propext" };
        assert!(mismatch(primitive(kind, name, lparams, other)), "{name}: type of {other}");
    }
}

#[test]
fn rejects_custom_axiom_and_propext_that_states_false() {
    // axiom propext : ∀ p : Prop, p
    let mut b = BdagBuilder::new();
    let (anon, l0) = (b.name(""), b.add_level_zero());
    let (prop, p) = (b.add_expr_sort(l0), b.add_expr_bvar(0));
    let falso = b.add_expr_forall(anon, prop, p);
    b.root_decl_idx = b.declare(DECL_AXIOM, "propext", 0, falso);
    assert_eq!(small(b), Err(BdagError::PrimitiveTypeMismatch { decl_index: 0 }));

    // Only the four `Quot` constants may be declared as `quot`.
    let mut b = BdagBuilder::new();
    let l0 = b.add_level_zero();
    let prop = b.add_expr_sort(l0);
    b.root_decl_idx = b.declare(DECL_QUOT, "falso", 0, prop);
    assert_eq!(small(b), Err(BdagError::CustomAxiomRejected { decl_index: 0 }));

    let mut b2 = BdagBuilder::new();
    let m0 = b2.add_name_anon();
    let m_bad = b2.add_name_str(m0, "UnsoundPhysicsAxiom");
    let ml0 = b2.add_level_zero();
    let me0 = b2.add_expr_sort(ml0);
    b2.root_decl_idx = b2.add_decl_axiom(m_bad, me0);
    assert_eq!(
        verify_bdag_small_nostd(&b2.finish(), VerifyPolicy::default()).unwrap_err(),
        BdagError::CustomAxiomRejected { decl_index: 0 }
    );
}

#[test]
fn rejects_nanoda_102_out_of_bounds_and_indexed_proj_without_panic() {
    let mut b = BdagBuilder::new();
    let n0 = b.add_name_anon();
    let n_struct = b.add_name_str(n0, "IndexedBox");
    let l0 = b.add_level_zero();
    let e_type = b.add_expr_sort(l0);
    let e_c = b.add_expr_const(n_struct);
    // Indexed 1-ctor inductive (num_indices = 1) -> proj disallowed (#102)
    let _e_proj = b.add_expr_proj(n_struct, 0, e_c);
    b.root_decl_idx = b.add_decl_inductive(n_struct, e_type, 1, 1, 1);
    let blob = b.finish();
    let err = verify_bdag_small_nostd(&blob, VerifyPolicy::default()).unwrap_err();
    assert_eq!(
        err,
        BdagError::InvalidProjection {
            expr_index: 2,
            field_idx: 0
        }
    );
}

#[test]
fn propagates_lean_compat_transitively_across_plane2_opaque_boundary() {
    let mut b = BdagBuilder::new();
    let n0 = b.add_name_anon();
    let n_init = b.add_name_str(n0, "InitBoundary");
    let n_leaf = b.add_name_str(n0, "LeafThm");
    let l0 = b.add_level_zero();
    let _l1 = b.add_level_imax(l0, l0);
    let e_prop = b.add_expr_sort(l0);
    let _ = b.add_conv(OP_PI, 0, 0, e_prop, e_prop, 0);
    let _ = b.add_conv(OP_ETA, CONV_FLAG_STRUCT_ETA, 0, e_prop, e_prop, 0);
    let _ = b.add_conv(OP_KLR_IOTA, 0, 0, e_prop, e_prop, 0);

    let fake_upstream_sig = [0xA5u8; 32];
    let _ = b.add_decl_boundary(n_init, e_prop, fake_upstream_sig, FLAG_CLASSICAL | FLAG_LEAN_COMPAT);
    b.root_decl_idx = b.add_decl_thm(n_leaf, e_prop, e_prop, 0, 3);
    let blob = b.finish();
    let rec = verify_bdag_small_nostd(&blob, VerifyPolicy::default()).unwrap();
    assert!(rec.is_lean_compat_tainted());
    assert_ne!(rec.computed_flags & FLAG_PRUNED_BOUNDARY, 0);
    assert_ne!(rec.computed_flags & FLAG_CLASSICAL, 0);
    assert_eq!(rec.num_pruned_boundaries, 1);

    // Tampering a single bit in upstream_sig changes H_sig!
    let mut tampered = blob.clone();
    let idx = tampered.windows(32).position(|w| w == fake_upstream_sig).unwrap();
    tampered[idx] ^= 0x01;
    let rec2 = verify_bdag_small_nostd(&tampered, VerifyPolicy::default()).unwrap();
    assert_ne!(rec.h_sig, rec2.h_sig);
}

/// Pins the limit stated in the crate documentation, not a feature.
#[test]
fn accepts_an_ill_typed_proof_because_it_does_not_type_check() {
    // theorem falso : ∀ p : Prop, p := 42
    let mut b = BdagBuilder::new();
    let anon = b.add_name_anon();
    let falso = b.add_name_str(anon, "falso");
    let l0 = b.add_level_zero();
    let prop = b.add_expr_sort(l0);
    let p = b.add_expr_bvar(0);
    let stmt = b.add_expr_forall(anon, prop, p);
    let val = b.add_expr_nat(42);
    b.root_decl_idx = b.add_decl_thm(falso, stmt, val, 0, 0);
    let rec = verify_bdag_small_nostd(&b.finish(), VerifyPolicy::default()).unwrap();
    assert!(rec.is_pure_cic0());
}

/// A one-theorem file. `pad` puts unused entries in front of every table.
fn one_theorem(name: &str, dom: u32, binder: &str, pad: bool) -> Vec<u8> {
    let mut b = BdagBuilder::new();
    let anon = b.add_name_anon();
    if pad {
        b.add_name_str(anon, "unused");
        b.add_level_zero();
        b.add_expr_nat(7);
    }
    let thm = b.add_name_str(anon, name);
    let x = b.add_name_str(anon, binder);
    let l0 = b.add_level_zero();
    let prop = b.add_expr_sort(l0);
    let bv = b.add_expr_bvar(dom);
    let stmt = b.add_expr_forall(x, prop, bv);
    b.root_decl_idx = b.add_decl_thm(thm, stmt, prop, 0, 0);
    b.finish()
}

#[test]
fn h_sig_depends_on_name_and_statement_and_not_on_table_positions() {
    let sig = |blob: &[u8]| verify_bdag_small_nostd(blob, VerifyPolicy::default()).unwrap().h_sig;
    let base = sig(&one_theorem("falso", 0, "p", false));
    assert_ne!(base, sig(&one_theorem("truth", 0, "p", false)), "name");
    assert_ne!(base, sig(&one_theorem("falso", 7, "p", false)), "statement");
    assert_eq!(base, sig(&one_theorem("falso", 0, "p", true)), "table positions");
    assert_eq!(base, sig(&one_theorem("falso", 0, "q", false)), "bound variable name");
}

#[test]
fn h_sig_depends_on_the_statement_of_a_boundary() {
    let sig = |dom| {
        let mut b = BdagBuilder::new();
        let anon = b.add_name_anon();
        let (dep, thm) = (b.add_name_str(anon, "dep"), b.add_name_str(anon, "thm"));
        let l0 = b.add_level_zero();
        let prop = b.add_expr_sort(l0);
        let bv = b.add_expr_bvar(dom);
        let stmt = b.add_expr_forall(anon, prop, bv);
        b.add_decl_boundary(dep, stmt, [0xA5; 32], 0);
        b.root_decl_idx = b.add_decl_thm(thm, prop, prop, 0, 0);
        verify_bdag_small_nostd(&b.finish(), VerifyPolicy::default()).unwrap().h_sig
    };
    assert_ne!(sig(0), sig(1));
}

#[test]
fn rejects_tables_that_do_not_fit_the_scratch_buffers() {
    // The bad projection used to be skipped once it lay behind the last tracked expression.
    let bad_proj = |padding| {
        let mut b = BdagBuilder::new();
        let anon = b.add_name_anon();
        let name = b.add_name_str(anon, "proj");
        let l0 = b.add_level_zero();
        let prop = b.add_expr_sort(l0);
        for _ in 0..padding {
            b.add_expr_sort(l0);
        }
        let proj = b.add_expr_proj(name, 9999, prop);
        b.root_decl_idx = b.add_decl_thm(name, prop, proj, 0, 0);
        b.finish()
    };
    let small = |blob: &[u8]| verify_bdag_small_nostd(blob, VerifyPolicy::default()).unwrap_err();
    assert!(matches!(small(&bad_proj(0)), BdagError::InvalidProjection { .. }));
    assert_eq!(small(&bad_proj(2048)), BdagError::LimitExceeded);
}

/// The fixtures of `metal/integration/vm-stage0-bins/src/bin/noetheron_rv64_self_verify.rs`, with its buffer sizes.
#[test]
fn shipped_fixtures_give_the_same_verdicts_with_the_rv64_buffer_sizes() {
    const TABLE: usize = 8;
    let verify = |blob: &[u8]| {
        let mut scratch = BdagScratch {
            name_hash: &mut [[0; 32]; TABLE],
            level_hash: &mut [[0; 32]; TABLE],
            expr_hash: &mut [[0; 32]; TABLE],
            expr_meta: &mut [ExprMeta::default(); TABLE],
            name_parent: &mut [0; TABLE],
            name_kind: &mut [0; TABLE],
            name_aux: &mut [0; TABLE],
            lrat_marks: &mut [0; 64],
            lrat_dir: &mut [0; 64],
        };
        verify_bdag_with_scratch(blob, VerifyPolicy::default(), &mut scratch)
    };
    let valid = include_bytes!("../../../integration/vm-stage0-bins/fixtures/cic0_dual_p61_lrat.bdag");
    let rec = verify(valid).unwrap();
    assert!(rec.is_pure_cic0() && rec.lrat_checked);
    assert_eq!(rec.h_sig[..8], [0x06, 0xda, 0x6b, 0x77, 0x39, 0xd9, 0xcb, 0x7f]);
    let spoof = include_bytes!("../../../integration/vm-stage0-bins/fixtures/spoof94_mutant.bdag");
    assert!(matches!(verify(spoof), Err(BdagError::SpoofedSingleComponentAxiom { .. })));
}

fn small(b: BdagBuilder) -> Result<VerifyReceipt, BdagError> {
    verify_bdag_small_nostd(&b.finish(), VerifyPolicy::default())
}

#[test]
fn rejects_two_declarations_with_one_name() {
    let mut b = BdagBuilder::new();
    let anon = b.add_name_anon();
    let name = b.add_name_str(anon, "dup");
    let l0 = b.add_level_zero();
    let prop = b.add_expr_sort(l0);
    b.add_decl_thm(name, prop, prop, 0, 0);
    b.add_decl_thm(name, prop, prop, 0, 0);
    assert_eq!(small(b), Err(BdagError::DuplicateDeclaration { name_index: name }));

    // The same name entered twice in the name table.
    let mut b = BdagBuilder::new();
    let anon = b.add_name_anon();
    let first = b.add_name_str(anon, "dup");
    let second = b.add_name_str(anon, "dup");
    let l0 = b.add_level_zero();
    let prop = b.add_expr_sort(l0);
    b.add_decl_thm(first, prop, prop, 0, 0);
    b.add_decl_thm(second, prop, prop, 0, 0);
    assert_eq!(small(b), Err(BdagError::DuplicateName { name_index: second }));
}

#[test]
fn rejects_constant_that_is_not_declared() {
    let mut b = BdagBuilder::new();
    let anon = b.add_name_anon();
    let thm = b.add_name_str(anon, "thm");
    let missing = b.add_name_str(anon, "neverDeclared");
    let l0 = b.add_level_zero();
    let prop = b.add_expr_sort(l0);
    let val = b.add_expr_const(missing);
    b.root_decl_idx = b.add_decl_thm(thm, prop, val, 0, 0);
    assert_eq!(small(b), Err(BdagError::UnknownDeclarationRef { expr_index: val, name_index: missing }));
}

#[test]
fn resolves_as_many_constructors_as_the_inductive_declares() {
    // `T` has two constructors. The format does not list their names.
    let refer_to = |children: &[&str]| {
        let mut b = BdagBuilder::new();
        let anon = b.add_name_anon();
        let (t, thm) = (b.add_name_str(anon, "T"), b.add_name_str(anon, "thm"));
        let l0 = b.add_level_zero();
        let prop = b.add_expr_sort(l0);
        for child in children {
            let name = b.add_name_str(t, child);
            b.add_expr_const(name);
            b.add_expr_const(name);
        }
        b.add_decl_inductive(t, prop, 0, 2, 0);
        b.root_decl_idx = b.add_decl_thm(thm, prop, prop, 0, 0);
        small(b)
    };
    assert!(refer_to(&["a", "b", "rec", "rec_1"]).is_ok());
    assert!(matches!(refer_to(&["a", "b", "c"]), Err(BdagError::UnknownDeclarationRef { .. })));
    // Only `rec` and `rec_<n>` are recursors, `rec_x` uses up a constructor.
    assert!(matches!(refer_to(&["a", "b", "rec_x"]), Err(BdagError::UnknownDeclarationRef { .. })));
    assert!(matches!(refer_to(&["a", "b", "rec_"]), Err(BdagError::UnknownDeclarationRef { .. })));
}

#[test]
fn rejects_projection_of_unknown_structure_next_to_an_unrelated_boundary() {
    let project = |boundary: bool| {
        let mut b = BdagBuilder::new();
        let anon = b.add_name_anon();
        let (dep, thm) = (b.add_name_str(anon, "dep"), b.add_name_str(anon, "thm"));
        let l0 = b.add_level_zero();
        let prop = b.add_expr_sort(l0);
        let proj = b.add_expr_proj(if boundary { dep } else { thm }, 9999, prop);
        b.add_decl_boundary(dep, prop, [0xA5; 32], 0);
        b.root_decl_idx = b.add_decl_thm(thm, prop, proj, 0, 0);
        small(b)
    };
    assert!(matches!(project(false), Err(BdagError::InvalidProjection { .. })));
    // The field count of a structure behind a boundary is not known here.
    assert!(project(true).is_ok());
}
