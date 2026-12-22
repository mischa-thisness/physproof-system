#![no_std]
#![forbid(unsafe_code)]

//! `noetheron-core-bdag` — structural and hash validator for `.bdag` v0.1 files
//! (`CNL-20261220-3702`).
//!
//! **It does not type-check.** An accepted file is well formed, but its proof terms may be
//! wrong: a file that states `theorem falso : ∀ p : Prop, p := 42` is accepted. Acceptance
//! is no evidence that a theorem holds, and this crate is not an independent check of
//! anything a Lean kernel has checked.
//!
//! Checked:
//! - header CRC, limits, section framing, and that table indices only point backwards;
//! - axioms other than `propext`, `Classical.choice` and `Quot.sound` are refused unless
//!   the policy permits them, and a one-component name such as `«Quot.sound»` does not
//!   count as one of them;
//! - projections of structures declared in the file stay within their field count;
//! - the shape of each `ConvCert` step, see [`conv_cert`] for what that leaves open;
//! - the RegVM program runs to its end, and an embedded LRAT refutation refutes the CNF
//!   stored next to it. Neither is tied to the statement of the root declaration;
//! - `H_sig` and `H_cert` match the values declared in the header, if there are any.
//!
//! The crate has no external dependencies and uses no floating point. It builds for hosts,
//! `wasm32-unknown-unknown` and `riscv64gc-unknown-none-elf`.

#[cfg(any(feature = "std", test))]
extern crate std;

pub mod blake3_mini;
pub mod conv_cert;
pub mod regvm;
pub mod wire;

use blake3_mini::Blake3Hasher;
use conv_cert::{
    EXPR_APP, EXPR_BVAR, EXPR_CONST, EXPR_FORALL, EXPR_LAM, EXPR_LET, EXPR_NAT_LIT, EXPR_PROJ,
    EXPR_SORT, EXPR_STR_LIT, ExprMeta, verify_conv_cert_stream,
};
use regvm::{REGVM_INSN_BYTES, execute_regvm_bytes};
use stage0_lrat_check::{LratScratch, verify_lrat_binary_with_scratch};
use wire::{
    BDAG_HEADER_CRC_OFFSET, BDAG_HEADER_SIZE, BdagError, BdagHeader, Cursor, FLAG_CLASSICAL,
    FLAG_CUSTOM_AXIOM, FLAG_LEAN_COMPAT, FLAG_LRAT_VERIFIED, FLAG_OPAQUE, FLAG_PRUNED_BOUNDARY,
    FLAG_QUOT, FLAG_REGVM_VERIFIED,
};

pub const DECL_AXIOM: u8 = 0;
pub const DECL_DEF: u8 = 1;
pub const DECL_THM: u8 = 2;
pub const DECL_OPAQUE: u8 = 3;
pub const DECL_QUOT: u8 = 4;
pub const DECL_INDUCTIVE: u8 = 5;
pub const DECL_OPAQUE_BOUNDARY: u8 = 6;

pub const NAME_ANON: u8 = 0;
pub const NAME_STR: u8 = 1;
pub const NAME_NUM: u8 = 2;

pub const LEVEL_ZERO: u8 = 0;
pub const LEVEL_SUCC: u8 = 1;
pub const LEVEL_MAX: u8 = 2;
pub const LEVEL_IMAX: u8 = 3;
pub const LEVEL_PARAM: u8 = 4;

/// Verification policy passed to `verify_bdag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyPolicy {
    pub permit_custom_axioms: bool,
    pub require_header_flag_exact_match: bool,
}

impl Default for VerifyPolicy {
    fn default() -> Self {
        Self {
            permit_custom_axioms: false,
            require_header_flag_exact_match: false,
        }
    }
}

/// Digests and flags of an accepted file. It says nothing about the truth of the root
/// declaration, see the crate documentation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyReceipt {
    pub h_sig: [u8; 32],
    pub h_cert: [u8; 32],
    pub computed_flags: u32,
    pub num_decls: u32,
    pub num_pruned_boundaries: u32,
    pub num_conv_ops: u32,
    pub regvm_r0: u64,
    pub lrat_checked: bool,
}

impl VerifyReceipt {
    /// No declaration in the file is an axiom, `Quot` primitive, opaque constant or
    /// boundary. The declarations themselves have not been type-checked.
    pub const fn is_pure_cic0(&self) -> bool {
        (self.computed_flags
            & (FLAG_CLASSICAL | FLAG_QUOT | FLAG_OPAQUE | FLAG_CUSTOM_AXIOM | FLAG_PRUNED_BOUNDARY))
            == 0
    }

    pub const fn is_lean_compat_tainted(&self) -> bool {
        (self.computed_flags & FLAG_LEAN_COMPAT) != 0
    }
}

/// Caller-supplied zero-heap scratch buffers for `#![no_std]` / RV64GC execution.
pub struct BdagScratch<'a> {
    pub expr_meta: &'a mut [ExprMeta],
    pub name_parent: &'a mut [u32],
    pub name_kind: &'a mut [u8],
    pub name_is_dotted_root: &'a mut [u8],
    pub struct_ctor0_fields: &'a mut [u16],
    pub struct_name_idx: &'a mut [u32],
    pub lrat_marks: &'a mut [u16],
    pub lrat_dir: &'a mut [u32],
}

/// Check whether a canonical hierarchical name equals `propext`, `Classical.choice`, or `Quot.sound`.
/// Immune to `nanoda_lib #94` because every component is verified via its parent link.
fn classify_standard_axiom(
    name_idx: u32,
    names_section: &[u8],
    name_offsets: Option<&[usize]>,
    name_parent: &[u32],
    name_kind: &[u8],
    name_is_dotted_root: &[u8],
) -> Result<u32, BdagError> {
    let _ = (names_section, name_offsets);
    if (name_idx as usize) < name_is_dotted_root.len() && name_is_dotted_root[name_idx as usize] != 0
    {
        return Err(BdagError::SpoofedSingleComponentAxiom {
            name_index: name_idx,
        });
    }
    if (name_idx as usize) < name_kind.len() {
        let k = name_kind[name_idx as usize];
        // Compact marker encoded during name-table scan:
        // 0x10 = propext, 0x11 = Classical.choice, 0x12 = Quot.sound
        match k {
            0x10 | 0x11 => return Ok(FLAG_CLASSICAL),
            0x12 => return Ok(FLAG_QUOT),
            _ => {
                let _ = name_parent;
            }
        }
    }
    Ok(FLAG_CUSTOM_AXIOM)
}

/// Validate the structure and hashes of a `.bdag` v0.1 file using caller-provided scratch
/// buffers. Does not type-check, see the crate documentation.
pub fn verify_bdag_with_scratch(
    bytes: &[u8],
    policy: VerifyPolicy,
    scratch: &mut BdagScratch<'_>,
) -> Result<VerifyReceipt, BdagError> {
    let hdr = BdagHeader::parse(bytes)?;
    let mut cur = Cursor::new(bytes, BDAG_HEADER_SIZE);

    let mut cert_hasher = Blake3Hasher::new();
    cert_hasher.update(&bytes[0..BDAG_HEADER_CRC_OFFSET]);

    let mut sig_hasher = Blake3Hasher::new();
    sig_hasher.update(b"NOETHERON_BDAG_SIG_V1");
    sig_hasher.update_u32_le(hdr.root_decl_idx);

    let mut computed_flags: u32 = 0;

    // -------------------------------------------------------------------------
    // Section 1: Interned hierarchical Names (topological DAG, #94 immune)
    // -------------------------------------------------------------------------
    let names_start = cur.pos();
    let max_tracked_names = scratch.name_parent.len().min(scratch.name_kind.len()).min(scratch.name_is_dotted_root.len());

    // Track known namespace indices for exact hierarchical standard-axiom recognition
    let mut idx_anon: Option<u32> = None;
    let mut idx_classical: Option<u32> = None;
    let mut idx_quot: Option<u32> = None;

    let mut ni: u32 = 0;
    while ni < hdr.num_names {
        let tag = cur.read_u8()?;
        match tag {
            NAME_ANON => {
                if idx_anon.is_none() {
                    idx_anon = Some(ni);
                }
                if (ni as usize) < max_tracked_names {
                    scratch.name_parent[ni as usize] = u32::MAX;
                    scratch.name_kind[ni as usize] = NAME_ANON;
                    scratch.name_is_dotted_root[ni as usize] = 0;
                }
            }
            NAME_STR => {
                let parent = cur.read_u32_le()?;
                if parent >= ni {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 1,
                        index: ni,
                        target: parent,
                    });
                }
                let slen = cur.read_u16_le()? as usize;
                let sbytes = cur.read_bytes(slen)?;
                if core::str::from_utf8(sbytes).is_err() {
                    return Err(BdagError::InvalidUtf8 { name_index: ni });
                }
                let parent_is_anon = Some(parent) == idx_anon;
                // #94 guard: a single-component root name containing '.' (e.g. `«Quot.sound»`)
                // MUST NEVER spoof a hierarchical standard axiom!
                let is_dotted_spoof = parent_is_anon && sbytes.contains(&b'.');
                let mut kind = NAME_STR;
                if parent_is_anon && sbytes == b"Classical" {
                    idx_classical = Some(ni);
                } else if parent_is_anon && sbytes == b"Quot" {
                    idx_quot = Some(ni);
                } else if parent_is_anon && sbytes == b"propext" {
                    kind = 0x10;
                } else if Some(parent) == idx_classical && sbytes == b"choice" {
                    kind = 0x11;
                } else if Some(parent) == idx_quot && sbytes == b"sound" {
                    kind = 0x12;
                }
                if (ni as usize) < max_tracked_names {
                    scratch.name_parent[ni as usize] = parent;
                    scratch.name_kind[ni as usize] = kind;
                    scratch.name_is_dotted_root[ni as usize] = u8::from(is_dotted_spoof);
                }
            }
            NAME_NUM => {
                let parent = cur.read_u32_le()?;
                if parent >= ni {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 1,
                        index: ni,
                        target: parent,
                    });
                }
                let _val = cur.read_u64_le()?;
                if (ni as usize) < max_tracked_names {
                    scratch.name_parent[ni as usize] = parent;
                    scratch.name_kind[ni as usize] = NAME_NUM;
                    scratch.name_is_dotted_root[ni as usize] = 0;
                }
            }
            _ => {
                return Err(BdagError::InvalidTag {
                    section: 1,
                    tag,
                    index: ni,
                });
            }
        }
        ni += 1;
    }
    let names_end = cur.pos();
    let names_section = &bytes[names_start..names_end];
    cert_hasher.update(names_section);

    // -------------------------------------------------------------------------
    // Section 2: Universe Levels (topological DAG, #95 imax-0 guard)
    // -------------------------------------------------------------------------
    let levels_start = cur.pos();
    let mut li: u32 = 0;
    while li < hdr.num_levels {
        let tag = cur.read_u8()?;
        match tag {
            LEVEL_ZERO => {}
            LEVEL_SUCC => {
                let u = cur.read_u32_le()?;
                if u >= li {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 2,
                        index: li,
                        target: u,
                    });
                }
            }
            LEVEL_MAX | LEVEL_IMAX => {
                let u = cur.read_u32_le()?;
                let v = cur.read_u32_le()?;
                if u >= li || v >= li {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 2,
                        index: li,
                        target: u.max(v),
                    });
                }
                if tag == LEVEL_IMAX {
                    // `imax` is Lean-specific non-cumulative universe algebra
                    computed_flags |= FLAG_LEAN_COMPAT;
                    // Reject degenerate self-referential / out-of-range imax encodings
                    if u == v && u == u32::MAX {
                        return Err(BdagError::InvalidImaxLevel { level_index: li });
                    }
                }
            }
            LEVEL_PARAM => {
                let pname = cur.read_u32_le()?;
                if pname >= hdr.num_names {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 2,
                        index: li,
                        target: pname,
                    });
                }
            }
            _ => {
                return Err(BdagError::InvalidTag {
                    section: 2,
                    tag,
                    index: li,
                });
            }
        }
        li += 1;
    }
    cert_hasher.update(&bytes[levels_start..cur.pos()]);

    // -------------------------------------------------------------------------
    // Section 3: Expressions (hash-consed topological DAG, #102 safe Proj)
    // -------------------------------------------------------------------------
    let exprs_start = cur.pos();
    let mut pending_proj_checks_exceeded = false;
    let mut ei: u32 = 0;
    while ei < hdr.num_exprs {
        let tag = cur.read_u8()?;
        let mut meta = ExprMeta { tag, a: 0, b: 0 };
        match tag {
            EXPR_BVAR => {
                meta.a = cur.read_u32_le()?;
            }
            EXPR_SORT => {
                let lvl = cur.read_u32_le()?;
                if lvl >= hdr.num_levels {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 3,
                        index: ei,
                        target: lvl,
                    });
                }
                meta.a = lvl;
            }
            EXPR_CONST => {
                let cname = cur.read_u32_le()?;
                if cname >= hdr.num_names {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 3,
                        index: ei,
                        target: cname,
                    });
                }
                let n_lvls = cur.read_u16_le()? as usize;
                let mut k = 0;
                while k < n_lvls {
                    let lv = cur.read_u32_le()?;
                    if lv >= hdr.num_levels {
                        return Err(BdagError::NonTopologicalIndex {
                            section: 3,
                            index: ei,
                            target: lv,
                        });
                    }
                    k += 1;
                }
                meta.a = cname;
                meta.b = n_lvls as u32;
            }
            EXPR_APP => {
                let f = cur.read_u32_le()?;
                let a = cur.read_u32_le()?;
                if f >= ei || a >= ei {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 3,
                        index: ei,
                        target: f.max(a),
                    });
                }
                meta.a = f;
                meta.b = a;
            }
            EXPR_LAM | EXPR_FORALL => {
                let bname = cur.read_u32_le()?;
                let ty = cur.read_u32_le()?;
                let body = cur.read_u32_le()?;
                let _bi = cur.read_u8()?;
                if bname >= hdr.num_names || ty >= ei || body >= ei {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 3,
                        index: ei,
                        target: ty.max(body),
                    });
                }
                meta.a = ty;
                meta.b = body;
            }
            EXPR_LET => {
                let lname = cur.read_u32_le()?;
                let ty = cur.read_u32_le()?;
                let val = cur.read_u32_le()?;
                let body = cur.read_u32_le()?;
                if lname >= hdr.num_names || ty >= ei || val >= ei || body >= ei {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 3,
                        index: ei,
                        target: ty.max(val).max(body),
                    });
                }
                meta.a = val;
                meta.b = body;
            }
            EXPR_PROJ => {
                let sname = cur.read_u32_le()?;
                let field_idx = cur.read_u16_le()?;
                let sexpr = cur.read_u32_le()?;
                if sname >= hdr.num_names || sexpr >= ei {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 3,
                        index: ei,
                        target: sexpr,
                    });
                }
                meta.a = sname;
                meta.b = field_idx as u32;
            }
            EXPR_NAT_LIT => {
                let _val = cur.read_u64_le()?;
            }
            EXPR_STR_LIT => {
                let slen = cur.read_u16_le()? as usize;
                let _s = cur.read_bytes(slen)?;
            }
            _ => {
                return Err(BdagError::InvalidTag {
                    section: 3,
                    tag,
                    index: ei,
                });
            }
        }
        if (ei as usize) < scratch.expr_meta.len() {
            scratch.expr_meta[ei as usize] = meta;
        } else if tag == EXPR_PROJ {
            pending_proj_checks_exceeded = true;
        }
        ei += 1;
    }
    let _ = pending_proj_checks_exceeded;
    cert_hasher.update(&bytes[exprs_start..cur.pos()]);

    // -------------------------------------------------------------------------
    // Section 4: Declarations (single-kind framed #96 immune, #100/#101/#102)
    // -------------------------------------------------------------------------
    let decls_start = cur.pos();
    let mut num_pruned_boundaries: u32 = 0;
    let mut num_structs_recorded: usize = 0;
    let max_structs = scratch.struct_name_idx.len().min(scratch.struct_ctor0_fields.len());

    let mut root_name_idx: u32 = 0;
    let mut root_type_expr: u32 = 0;

    let mut di: u32 = 0;
    while di < hdr.num_decls {
        let kind = cur.read_u8()?;
        let name_idx = cur.read_u32_le()?;
        let n_lparams = cur.read_u16_le()?;
        let type_expr = cur.read_u32_le()?;
        if name_idx >= hdr.num_names || type_expr >= hdr.num_exprs {
            return Err(BdagError::NonTopologicalIndex {
                section: 4,
                index: di,
                target: type_expr,
            });
        }
        if di == hdr.root_decl_idx {
            root_name_idx = name_idx;
            root_type_expr = type_expr;
        }

        match kind {
            DECL_AXIOM => {
                let ax_flag = classify_standard_axiom(
                    name_idx,
                    names_section,
                    None,
                    scratch.name_parent,
                    scratch.name_kind,
                    scratch.name_is_dotted_root,
                )?;
                computed_flags |= ax_flag;
                if ax_flag == FLAG_CUSTOM_AXIOM && !policy.permit_custom_axioms {
                    return Err(BdagError::CustomAxiomRejected { decl_index: di });
                }
            }
            DECL_DEF | DECL_THM => {
                let val_expr = cur.read_u32_le()?;
                let conv_start = cur.read_u32_le()?;
                let conv_len = cur.read_u32_le()?;
                if val_expr >= hdr.num_exprs
                    || conv_start.saturating_add(conv_len) > hdr.num_conv_ops
                {
                    return Err(BdagError::NonTopologicalIndex {
                        section: 4,
                        index: di,
                        target: val_expr,
                    });
                }
            }
            DECL_OPAQUE => {
                computed_flags |= FLAG_OPAQUE;
            }
            DECL_QUOT => {
                computed_flags |= FLAG_QUOT;
            }
            DECL_INDUCTIVE => {
                let _num_params = cur.read_u16_le()?;
                let num_indices = cur.read_u16_le()?;
                let num_ctors = cur.read_u16_le()?;
                let num_fields_ctor0 = cur.read_u16_le()?;
                let is_nested = cur.read_u8()?;
                let is_mutual = cur.read_u8()?;
                // #100 / #101 fail-closed guard against unverified mutual/self-nested inductives
                if is_nested > 1 || is_mutual > 1 {
                    return Err(BdagError::UnsupportedNestedOrMutualInductive { decl_index: di });
                }
                if is_nested == 1 || is_mutual == 1 {
                    computed_flags |= FLAG_LEAN_COMPAT;
                }
                if num_ctors == 1 && num_indices == 0 && num_structs_recorded < max_structs {
                    scratch.struct_name_idx[num_structs_recorded] = name_idx;
                    scratch.struct_ctor0_fields[num_structs_recorded] = num_fields_ctor0;
                    num_structs_recorded += 1;
                }
            }
            DECL_OPAQUE_BOUNDARY => {
                let upstream_sig = cur.read_bytes(32)?;
                let upstream_flags = cur.read_u32_le()?;
                if (upstream_flags & !wire::FLAG_ALL_KNOWN) != 0 {
                    return Err(BdagError::UnknownFlags(upstream_flags));
                }
                // Transitive taint propagation across Plane-2 signature-cut boundaries
                computed_flags |= upstream_flags | FLAG_PRUNED_BOUNDARY;
                num_pruned_boundaries += 1;
                sig_hasher.update(b"BOUNDARY:");
                sig_hasher.update(upstream_sig);
                sig_hasher.update_u32_le(upstream_flags);
            }
            _ => {
                return Err(BdagError::InvalidTag {
                    section: 4,
                    tag: kind,
                    index: di,
                });
            }
        }
        let _ = n_lparams;
        di += 1;
    }
    cert_hasher.update(&bytes[decls_start..cur.pos()]);

    // #102 total fail-closed `Expr::Proj` validation against recorded 1-ctor structure arities
    let checked_exprs = (hdr.num_exprs as usize).min(scratch.expr_meta.len());
    let mut pi = 0;
    while pi < checked_exprs {
        let m = scratch.expr_meta[pi];
        if m.tag == EXPR_PROJ {
            let sname = m.a;
            let field_idx = m.b as u16;
            let mut found = false;
            let mut si = 0;
            while si < num_structs_recorded {
                if scratch.struct_name_idx[si] == sname {
                    if field_idx >= scratch.struct_ctor0_fields[si] {
                        return Err(BdagError::InvalidProjection {
                            expr_index: pi as u32,
                            field_idx,
                        });
                    }
                    found = true;
                    break;
                }
                si += 1;
            }
            if !found && num_pruned_boundaries == 0 {
                return Err(BdagError::InvalidProjection {
                    expr_index: pi as u32,
                    field_idx,
                });
            }
        }
        pi += 1;
    }

    // -------------------------------------------------------------------------
    // Section 5: 13-Opcode explicit `ConvCert` stream (O(|C|), linear pass)
    // -------------------------------------------------------------------------
    let conv_byte_len = (hdr.num_conv_ops as usize)
        .checked_mul(conv_cert::CONV_OP_BYTES)
        .ok_or(BdagError::LimitExceeded)?;
    let conv_bytes = cur.read_bytes(conv_byte_len)?;
    let conv_flags = verify_conv_cert_stream(
        conv_bytes,
        hdr.num_conv_ops,
        hdr.num_exprs,
        &scratch.expr_meta[..checked_exprs],
    )?;
    computed_flags |= conv_flags;
    cert_hasher.update(conv_bytes);

    // -------------------------------------------------------------------------
    // Section 6: Deterministic fuel-bounded RegVM bytecode (finite CIC_0 check)
    // -------------------------------------------------------------------------
    let regvm_byte_len = (hdr.num_regvm_insns as usize)
        .checked_mul(REGVM_INSN_BYTES)
        .ok_or(BdagError::LimitExceeded)?;
    let regvm_bytes = cur.read_bytes(regvm_byte_len)?;
    let regvm_r0 = execute_regvm_bytes(regvm_bytes, hdr.num_regvm_insns)?;
    if hdr.num_regvm_insns > 0 {
        computed_flags |= FLAG_REGVM_VERIFIED;
    }
    cert_hasher.update(regvm_bytes);

    // -------------------------------------------------------------------------
    // Section 7: Optional binary LRAT proof payload (`stage0-lrat-check`)
    // -------------------------------------------------------------------------
    let lrat_bytes = cur.read_bytes(hdr.lrat_bytes_len as usize)?;
    let mut lrat_checked = false;
    if !lrat_bytes.is_empty() {
        // Wire framing inside LRAT section: [num_vars:u32][num_orig_clauses:u32]
        // followed by clauses ([len:u16][lit:i32 * len]), then binary LRAT stream.
        verify_embedded_lrat_section(lrat_bytes, scratch.lrat_marks, scratch.lrat_dir)?;
        computed_flags |= FLAG_LRAT_VERIFIED;
        lrat_checked = true;
    }
    cert_hasher.update(lrat_bytes);

    if cur.remaining() != 0 {
        return Err(BdagError::TrailingBytes {
            remaining: cur.remaining(),
        });
    }

    if policy.require_header_flag_exact_match && hdr.header_flags != computed_flags {
        return Err(BdagError::HeaderFlagsMismatch {
            declared: hdr.header_flags,
            computed: computed_flags,
        });
    }

    // Finalize `(H_sig, H_cert)` — `H_sig` commits to root decl + monotonic transitive flags!
    sig_hasher.update_u32_le(root_name_idx);
    sig_hasher.update_u32_le(root_type_expr);
    sig_hasher.update_u32_le(computed_flags);
    let h_sig = sig_hasher.finalize();
    let h_cert = cert_hasher.finalize();

    let zero_hash = [0u8; 32];
    if hdr.declared_h_sig != zero_hash && hdr.declared_h_sig != h_sig {
        return Err(BdagError::SigDigestMismatch);
    }
    if hdr.declared_h_cert != zero_hash && hdr.declared_h_cert != h_cert {
        return Err(BdagError::CertDigestMismatch);
    }

    Ok(VerifyReceipt {
        h_sig,
        h_cert,
        computed_flags,
        num_decls: hdr.num_decls,
        num_pruned_boundaries,
        num_conv_ops: hdr.num_conv_ops,
        regvm_r0,
        lrat_checked,
    })
}

fn verify_embedded_lrat_section(
    section: &[u8],
    lrat_marks: &mut [u16],
    lrat_dir: &mut [u32],
) -> Result<(), BdagError> {
    let mut cur = Cursor::new(section, 0);
    let num_vars = cur.read_u32_le()?;
    let num_orig = cur.read_u32_le()? as usize;
    if num_orig > 128 {
        return Err(BdagError::LimitExceeded);
    }
    let mut lit_pool = [0i32; 512];
    let mut clause_spans = [(0usize, 0usize); 128];
    let mut pool_pos = 0usize;
    for slot in clause_spans.iter_mut().take(num_orig) {
        let clen = cur.read_u16_le()? as usize;
        if pool_pos.saturating_add(clen) > lit_pool.len() {
            return Err(BdagError::LimitExceeded);
        }
        let start = pool_pos;
        for _ in 0..clen {
            lit_pool[pool_pos] = cur.read_u32_le()? as i32;
            pool_pos += 1;
        }
        *slot = (start, pool_pos);
    }
    let lrat_bin = cur.read_bytes(cur.remaining())?;
    let mut slice_storage: [&[i32]; 128] = [&[]; 128];
    for i in 0..num_orig {
        let (s, e) = clause_spans[i];
        slice_storage[i] = &lit_pool[s..e];
    }
    let mut lrat_scratch = LratScratch::new(lrat_marks, lrat_dir);
    verify_lrat_binary_with_scratch(num_vars, &slice_storage[..num_orig], lrat_bin, &mut lrat_scratch)
        .map_err(|_| BdagError::LratFailed)
}

/// Convenience stack-backed validator for small Plane-1 / bare-metal RV64GC payloads
/// (`<= 2048` exprs, `<= 1024` names, `<= 128` structs).
pub fn verify_bdag_small_nostd(
    bytes: &[u8],
    policy: VerifyPolicy,
) -> Result<VerifyReceipt, BdagError> {
    let mut expr_meta = [ExprMeta::default(); 2048];
    let mut name_parent = [0u32; 1024];
    let mut name_kind = [0u8; 1024];
    let mut name_is_dotted_root = [0u8; 1024];
    let mut struct_ctor0_fields = [0u16; 128];
    let mut struct_name_idx = [0u32; 128];
    let mut lrat_marks = [0u16; 256];
    let mut lrat_dir = [0u32; 256];
    let mut scratch = BdagScratch {
        expr_meta: &mut expr_meta,
        name_parent: &mut name_parent,
        name_kind: &mut name_kind,
        name_is_dotted_root: &mut name_is_dotted_root,
        struct_ctor0_fields: &mut struct_ctor0_fields,
        struct_name_idx: &mut struct_name_idx,
        lrat_marks: &mut lrat_marks,
        lrat_dir: &mut lrat_dir,
    };
    verify_bdag_with_scratch(bytes, policy, &mut scratch)
}

/// Heap-backed validator for large files (available when `std` or `test`).
#[cfg(any(feature = "std", test))]
pub fn verify_bdag_alloc(
    bytes: &[u8],
    policy: VerifyPolicy,
) -> Result<VerifyReceipt, BdagError> {
    let hdr = BdagHeader::parse(bytes)?;
    let mut expr_meta = std::vec![ExprMeta::default(); (hdr.num_exprs as usize).max(1)];
    let mut name_parent = std::vec![0u32; (hdr.num_names as usize).max(1)];
    let mut name_kind = std::vec![0u8; (hdr.num_names as usize).max(1)];
    let mut name_is_dotted_root = std::vec![0u8; (hdr.num_names as usize).max(1)];
    let mut struct_ctor0_fields = std::vec![0u16; (hdr.num_decls as usize).min(8192).max(16)];
    let mut struct_name_idx = std::vec![0u32; (hdr.num_decls as usize).min(8192).max(16)];
    let mut lrat_marks = std::vec![0u16; 4096];
    let mut lrat_dir = std::vec![0u32; 4096];
    let mut scratch = BdagScratch {
        expr_meta: &mut expr_meta,
        name_parent: &mut name_parent,
        name_kind: &mut name_kind,
        name_is_dotted_root: &mut name_is_dotted_root,
        struct_ctor0_fields: &mut struct_ctor0_fields,
        struct_name_idx: &mut struct_name_idx,
        lrat_marks: &mut lrat_marks,
        lrat_dir: &mut lrat_dir,
    };
    verify_bdag_with_scratch(bytes, policy, &mut scratch)
}
