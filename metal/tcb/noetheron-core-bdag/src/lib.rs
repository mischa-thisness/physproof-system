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
//! - names are unique, no name is declared twice, and constants refer to declared names.
//!   The order of declarations is not checked, so circular references are accepted;
//! - axioms other than `propext`, `Classical.choice` and `Quot.sound` are refused unless
//!   the policy permits them, and a one-component name such as `«Quot.sound»` does not
//!   count as one of them;
//! - projections of structures declared in the file stay within their field count. Other
//!   projections must name a boundary, whose field count is not known;
//! - the shape of each `ConvCert` step, see [`conv_cert`] for what that leaves open;
//! - the RegVM program runs to its end, and an embedded LRAT refutation refutes the CNF
//!   stored next to it. Neither is tied to the statement of the root declaration;
//! - `H_sig` and `H_cert` match the values declared in the header, if there are any.
//!
//! `H_cert` covers the bytes of the whole file. `H_sig` covers the kind, name, number of
//! universe parameters and type of the root declaration, the same for every boundary, and
//! the flags. Names of bound variables and their binder annotations are left out. Constants
//! enter `H_sig` by name, so two files can agree on `H_sig` and still define a constant
//! used in the root type differently.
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

/// Low bits of `BdagScratch::name_kind`: one of the `NAME_*` tags or a more specific kind.
const KIND_MASK: u8 = 0x0F;
const KIND_PROPEXT: u8 = 3;
const KIND_CHOICE: u8 = 4;
const KIND_QUOT_SOUND: u8 = 5;
/// `rec` or `rec_<n>`.
const KIND_RECURSOR: u8 = 6;
/// Single component with a dot in it, such as `«Quot.sound»`.
const KIND_DOTTED: u8 = 7;
/// High bits of `BdagScratch::name_kind`, set while the declarations are read.
const DECLARED: u8 = 0x80;
const INDUCTIVE: u8 = 0x40;
const BOUNDARY: u8 = 0x20;
/// Inductive without indices and with one constructor.
const STRUCTURE: u8 = 0x10;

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
///
/// The `name_*`, `level_*` and `expr_*` buffers need one element per table entry. A file
/// that does not fit is refused with [`BdagError::LimitExceeded`].
pub struct BdagScratch<'a> {
    pub name_hash: &'a mut [[u8; 32]],
    pub level_hash: &'a mut [[u8; 32]],
    pub expr_hash: &'a mut [[u8; 32]],
    pub expr_meta: &'a mut [ExprMeta],
    pub name_parent: &'a mut [u32],
    pub name_kind: &'a mut [u8],
    /// Hash table of names while the names are read. Afterwards, for an inductive type:
    /// constructors not yet seen (high half) and fields of the first one (low half).
    pub name_aux: &'a mut [u32],
    pub lrat_marks: &'a mut [u16],
    pub lrat_dir: &'a mut [u32],
}

/// Flag for an axiom called `propext`, `Classical.choice` or `Quot.sound`, else
/// `FLAG_CUSTOM_AXIOM`. Names are matched component by component (`nanoda_lib #94`).
fn classify_standard_axiom(name_idx: u32, name_kind: &[u8]) -> Result<u32, BdagError> {
    match name_kind[name_idx as usize] & KIND_MASK {
        KIND_PROPEXT | KIND_CHOICE => Ok(FLAG_CLASSICAL),
        KIND_QUOT_SOUND => Ok(FLAG_QUOT),
        KIND_DOTTED => Err(BdagError::SpoofedSingleComponentAxiom {
            name_index: name_idx,
        }),
        _ => Ok(FLAG_CUSTOM_AXIOM),
    }
}

/// Enters name `idx` into the open-addressing table `slots` (`u32::MAX` = free). Returns
/// false if an equal name is there already. Needs a free slot.
fn insert_unique(slots: &mut [u32], hashes: &[[u8; 32]], idx: u32) -> bool {
    let hash = &hashes[idx as usize];
    let mut at = wire::read_u32_le(hash, 0) as usize % slots.len();
    while slots[at] != u32::MAX {
        if hashes[slots[at] as usize] == *hash {
            return false;
        }
        at = (at + 1) % slots.len();
    }
    slots[at] = idx;
    true
}

/// Does the constant `name` refer to something the file declares?
///
/// The format does not list constructors and recursors. A child `T.rec` or `T.rec_<n>` of a
/// declared inductive `T` counts as its recursor. Any other undeclared child counts as a
/// constructor, for as many different names as `T` has constructors.
fn resolve_const(name: u32, scratch: &mut BdagScratch<'_>) -> bool {
    let kind = scratch.name_kind[name as usize];
    if kind & DECLARED != 0 {
        return true;
    }
    let parent = scratch.name_parent[name as usize] as usize;
    if parent >= scratch.name_kind.len() || scratch.name_kind[parent] & INDUCTIVE == 0 {
        return false;
    }
    if kind != KIND_RECURSOR {
        let Some(rest) = scratch.name_aux[parent].checked_sub(1 << 16) else {
            return false;
        };
        scratch.name_aux[parent] = rest;
    }
    scratch.name_kind[name as usize] |= DECLARED;
    true
}

/// Starts the digest of one table entry. References to other entries go in as their
/// digests, so equal digests mean equal content, wherever the entries sit in their tables.
#[inline(never)]
fn entry_hasher(section: u8, tag: u8) -> Blake3Hasher {
    let mut h = Blake3Hasher::new();
    h.update(&[section, tag]);
    h
}

/// Feeds the digest of entry `idx` of `table` into `h`.
#[inline(never)]
fn absorb(h: &mut Blake3Hasher, table: &[[u8; 32]], idx: u32) {
    h.update(&table[idx as usize]);
}

/// Validate the structure and hashes of a `.bdag` v0.1 file using caller-provided scratch
/// buffers. Does not type-check, see the crate documentation.
pub fn verify_bdag_with_scratch(
    bytes: &[u8],
    policy: VerifyPolicy,
    scratch: &mut BdagScratch<'_>,
) -> Result<VerifyReceipt, BdagError> {
    let hdr = BdagHeader::parse(bytes)?;
    let (num_names, num_exprs) = (hdr.num_names as usize, hdr.num_exprs as usize);
    let max_names = (scratch.name_hash.len())
        .min(scratch.name_parent.len())
        .min(scratch.name_kind.len())
        .min(scratch.name_aux.len());
    if num_names > max_names
        || hdr.num_levels as usize > scratch.level_hash.len()
        || num_exprs > scratch.expr_hash.len().min(scratch.expr_meta.len())
    {
        return Err(BdagError::LimitExceeded);
    }
    let mut cur = Cursor::new(bytes, BDAG_HEADER_SIZE);

    let mut cert_hasher = Blake3Hasher::new();
    cert_hasher.update(&bytes[0..BDAG_HEADER_CRC_OFFSET]);

    let mut sig_hasher = Blake3Hasher::new();
    sig_hasher.update(b"NOETHERON_BDAG_SIG_V2");

    let mut computed_flags: u32 = 0;

    // -------------------------------------------------------------------------
    // Section 1: Interned hierarchical Names (topological DAG, #94 immune)
    // -------------------------------------------------------------------------
    let names_start = cur.pos();
    // Track known namespace indices for exact hierarchical standard-axiom recognition
    let mut idx_anon: Option<u32> = None;
    let mut idx_classical: Option<u32> = None;
    let mut idx_quot: Option<u32> = None;
    scratch.name_aux[..num_names].fill(u32::MAX);

    let mut ni: u32 = 0;
    while ni < hdr.num_names {
        let tag = cur.read_u8()?;
        let mut h = entry_hasher(1, tag);
        match tag {
            NAME_ANON => {
                if idx_anon.is_none() {
                    idx_anon = Some(ni);
                }
                scratch.name_parent[ni as usize] = u32::MAX;
                scratch.name_kind[ni as usize] = NAME_ANON;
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
                let mut kind = NAME_STR;
                if parent_is_anon && sbytes == b"Classical" {
                    idx_classical = Some(ni);
                } else if parent_is_anon && sbytes == b"Quot" {
                    idx_quot = Some(ni);
                } else if parent_is_anon && sbytes == b"propext" {
                    kind = KIND_PROPEXT;
                } else if Some(parent) == idx_classical && sbytes == b"choice" {
                    kind = KIND_CHOICE;
                } else if Some(parent) == idx_quot && sbytes == b"sound" {
                    kind = KIND_QUOT_SOUND;
                } else if parent_is_anon && sbytes.contains(&b'.') {
                    kind = KIND_DOTTED;
                } else if sbytes == b"rec" || sbytes.starts_with(b"rec_") {
                    kind = KIND_RECURSOR;
                }
                scratch.name_parent[ni as usize] = parent;
                scratch.name_kind[ni as usize] = kind;
                absorb(&mut h, scratch.name_hash, parent);
                h.update_u32_le(slen as u32);
                h.update(sbytes);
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
                absorb(&mut h, scratch.name_hash, parent);
                h.update_u64_le(cur.read_u64_le()?);
                scratch.name_parent[ni as usize] = parent;
                scratch.name_kind[ni as usize] = NAME_NUM;
            }
            _ => {
                return Err(BdagError::InvalidTag {
                    section: 1,
                    tag,
                    index: ni,
                });
            }
        }
        scratch.name_hash[ni as usize] = h.finalize();
        if !insert_unique(&mut scratch.name_aux[..num_names], scratch.name_hash, ni) {
            return Err(BdagError::DuplicateName { name_index: ni });
        }
        ni += 1;
    }
    cert_hasher.update(&bytes[names_start..cur.pos()]);

    // -------------------------------------------------------------------------
    // Section 2: Universe Levels (topological DAG, #95 imax-0 guard)
    // -------------------------------------------------------------------------
    let levels_start = cur.pos();
    let mut li: u32 = 0;
    while li < hdr.num_levels {
        let tag = cur.read_u8()?;
        let mut h = entry_hasher(2, tag);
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
                absorb(&mut h, scratch.level_hash, u);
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
                absorb(&mut h, scratch.level_hash, u);
                absorb(&mut h, scratch.level_hash, v);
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
                absorb(&mut h, scratch.name_hash, pname);
            }
            _ => {
                return Err(BdagError::InvalidTag {
                    section: 2,
                    tag,
                    index: li,
                });
            }
        }
        scratch.level_hash[li as usize] = h.finalize();
        li += 1;
    }
    cert_hasher.update(&bytes[levels_start..cur.pos()]);

    // -------------------------------------------------------------------------
    // Section 3: Expressions (hash-consed topological DAG, #102 safe Proj)
    // -------------------------------------------------------------------------
    let exprs_start = cur.pos();
    let mut ei: u32 = 0;
    while ei < hdr.num_exprs {
        let tag = cur.read_u8()?;
        let mut meta = ExprMeta { tag, a: 0, b: 0 };
        let mut h = entry_hasher(3, tag);
        match tag {
            EXPR_BVAR => {
                meta.a = cur.read_u32_le()?;
                h.update_u32_le(meta.a);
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
                absorb(&mut h, scratch.level_hash, lvl);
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
                absorb(&mut h, scratch.name_hash, cname);
                h.update_u32_le(n_lvls as u32);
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
                    absorb(&mut h, scratch.level_hash, lv);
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
                absorb(&mut h, scratch.expr_hash, f);
                absorb(&mut h, scratch.expr_hash, a);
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
                // The name and annotation of the bound variable do not change the meaning.
                absorb(&mut h, scratch.expr_hash, ty);
                absorb(&mut h, scratch.expr_hash, body);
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
                absorb(&mut h, scratch.expr_hash, ty);
                absorb(&mut h, scratch.expr_hash, val);
                absorb(&mut h, scratch.expr_hash, body);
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
                absorb(&mut h, scratch.name_hash, sname);
                h.update_u32_le(field_idx as u32);
                absorb(&mut h, scratch.expr_hash, sexpr);
                meta.a = sname;
                meta.b = field_idx as u32;
            }
            EXPR_NAT_LIT => {
                h.update_u64_le(cur.read_u64_le()?);
            }
            EXPR_STR_LIT => {
                let slen = cur.read_u16_le()? as usize;
                h.update_u32_le(slen as u32);
                h.update(cur.read_bytes(slen)?);
            }
            _ => {
                return Err(BdagError::InvalidTag {
                    section: 3,
                    tag,
                    index: ei,
                });
            }
        }
        scratch.expr_meta[ei as usize] = meta;
        scratch.expr_hash[ei as usize] = h.finalize();
        ei += 1;
    }
    cert_hasher.update(&bytes[exprs_start..cur.pos()]);

    // -------------------------------------------------------------------------
    // Section 4: Declarations (single-kind framed #96 immune, #100/#101/#102)
    // -------------------------------------------------------------------------
    let decls_start = cur.pos();
    let mut num_pruned_boundaries: u32 = 0;

    let mut root = (0u8, 0u32, 0u16, 0u32);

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
            root = (kind, name_idx, n_lparams, type_expr);
        }
        if scratch.name_kind[name_idx as usize] & DECLARED != 0 {
            return Err(BdagError::DuplicateDeclaration {
                name_index: name_idx,
            });
        }
        let mut marks = DECLARED;

        match kind {
            DECL_AXIOM => {
                let ax_flag = classify_standard_axiom(name_idx, scratch.name_kind)?;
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
                marks |= INDUCTIVE;
                if num_ctors == 1 && num_indices == 0 {
                    marks |= STRUCTURE;
                }
                scratch.name_aux[name_idx as usize] =
                    (num_ctors as u32) << 16 | num_fields_ctor0 as u32;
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
                marks |= BOUNDARY;
                sig_hasher.update(b"BOUNDARY:");
                absorb(&mut sig_hasher, scratch.name_hash, name_idx);
                sig_hasher.update_u32_le(n_lparams as u32);
                absorb(&mut sig_hasher, scratch.expr_hash, type_expr);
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
        scratch.name_kind[name_idx as usize] |= marks;
        di += 1;
    }
    cert_hasher.update(&bytes[decls_start..cur.pos()]);

    // Constants must be declared, projections must fit the structure (`nanoda_lib #102`).
    let mut pi = 0;
    while pi < num_exprs {
        let m = scratch.expr_meta[pi];
        if m.tag == EXPR_CONST && !resolve_const(m.a, scratch) {
            return Err(BdagError::UnknownDeclarationRef {
                expr_index: pi as u32,
                name_index: m.a,
            });
        }
        if m.tag == EXPR_PROJ {
            let kind = scratch.name_kind[m.a as usize];
            let num_fields = scratch.name_aux[m.a as usize] & 0xFFFF;
            if kind & BOUNDARY == 0 && (kind & STRUCTURE == 0 || m.b >= num_fields) {
                return Err(BdagError::InvalidProjection {
                    expr_index: pi as u32,
                    field_idx: m.b as u16,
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
        &scratch.expr_meta[..num_exprs],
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

    let (root_kind, root_name, root_lparams, root_type) = root;
    sig_hasher.update(&[root_kind]);
    absorb(&mut sig_hasher, scratch.name_hash, root_name);
    sig_hasher.update_u32_le(root_lparams as u32);
    absorb(&mut sig_hasher, scratch.expr_hash, root_type);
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
/// (`<= 2048` exprs, `<= 1024` names, `<= 256` levels). Uses about 140 KiB
/// of stack. Callers with less must pass their own buffers to [`verify_bdag_with_scratch`].
pub fn verify_bdag_small_nostd(
    bytes: &[u8],
    policy: VerifyPolicy,
) -> Result<VerifyReceipt, BdagError> {
    let mut name_hash = [[0u8; 32]; 1024];
    let mut level_hash = [[0u8; 32]; 256];
    let mut expr_hash = [[0u8; 32]; 2048];
    let mut expr_meta = [ExprMeta::default(); 2048];
    let mut name_parent = [0u32; 1024];
    let mut name_kind = [0u8; 1024];
    let mut name_aux = [0u32; 1024];
    let mut lrat_marks = [0u16; 256];
    let mut lrat_dir = [0u32; 256];
    let mut scratch = BdagScratch {
        name_hash: &mut name_hash,
        level_hash: &mut level_hash,
        expr_hash: &mut expr_hash,
        expr_meta: &mut expr_meta,
        name_parent: &mut name_parent,
        name_kind: &mut name_kind,
        name_aux: &mut name_aux,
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
    let (names, exprs) = (hdr.num_names as usize, hdr.num_exprs as usize);
    let mut name_hash = std::vec![[0u8; 32]; names];
    let mut level_hash = std::vec![[0u8; 32]; hdr.num_levels as usize];
    let mut expr_hash = std::vec![[0u8; 32]; exprs];
    let mut expr_meta = std::vec![ExprMeta::default(); exprs];
    let mut name_parent = std::vec![0u32; names];
    let mut name_kind = std::vec![0u8; names];
    let mut name_aux = std::vec![0u32; names];
    let mut lrat_marks = std::vec![0u16; 4096];
    let mut lrat_dir = std::vec![0u32; 4096];
    let mut scratch = BdagScratch {
        name_hash: &mut name_hash,
        level_hash: &mut level_hash,
        expr_hash: &mut expr_hash,
        expr_meta: &mut expr_meta,
        name_parent: &mut name_parent,
        name_kind: &mut name_kind,
        name_aux: &mut name_aux,
        lrat_marks: &mut lrat_marks,
        lrat_dir: &mut lrat_dir,
    };
    verify_bdag_with_scratch(bytes, policy, &mut scratch)
}
