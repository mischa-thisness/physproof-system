#![forbid(unsafe_code)]

//! `#![no_std]` zero-allocation AArch64 `EL2` Stage-0 Verification Condition Generator (`VCG -> CNF`).
//!
//! Runs inside EL2 (`Stage-0` hypervisor monitor) directly over a `.pcbm` v1 header and raw
//! 32-bit ARMv8-A (`A64`) `.text` words without heap allocation, decoding every machine word,
//! checking all 6 hardware capability & termination invariants, and streaming the exact canonical
//! `VMP1` packed refutation CNF (`num_vars = 6`, `num_orig_clauses = 7`) expected by
//! `stage0_lrat_check::vmp::verify_vmp_container_against_vcg_cnf`.
//!
//! If any machine instruction violates CFI, EL0/EL2 privilege isolation, Stage-2 Arena bounds,
//! authorized MMIO aperture bounds, EL2 Monitor RAM disjointness, bounded loop WCET, or
//! authorized `SVC`/`HLT` termination, `emit_aarch64_stage0_vcg_packed_cnf` fails closed
//! immediately—closing the `VMP1` dummy-CNF substitution vector (`[[1], [-1]]`) on ARM64.
//!
//! One sweep in address order tracks an unsigned interval per register, with the same control-flow
//! rules as the RV64 gate (`vm-isa-rv64::stage0_vcg`):
//! - Forward branches: their register state is joined in at the target. The entry point is such a
//!   target too, so nothing is assumed about instructions before it.
//! - Loops `head..=back` closed by `SUBS iv, bound; B.LO head`, neither nested nor overlapping, and
//!   entered only at `head`. The body never writes `bound`, and writes `iv` only by adding positive
//!   immediates, at least one of them on every path from `head` to `back`. At `head` every other
//!   register written in the body becomes unknown, so one pass covers all iterations.
//! - `SP` is not tracked: its value is always unknown.

use vm_pcbm_format::{ISA_AARCH64, PcbmHeader};

use crate::decode::{Cond, Instruction, decode, reg};
use crate::kernel::PCBM_SVC_EXIT_SYSCALL;

/// Canonical variable count emitted by the Stage-0 AArch64 EL2 VCG refutation CNF.
pub const STAGE0_VCG_NUM_VARS: u32 = 6;
/// Canonical clause count (`6` discharged safety unit clauses + `1` negated target clause).
pub const STAGE0_VCG_NUM_CLAUSES: u32 = 7;
/// Exact byte length of the canonical packed `VMP1` VCG CNF (`6 * 2 + 7 = 19` bytes).
pub const STAGE0_VCG_PACKED_CNF_LEN: usize = 19;

/// Canonical 19-byte packed LEB128 wire representation of:
/// `[+1], [+2], [+3], [+4], [+5], [+6], [-1, -2, -3, -4, -5, -6]`.
pub const STAGE0_VCG_CANONICAL_PACKED_CNF: [u8; STAGE0_VCG_PACKED_CNF_LEN] = [
    2, 0, // Clause 1: [+1] CFI & non-privileged A64 decode
    4, 0, // Clause 2: [+2] Stage-2 Arena loads/stores strictly in-bounds
    6, 0, // Clause 3: [+3] MMIO loads/stores strictly within authorized PL011 aperture
    8, 0, // Clause 4: [+4] All effective addresses strictly disjoint from Stage-0 EL2 Monitor RAM
    10, 0, // Clause 5: [+5] Counted/acyclic loops & total WCET <= header.wcet_cycles
    12, 0, // Clause 6: [+6] Every EL0 exit (SVC #0) carries authorized exit ID (x8 == 93)
    3, 5, 7, 9, 11, 13, 0, // Clause 7: [-1, -2, -3, -4, -5, -6] (negated safety conjunction)
];

/// Canonical 11-byte binary `LRAT` UNSAT proof deriving empty clause `□` (ID 8)
/// from `[1, 2, 3, 4, 5, 6, 7]` in `O(|P|)` linear time.
pub const STAGE0_VCG_CANONICAL_LRAT: [u8; 11] = [b'a', 8, 0, 1, 2, 3, 4, 5, 6, 7, 0];

/// Explicit fail-closed AArch64 Stage-0 VCG rejection reasons.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage0VcgError {
    WrongIsa(u32),
    UnalignedTextSize(usize),
    CodeMonitorOverlap,
    IllegalOrPrivilegedInsn { pc: u64, word: u32 },
    InvalidControlFlowTarget { pc: u64, target: i128 },
    UnprovedIndirectJump { pc: u64 },
    FallthroughPastEnd,
    UnboundedBackwardBranch { pc: u64 },
    WcetBudgetExceeded { proved: u64, budget: u64 },
    MonitorVaultOverlap { pc: u64, lo: u64, hi: u64 },
    UnauthorizedMemoryWindow { pc: u64, lo: u64, hi: u64 },
    UnauthorizedExit { pc: u64 },
    CfgJoinTableOverflow { pc: u64 },
    OutputBufferTooSmall,
}

#[derive(Clone, Copy)]
struct RegBounds {
    lo: u64,
    hi: u64,
}

impl RegBounds {
    const fn top() -> Self {
        Self { lo: 0, hi: u64::MAX }
    }
    const fn exact(v: u64) -> Self {
        Self { lo: v, hi: v }
    }
    const fn is_exact(self) -> Option<u64> {
        if self.lo == self.hi { Some(self.lo) } else { None }
    }
    const fn join(self, other: Self) -> Self {
        Self {
            lo: if self.lo < other.lo { self.lo } else { other.lo },
            hi: if self.hi > other.hi { self.hi } else { other.hi },
        }
    }
}

#[derive(Clone, Copy)]
enum LastCmp {
    None,
    RegImm { lhs: u8, rhs_val: u64 },
    RegReg { lhs: u8, rhs: u8 },
}

impl LastCmp {
    /// The comparison still describes the registers after `rd` was written.
    const fn after_write(self, rd: u8) -> Self {
        match self {
            Self::RegImm { lhs, .. } if lhs == rd => Self::None,
            Self::RegReg { lhs, rhs } if lhs == rd || rhs == rd => Self::None,
            _ => self,
        }
    }
}

/// Bounded stack table of register states that wait at the target of a forward branch.
const MAX_PENDING_JOINS: usize = 12;

struct PendingJoins {
    slots: [(usize, [RegBounds; 32]); MAX_PENDING_JOINS],
    count: usize,
}

impl PendingJoins {
    fn record(&mut self, target_idx: usize, state: &[RegBounds; 32], pc: u64) -> Result<(), Stage0VcgError> {
        for slot in &mut self.slots[..self.count] {
            if slot.0 == target_idx {
                join_reg_file(&mut slot.1, state);
                return Ok(());
            }
        }
        if self.count >= MAX_PENDING_JOINS {
            return Err(Stage0VcgError::CfgJoinTableOverflow { pc });
        }
        self.slots[self.count] = (target_idx, *state);
        self.count += 1;
        Ok(())
    }

    fn take(&mut self, idx: usize) -> Option<[RegBounds; 32]> {
        let i = self.slots[..self.count].iter().position(|s| s.0 == idx)?;
        let state = self.slots[i].1;
        self.count -= 1;
        self.slots[i] = self.slots[self.count];
        Some(state)
    }

    fn any_within(&self, last: usize) -> bool {
        self.slots[..self.count].iter().any(|s| s.0 <= last)
    }
}

fn join_reg_file(dst: &mut [RegBounds; 32], src: &[RegBounds; 32]) {
    for (d, s) in dst.iter_mut().zip(src) {
        *d = d.join(*s);
    }
}

/// Register file about which nothing is known.
const fn unknown_regs() -> [RegBounds; 32] {
    let mut regs = [RegBounds::top(); 32];
    regs[reg::XZR as usize] = RegBounds::exact(0);
    regs
}

#[inline]
const fn ranges_overlap(a_base: u64, a_end: u64, b_base: u64, b_end: u64) -> bool {
    a_base < b_end && b_base < a_end
}

#[inline]
fn read_gpr(regs: &[RegBounds; 32], r: u8) -> RegBounds {
    if r == reg::XZR {
        RegBounds::exact(0)
    } else {
        regs[(r & 0x1F) as usize]
    }
}

/// Reads a register from an operand slot in which index 31 means `SP`, whose value is not tracked.
#[inline]
fn read_gpr_sp(regs: &[RegBounds; 32], r: u8) -> RegBounds {
    if r == reg::SP {
        RegBounds::top()
    } else {
        read_gpr(regs, r)
    }
}

#[inline]
fn write_gpr(regs: &mut [RegBounds; 32], r: u8, b: RegBounds) {
    if r != reg::XZR {
        regs[(r & 0x1F) as usize] = b;
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn check_mem_access(
    pc: u64,
    base: RegBounds,
    offset: u16,
    width: u64,
    is_store: bool,
    header: &PcbmHeader,
    code_base: u64,
    code_end: u64,
    mon_base: u64,
    mon_end: u64,
) -> Result<(bool, bool), Stage0VcgError> {
    let off = offset as u64;
    let lo = base
        .lo
        .checked_add(off)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo: base.lo, hi: base.hi })?;
    let hi_base = base
        .hi
        .checked_add(off)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo: base.lo, hi: base.hi })?;
    let hi_end = hi_base
        .checked_add(width)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_base })?;

    if ranges_overlap(lo, hi_end, mon_base, mon_end) {
        return Err(Stage0VcgError::MonitorVaultOverlap { pc, lo, hi: hi_end });
    }
    // The header chooses the Arena and MMIO windows, so they may overlap the code.
    if is_store && ranges_overlap(lo, hi_end, code_base, code_end) {
        return Err(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_end });
    }

    let arena_end = header
        .arena_base
        .checked_add(header.arena_size)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_end })?;
    if lo >= header.arena_base && hi_end <= arena_end {
        return Ok((true, false));
    }

    let mmio_end = header
        .mmio_base
        .checked_add(header.mmio_size)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_end })?;
    if header.mmio_size > 0 && lo >= header.mmio_base && hi_end <= mmio_end {
        return Ok((false, true));
    }

    if !is_store && lo >= code_base && hi_end <= code_end {
        return Ok((false, false));
    }

    Err(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_end })
}

/// Base register, offset, width in bytes and store flag of a load or store.
const fn mem_op(insn: Instruction) -> Option<(u8, u16, u64, bool)> {
    match insn {
        Instruction::Ldrb { rn, offset, .. } => Some((rn, offset, 1, false)),
        Instruction::Ldrh { rn, offset, .. } => Some((rn, offset, 2, false)),
        Instruction::Ldrw { rn, offset, .. } => Some((rn, offset, 4, false)),
        Instruction::Ldrx { rn, offset, .. } => Some((rn, offset, 8, false)),
        Instruction::Strb { rn, offset, .. } => Some((rn, offset, 1, true)),
        Instruction::Strh { rn, offset, .. } => Some((rn, offset, 2, true)),
        Instruction::Strw { rn, offset, .. } => Some((rn, offset, 4, true)),
        Instruction::Strx { rn, offset, .. } => Some((rn, offset, 8, true)),
        _ => None,
    }
}

/// General-purpose register that `insn` writes, if any (index 31 is `XZR` or the untracked `SP`).
const fn dest_reg(insn: Instruction) -> Option<u8> {
    let rd = match insn {
        Instruction::Movz { rd, .. }
        | Instruction::Movk { rd, .. }
        | Instruction::Movn { rd, .. }
        | Instruction::Adr { rd, .. }
        | Instruction::Adrp { rd, .. }
        | Instruction::AddImm { rd, .. }
        | Instruction::SubImm { rd, .. }
        | Instruction::SubsImm { rd, .. }
        | Instruction::AndImm { rd, .. }
        | Instruction::OrrImm { rd, .. }
        | Instruction::LslImm { rd, .. }
        | Instruction::LsrImm { rd, .. }
        | Instruction::AddReg { rd, .. }
        | Instruction::SubReg { rd, .. }
        | Instruction::SubsReg { rd, .. }
        | Instruction::AndReg { rd, .. }
        | Instruction::OrrReg { rd, .. }
        | Instruction::EorReg { rd, .. }
        | Instruction::LslReg { rd, .. }
        | Instruction::LsrReg { rd, .. }
        | Instruction::Mul { rd, .. }
        | Instruction::Csel { rd, .. } => rd,
        Instruction::Ldrb { rt, .. }
        | Instruction::Ldrh { rt, .. }
        | Instruction::Ldrw { rt, .. }
        | Instruction::Ldrx { rt, .. }
        | Instruction::Mrs { rt, .. } => rt,
        Instruction::Bl { .. } => reg::LR,
        Instruction::Strb { .. }
        | Instruction::Strh { .. }
        | Instruction::Strw { .. }
        | Instruction::Strx { .. }
        | Instruction::B { .. }
        | Instruction::BCond { .. }
        | Instruction::Cbz { .. }
        | Instruction::Cbnz { .. }
        | Instruction::Ret { .. }
        | Instruction::Br { .. }
        | Instruction::Nop
        | Instruction::Csdb
        | Instruction::DsbSy
        | Instruction::Isb
        | Instruction::Svc { .. }
        | Instruction::Wfi
        | Instruction::Eret
        | Instruction::Msr { .. }
        | Instruction::Hvc { .. }
        | Instruction::Smc { .. }
        | Instruction::Hlt { .. } => return None,
    };
    if rd == reg::XZR { None } else { Some(rd) }
}

/// Whether `insn` is `ADD iv, iv, #k` with `k > 0`.
const fn advances(insn: Instruction, iv: u8) -> bool {
    matches!(insn, Instruction::AddImm { rd, rn, imm12, .. } if rd == iv && rn == iv && imm12 > 0)
}

#[inline]
fn fetch(text: &[u8], idx: usize) -> u32 {
    let o = idx * 4;
    u32::from_le_bytes([text[o], text[o + 1], text[o + 2], text[o + 3]])
}

#[derive(Clone, Copy)]
enum LoopBound {
    Imm(u64),
    Reg(u8),
}

#[derive(Clone, Copy)]
struct CountedLoop {
    head: usize,
    back: usize,
    iv: u8,
    bound: LoopBound,
    written: u32,
}

/// Finds the first backward conditional branch at or after `from` and checks the syntactic half of
/// the loop rule: not nested, closed by `SUBS iv, bound; B.LO`, and a body that never writes the
/// bound and writes `iv` only by adding a positive immediate.
fn next_counted_loop(text: &[u8], code_base: u64, from: usize) -> Result<Option<CountedLoop>, Stage0VcgError> {
    for back in from..(text.len() / 4) {
        let Ok(Instruction::BCond { cond, imm19 }) = decode(fetch(text, back)) else {
            continue;
        };
        if imm19 > 0 {
            continue;
        }
        let pc = code_base + (back as u64) * 4;
        let dist = (imm19.unsigned_abs() / 4) as usize;
        if dist > back {
            let target = (back as i128) * 4 + (imm19 as i128);
            return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
        }
        let head = back - dist;
        if cond != Cond::Cc || head < from {
            return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
        }

        // The last comparison in the body; the sweep checks that it is the one that reaches `back`.
        let mut cmp = None;
        for i in head..back {
            match decode(fetch(text, i)) {
                Ok(Instruction::SubsImm { rn, imm12, shift12, .. }) => {
                    let imm = if shift12 { (imm12 as u64) << 12 } else { imm12 as u64 };
                    cmp = Some((rn, LoopBound::Imm(imm)));
                }
                Ok(Instruction::SubsReg { rn, rm, .. }) => cmp = Some((rn, LoopBound::Reg(rm))),
                _ => {}
            }
        }
        let Some((iv, bound)) = cmp.filter(|c| c.0 != reg::XZR) else {
            return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
        };

        let mut written = 0u32;
        for i in head..back {
            if let Ok(insn) = decode(fetch(text, i))
                && let Some(rd) = dest_reg(insn)
            {
                let writes_bound = matches!(bound, LoopBound::Reg(b) if b == rd);
                if writes_bound || (rd == iv && !advances(insn, iv)) {
                    return Err(Stage0VcgError::UnboundedBackwardBranch { pc: code_base + (i as u64) * 4 });
                }
                written |= 1u32 << rd;
            }
        }
        return Ok(Some(CountedLoop { head, back, iv, bound, written }));
    }
    Ok(None)
}

/// Deterministically verifies all 6 Stage-0 AArch64 EL2 safety & WCET obligations over `text`
/// using bounded stack state (`0` heap) and writes the canonical packed `VMP1` refutation
/// CNF into `out_cnf`, returning `(num_vars, num_orig_clauses, bytes_written)`.
pub fn emit_aarch64_stage0_vcg_packed_cnf(
    header: &PcbmHeader,
    text: &[u8],
    code_base: u64,
    monitor_base: u64,
    monitor_size: u64,
    out_cnf: &mut [u8],
) -> Result<(u32, u32, usize), Stage0VcgError> {
    if out_cnf.len() < STAGE0_VCG_PACKED_CNF_LEN {
        return Err(Stage0VcgError::OutputBufferTooSmall);
    }
    if header.isa_id != ISA_AARCH64 {
        return Err(Stage0VcgError::WrongIsa(header.isa_id));
    }
    if text.is_empty() || (text.len() & 3) != 0 {
        return Err(Stage0VcgError::UnalignedTextSize(text.len()));
    }
    let code_end = code_base
        .checked_add(text.len() as u64)
        .ok_or(Stage0VcgError::CodeMonitorOverlap)?;
    let mon_end = monitor_base
        .checked_add(monitor_size)
        .ok_or(Stage0VcgError::CodeMonitorOverlap)?;
    if ranges_overlap(code_base, code_end, monitor_base, mon_end) {
        return Err(Stage0VcgError::CodeMonitorOverlap);
    }

    let check_mem = |pc: u64, regs: &[RegBounds; 32], insn: Instruction| match mem_op(insn) {
        Some((rn, offset, width, is_store)) => check_mem_access(
            pc, read_gpr_sp(regs, rn), offset, width, is_store, header, code_base, code_end, monitor_base, mon_end,
        )
        .map(|_| ()),
        None => Ok(()),
    };

    let n_insns = text.len() / 4;
    let mut regs = unknown_regs();
    let mut joins = PendingJoins { slots: [(usize::MAX, unknown_regs()); MAX_PENDING_JOINS], count: 0 };
    let mut fallthrough_live = true;
    let mut last_cmp = LastCmp::None;
    let mut extra_loop_cycles: u64 = 0;
    let mut terminal_exit = false;

    let entry = header.entry_offset as usize;
    if (entry & 3) != 0 || entry >= text.len() {
        return Err(Stage0VcgError::InvalidControlFlowTarget { pc: code_base, target: entry as i128 });
    }
    joins.record(entry / 4, &regs, code_base)?;

    let mut next_loop = next_counted_loop(text, code_base, 0)?;
    let mut iv_advanced = false;

    let mut idx = 0usize;
    while idx < n_insns {
        if let Some(incoming) = joins.take(idx) {
            if fallthrough_live {
                join_reg_file(&mut regs, &incoming);
            } else {
                regs = incoming;
            }
            last_cmp = LastCmp::None;
        } else if !fallthrough_live {
            regs = unknown_regs();
            last_cmp = LastCmp::None;
        }
        fallthrough_live = true;

        let off = idx * 4;
        let pc = code_base + (off as u64);
        let word = fetch(text, idx);
        let Ok(insn) = decode(word) else {
            return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc, word });
        };

        if let Some(lp) = next_loop
            && idx == lp.head
        {
            let limit = match lp.bound {
                LoopBound::Imm(v) => v,
                LoopBound::Reg(r) => read_gpr(&regs, r).is_exact().unwrap_or(0),
            };
            if limit == 0 || limit > (header.wcet_cycles as u64) || joins.any_within(lp.back) {
                return Err(Stage0VcgError::UnboundedBackwardBranch { pc: code_base + (lp.back as u64) * 4 });
            }
            // The back edge is taken only while `iv < limit`.
            let iv_hi = read_gpr(&regs, lp.iv).hi.max(limit - 1);
            for r in 0..reg::XZR {
                if (lp.written & (1u32 << r)) != 0 {
                    write_gpr(&mut regs, r, RegBounds::top());
                }
            }
            write_gpr(&mut regs, lp.iv, RegBounds { lo: 0, hi: iv_hi });
            last_cmp = LastCmp::None;
            iv_advanced = false;
            // An unknown start value may wrap in the first round, so up to `limit` rounds can follow it.
            let body_len = (lp.back - lp.head + 1) as u64;
            extra_loop_cycles = extra_loop_cycles.saturating_add(body_len.saturating_mul(limit));
        }
        if let Some(lp) = next_loop
            && idx >= lp.head
            && advances(insn, lp.iv)
            && !joins.any_within(lp.back)
        {
            iv_advanced = true;
        }

        terminal_exit = false;

        check_mem(pc, &regs, insn)?;
        let mut new_cmp = last_cmp;
        match insn {
            // Forbidden privileged / hypervisor / EL2-only instructions inside EL0 `.pcbm` payloads
            Instruction::Mrs { .. }
            | Instruction::Msr { .. }
            | Instruction::Eret
            | Instruction::Wfi
            | Instruction::Hvc { .. }
            | Instruction::Smc { .. } => {
                return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc, word });
            }

            // Wide move immediates
            Instruction::Movz { rd, imm16, hw } => {
                let v = (imm16 as u64) << ((hw as u64) * 16);
                write_gpr(&mut regs, rd, RegBounds::exact(v));
            }
            Instruction::Movn { rd, imm16, hw } => {
                let v = !((imm16 as u64) << ((hw as u64) * 16));
                write_gpr(&mut regs, rd, RegBounds::exact(v));
            }
            Instruction::Movk { rd, imm16, hw } => {
                let shift = (hw as u64) * 16;
                let mask = !(0xFFFFu64 << shift);
                let cur = read_gpr(&regs, rd);
                if let Some(c) = cur.is_exact() {
                    let v = (c & mask) | ((imm16 as u64) << shift);
                    write_gpr(&mut regs, rd, RegBounds::exact(v));
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }

            // PC-relative addressing
            Instruction::Adr { rd, imm } => {
                write_gpr(&mut regs, rd, RegBounds::exact(pc.wrapping_add(imm as i64 as u64)));
            }
            Instruction::Adrp { rd, imm } => {
                let page = pc & !0xFFF;
                write_gpr(&mut regs, rd, RegBounds::exact(page.wrapping_add(imm as u64)));
            }

            // Immediate arithmetic & logic
            Instruction::AddImm { rd, rn, imm12, shift12 } => {
                let imm = if shift12 { (imm12 as u64) << 12 } else { imm12 as u64 };
                let b = read_gpr_sp(&regs, rn);
                if let Some(c) = b.is_exact() {
                    write_gpr(&mut regs, rd, RegBounds::exact(c.wrapping_add(imm)));
                } else if let Some(hi) = b.hi.checked_add(imm) {
                    write_gpr(&mut regs, rd, RegBounds { lo: b.lo + imm, hi });
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }
            Instruction::SubImm { rd, rn, imm12, shift12 } => {
                let imm = if shift12 { (imm12 as u64) << 12 } else { imm12 as u64 };
                let b = read_gpr_sp(&regs, rn);
                if let Some(c) = b.is_exact() {
                    write_gpr(&mut regs, rd, RegBounds::exact(c.wrapping_sub(imm)));
                } else if b.lo >= imm {
                    write_gpr(&mut regs, rd, RegBounds { lo: b.lo - imm, hi: b.hi - imm });
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }
            Instruction::SubsImm { rd, rn, imm12, shift12 } => {
                let imm = if shift12 { (imm12 as u64) << 12 } else { imm12 as u64 };
                let b = read_gpr_sp(&regs, rn);
                new_cmp = LastCmp::RegImm { lhs: rn, rhs_val: imm };
                if let Some(c) = b.is_exact() {
                    write_gpr(&mut regs, rd, RegBounds::exact(c.wrapping_sub(imm)));
                } else if b.lo >= imm {
                    write_gpr(&mut regs, rd, RegBounds { lo: b.lo - imm, hi: b.hi - imm });
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }
            Instruction::AndImm { rd, rn, imm } => {
                let b = read_gpr(&regs, rn);
                if let Some(c) = b.is_exact() {
                    write_gpr(&mut regs, rd, RegBounds::exact(c & imm));
                } else {
                    write_gpr(&mut regs, rd, RegBounds { lo: 0, hi: imm.min(b.hi) });
                }
            }
            Instruction::OrrImm { rd, rn, imm } => {
                let b = read_gpr(&regs, rn);
                if let Some(c) = b.is_exact() {
                    write_gpr(&mut regs, rd, RegBounds::exact(c | imm));
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }
            Instruction::LslImm { rd, rn, shift } => {
                let b = read_gpr(&regs, rn);
                if let Some(c) = b.is_exact() {
                    write_gpr(&mut regs, rd, RegBounds::exact(c << (shift & 63)));
                } else if shift < 64 && b.hi <= (u64::MAX >> shift) {
                    write_gpr(&mut regs, rd, RegBounds { lo: b.lo << shift, hi: b.hi << shift });
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }
            Instruction::LsrImm { rd, rn, shift } => {
                let b = read_gpr(&regs, rn);
                let s = shift & 63;
                write_gpr(&mut regs, rd, RegBounds { lo: b.lo >> s, hi: b.hi >> s });
            }

            // Register arithmetic & logic
            Instruction::AddReg { rd, rn, rm } => {
                let a = read_gpr(&regs, rn);
                let b = read_gpr(&regs, rm);
                if let (Some(lo), Some(hi)) = (a.lo.checked_add(b.lo), a.hi.checked_add(b.hi)) {
                    write_gpr(&mut regs, rd, RegBounds { lo, hi });
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }
            Instruction::SubReg { rd, rn, rm } => {
                let a = read_gpr(&regs, rn);
                let b = read_gpr(&regs, rm);
                if let (Some(ca), Some(cb)) = (a.is_exact(), b.is_exact()) {
                    write_gpr(&mut regs, rd, RegBounds::exact(ca.wrapping_sub(cb)));
                } else if a.lo >= b.hi {
                    write_gpr(&mut regs, rd, RegBounds { lo: a.lo - b.hi, hi: a.hi - b.lo });
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }
            Instruction::SubsReg { rd, rn, rm } => {
                let a = read_gpr(&regs, rn);
                let b = read_gpr(&regs, rm);
                new_cmp = LastCmp::RegReg { lhs: rn, rhs: rm };
                if let (Some(ca), Some(cb)) = (a.is_exact(), b.is_exact()) {
                    write_gpr(&mut regs, rd, RegBounds::exact(ca.wrapping_sub(cb)));
                } else if a.lo >= b.hi {
                    write_gpr(&mut regs, rd, RegBounds { lo: a.lo - b.hi, hi: a.hi - b.lo });
                } else {
                    write_gpr(&mut regs, rd, RegBounds::top());
                }
            }
            Instruction::AndReg { rd, rn, rm } => {
                let a = read_gpr(&regs, rn);
                let b = read_gpr(&regs, rm);
                if let (Some(ca), Some(cb)) = (a.is_exact(), b.is_exact()) {
                    write_gpr(&mut regs, rd, RegBounds::exact(ca & cb));
                } else {
                    write_gpr(&mut regs, rd, RegBounds { lo: 0, hi: a.hi.min(b.hi) });
                }
            }
            Instruction::OrrReg { rd, rn, rm }
            | Instruction::EorReg { rd, rn, rm }
            | Instruction::LslReg { rd, rn, rm }
            | Instruction::LsrReg { rd, rn, rm }
            | Instruction::Mul { rd, rn, rm } => {
                let _ = (rn, rm);
                write_gpr(&mut regs, rd, RegBounds::top());
            }
            Instruction::Csel { rd, rn, rm, .. } => {
                let a = read_gpr(&regs, rn);
                let b = read_gpr(&regs, rm);
                write_gpr(&mut regs, rd, a.join(b));
            }

            // Memory Loads
            Instruction::Ldrb { rt, .. } => write_gpr(&mut regs, rt, RegBounds { lo: 0, hi: 0xFF }),
            Instruction::Ldrh { rt, .. } => write_gpr(&mut regs, rt, RegBounds { lo: 0, hi: 0xFFFF }),
            Instruction::Ldrw { rt, .. } => write_gpr(&mut regs, rt, RegBounds { lo: 0, hi: 0xFFFF_FFFF }),
            Instruction::Ldrx { rt, .. } => write_gpr(&mut regs, rt, RegBounds::top()),

            // Memory Stores: checked above
            Instruction::Strb { .. }
            | Instruction::Strh { .. }
            | Instruction::Strw { .. }
            | Instruction::Strx { .. } => {}

            // Branches & CFI
            Instruction::B { imm26 } => {
                let target = (off as i128) + (imm26 as i128);
                if target < 0 || (target & 3) != 0 || (target as usize) >= text.len() {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                }
                if imm26 <= 0 {
                    return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                }
                joins.record((target as usize) / 4, &regs, pc)?;
                fallthrough_live = false;
            }
            Instruction::Bl { imm26 } => {
                let target = (off as i128) + (imm26 as i128);
                if target < 0 || (target & 3) != 0 || (target as usize) >= text.len() || imm26 <= 0 {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                }
                write_gpr(&mut regs, reg::LR, RegBounds::exact(pc + 4));
                joins.record((target as usize) / 4, &regs, pc)?;
                fallthrough_live = false;
            }
            Instruction::Br { .. } | Instruction::Ret { .. } => {
                return Err(Stage0VcgError::UnprovedIndirectJump { pc });
            }
            Instruction::BCond { cond, imm19 } => {
                let target = (off as i128) + (imm19 as i128);
                if target < 0 || (target & 3) != 0 || (target as usize) >= text.len() {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                }
                let target_idx = (target as usize) / 4;
                if target_idx <= idx {
                    // Backward loop branch: `next_counted_loop` checked its shape, the state at
                    // `head` covers every iteration, and `iv` must have advanced by now. The
                    // comparison that set the flags must be the one the loop rule relied on.
                    let counted = next_loop.is_some_and(|lp| {
                        lp.back == idx
                            && match (last_cmp, lp.bound) {
                                (LastCmp::RegImm { lhs, rhs_val }, LoopBound::Imm(v)) => lhs == lp.iv && rhs_val == v,
                                (LastCmp::RegReg { lhs, rhs }, LoopBound::Reg(r)) => lhs == lp.iv && rhs == r,
                                _ => false,
                            }
                    });
                    if !counted || !iv_advanced {
                        return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                    }
                    next_loop = next_counted_loop(text, code_base, idx + 1)?;
                    iv_advanced = false;
                    idx += 1;
                    continue;
                }
                joins.record(target_idx, &regs, pc)?;
                if cond == Cond::Cs {
                    // Forward `B.HS +off`: on fallthrough, lhs <u bound!
                    let narrowed = match last_cmp {
                        LastCmp::RegImm { lhs, rhs_val } if lhs != reg::XZR && rhs_val > 0 => {
                            Some((lhs, rhs_val))
                        }
                        LastCmp::RegReg { lhs, rhs } if lhs != reg::XZR => {
                            read_gpr(&regs, rhs).is_exact().filter(|&v| v > 0).map(|v| (lhs, v))
                        }
                        _ => None,
                    };
                    if let Some((lhs, bound)) = narrowed {
                        let prev = read_gpr(&regs, lhs);
                        write_gpr(
                            &mut regs,
                            lhs,
                            RegBounds {
                                lo: prev.lo.min(bound - 1),
                                hi: prev.hi.min(bound - 1),
                            },
                        );
                    }
                }
            }
            Instruction::Cbz { imm19, .. } | Instruction::Cbnz { imm19, .. } => {
                let target = (off as i128) + (imm19 as i128);
                if target < 0 || (target & 3) != 0 || (target as usize) >= text.len() {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                }
                if imm19 <= 0 {
                    return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                }
                joins.record((target as usize) / 4, &regs, pc)?;
            }

            // Barriers (no-ops on GPR values, preserve last_cmp)
            Instruction::Nop | Instruction::Csdb | Instruction::DsbSy | Instruction::Isb => {}

            // Authorized EL0 exit (`SVC #0` with `x8 == 93`) or clean `HLT #0`
            Instruction::Svc { imm16 } => {
                if imm16 != 0 || read_gpr(&regs, reg::X8).is_exact() != Some(PCBM_SVC_EXIT_SYSCALL) {
                    return Err(Stage0VcgError::UnauthorizedExit { pc });
                }
                terminal_exit = true;
                fallthrough_live = false;
            }
            Instruction::Hlt { imm16 } => {
                if imm16 != 0 || read_gpr(&regs, reg::X8).is_exact() != Some(PCBM_SVC_EXIT_SYSCALL) {
                    return Err(Stage0VcgError::UnauthorizedExit { pc });
                }
                terminal_exit = true;
                fallthrough_live = false;
            }
        }
        last_cmp = match dest_reg(insn) {
            Some(rd) => new_cmp.after_write(rd),
            None => new_cmp,
        };

        idx += 1;
    }

    if !terminal_exit {
        return Err(Stage0VcgError::FallthroughPastEnd);
    }

    let proved_wcet = (n_insns as u64).saturating_add(extra_loop_cycles);
    if proved_wcet > (header.wcet_cycles as u64) {
        return Err(Stage0VcgError::WcetBudgetExceeded {
            proved: proved_wcet,
            budget: header.wcet_cycles as u64,
        });
    }

    out_cnf[..STAGE0_VCG_PACKED_CNF_LEN].copy_from_slice(&STAGE0_VCG_CANONICAL_PACKED_CNF);
    Ok((STAGE0_VCG_NUM_VARS, STAGE0_VCG_NUM_CLAUSES, STAGE0_VCG_PACKED_CNF_LEN))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::{Instruction::*, encode_const, reg::*};
    use crate::kernel::{
        EL0_ARENA_BASE, EL0_CODE_BASE, STAGE0_EL2_MONITOR_BASE, STAGE0_EL2_MONITOR_SIZE,
        verified_aarch64_uart_kernel_spec, verified_aarch64_uart_kernel_text,
    };
    use vm_pcbm_format::PcbmSpec;

    const EXIT: [Instruction; 2] = [Movz { rd: X8, imm16: 93, hw: 0 }, Svc { imm16: 0 }];
    const ARENA_X9: Instruction = Movz { rd: X9, imm16: 0x4003, hw: 1 };
    const STORE_X11: Instruction = Strb { rt: XZR, rn: X11, offset: 0 };

    const fn add(rd: u8, rn: u8, imm12: u16) -> Instruction {
        AddImm { rd, rn, imm12, shift12: false }
    }
    const fn cmp(rn: u8, imm12: u16) -> Instruction {
        SubsImm { rd: XZR, rn, imm12, shift12: false }
    }
    const fn b_lo(imm19: i32) -> Instruction {
        BCond { cond: Cond::Cc, imm19 }
    }

    /// Runs the gate over `body` followed by the authorised exit.
    fn gate(spec: PcbmSpec, body: &[Instruction]) -> Result<(u32, u32, usize), Stage0VcgError> {
        let mut text = [0u8; 256];
        let mut n = 0;
        for &insn in body.iter().chain(&EXIT) {
            text[n..n + 4].copy_from_slice(&encode_const(insn).to_le_bytes());
            n += 4;
        }
        gate_text(spec, &text[..n])
    }

    fn gate_text(spec: PcbmSpec, text: &[u8]) -> Result<(u32, u32, usize), Stage0VcgError> {
        let header = PcbmHeader::build_const(spec, text, &[]);
        let mut cnf = [0u8; STAGE0_VCG_PACKED_CNF_LEN];
        emit_aarch64_stage0_vcg_packed_cnf(
            &header, text, EL0_CODE_BASE, STAGE0_EL2_MONITOR_BASE, STAGE0_EL2_MONITOR_SIZE, &mut cnf,
        )
    }

    fn assert_window_refused(r: Result<(u32, u32, usize), Stage0VcgError>, at: u64) {
        match r {
            Err(Stage0VcgError::UnauthorizedMemoryWindow { pc, .. }) => assert_eq!(pc, EL0_CODE_BASE + at * 4),
            other => panic!("expected a refused store at instruction {at}, got {other:?}"),
        }
    }

    fn assert_unbounded(r: Result<(u32, u32, usize), Stage0VcgError>) {
        assert!(matches!(r, Err(Stage0VcgError::UnboundedBackwardBranch { .. })), "{r:?}");
    }

    const SPEC: PcbmSpec = verified_aarch64_uart_kernel_spec();

    #[test]
    fn sp_is_not_the_zero_register() {
        let body = [add(X9, SP, 0), Movz { rd: X10, imm16: 0x4003, hw: 1 }, AddReg { rd: X11, rn: X9, rm: X10 }, STORE_X11];
        assert_window_refused(gate(SPEC, &body), 3);
        assert_window_refused(gate(PcbmSpec { arena_base: 0, arena_size: 0x1000, ..SPEC }, &[Strb { rt: XZR, rn: SP, offset: 0 }]), 0);
    }

    #[test]
    fn a_store_into_the_code_is_refused_even_if_the_arena_covers_it() {
        let spec = PcbmSpec { arena_base: EL0_CODE_BASE, ..SPEC };
        let base = Movz { rd: X9, imm16: 0x4002, hw: 1 };
        assert_window_refused(gate(spec, &[base, Strb { rt: XZR, rn: X9, offset: 0 }]), 1);
        assert!(gate(spec, &[base, Ldrb { rt: X10, rn: X9, offset: 0 }]).is_ok());
    }

    #[test]
    fn instructions_before_the_entry_point_are_not_assumed_to_have_run() {
        let body = [ARENA_X9, Strb { rt: XZR, rn: X9, offset: 0 }];
        assert!(gate(SPEC, &body).is_ok());
        assert_window_refused(gate(PcbmSpec { entry_offset: 4, ..SPEC }, &body), 1);
        assert!(gate(PcbmSpec { entry_offset: 4, ..SPEC }, &[Nop, body[0], body[1]]).is_ok());
    }

    #[test]
    fn a_comparison_ends_when_its_register_is_rewritten() {
        let guarded = |first: Instruction, second: Instruction| {
            gate(SPEC, &[
                ARENA_X9, first, second,
                BCond { cond: Cond::Cs, imm19: 12 },
                AddReg { rd: X11, rn: X9, rm: X1 },
                STORE_X11,
            ])
        };
        assert!(guarded(Nop, cmp(X1, 128)).is_ok());
        assert_window_refused(guarded(Nop, SubsImm { rd: X1, rn: X1, imm12: 128, shift12: false }), 5);
        assert_window_refused(guarded(cmp(X1, 128), Ldrx { rt: X1, rn: X9, offset: 0 }), 5);
    }

    #[test]
    fn the_end_of_a_guard_does_not_bring_back_old_bounds() {
        // x1 is a valid Arena offset before the guard and unknown at the end of it.
        assert_window_refused(gate(SPEC, &[
            ARENA_X9,
            AndImm { rd: X1, rn: X0, imm: 0xFF },
            cmp(X1, 128),
            BCond { cond: Cond::Cs, imm19: 8 },
            Ldrx { rt: X1, rn: X9, offset: 0 },
            AddReg { rd: X11, rn: X9, rm: X1 },
            STORE_X11,
        ]), 6);
    }

    #[test]
    fn instructions_skipped_by_a_forward_branch_are_joined() {
        let rogue = Movz { rd: X11, imm16: 0x4004, hw: 1 };
        let valid = Movz { rd: X11, imm16: 0x4003, hw: 1 };
        for skip in [B { imm26: 8 }, Cbz { rt: X0, imm19: 8 }, Cbnz { rt: X0, imm19: 8 }, BCond { cond: Cond::Eq, imm19: 8 }] {
            assert_window_refused(gate(SPEC, &[rogue, skip, valid, STORE_X11]), 3);
        }
        assert!(gate(SPEC, &[valid, Cbz { rt: X0, imm19: 8 }, add(X11, X11, 8), STORE_X11]).is_ok());
        // An exit in the middle ends its path as well.
        assert_window_refused(gate(SPEC, &[rogue, Cbz { rt: X0, imm19: 16 }, valid, EXIT[0], EXIT[1], STORE_X11]), 5);
    }

    #[test]
    fn a_pointer_moved_by_the_loop_body_is_unknown_at_its_head() {
        assert_window_refused(gate(PcbmSpec { wcet_cycles: 1000, ..SPEC }, &[
            Movz { rd: X11, imm16: 0x4003, hw: 1 },
            Movz { rd: X13, imm16: 0, hw: 0 },
            STORE_X11,
            add(X11, X11, 0xFFF),
            add(X13, X13, 1),
            cmp(X13, 64),
            b_lo(-16),
        ]), 2);
    }

    #[test]
    fn only_loops_that_must_count_up_are_bounded() {
        let zero = Movz { rd: X13, imm16: 0, hw: 0 };
        assert!(gate(SPEC, &[zero, add(X13, X13, 1), cmp(X13, 8), b_lo(-8)]).is_ok());
        assert!(gate(SPEC, &[zero, add(X13, X13, 4), cmp(X13, 8), b_lo(-8)]).is_ok());
        // The counter is reset, lowered, or stepped by nothing.
        assert_unbounded(gate(SPEC, &[zero, zero, add(X13, X13, 1), cmp(X13, 8), b_lo(-12)]));
        let dec = SubImm { rd: X13, rn: X13, imm12: 1, shift12: false };
        assert_unbounded(gate(SPEC, &[zero, dec, add(X13, X13, 1), cmp(X13, 8), b_lo(-12)]));
        assert_unbounded(gate(SPEC, &[zero, add(X13, X13, 0), cmp(X13, 8), b_lo(-8)]));
        // A branch in the body can skip the step.
        assert_unbounded(gate(SPEC, &[zero, Cbz { rt: X0, imm19: 8 }, add(X13, X13, 1), cmp(X13, 8), b_lo(-12)]));
        // The body moves the bound.
        assert_unbounded(gate(SPEC, &[
            zero, Movz { rd: X14, imm16: 8, hw: 0 },
            add(X13, X13, 1), add(X14, X14, 1), SubsReg { rd: XZR, rn: X13, rm: X14 }, b_lo(-12),
        ]));
        // The loop is entered in the middle, or lies inside another loop.
        assert_unbounded(gate(SPEC, &[zero, B { imm26: 8 }, add(X13, X13, 1), cmp(X13, 8), b_lo(-8)]));
        assert_unbounded(gate(SPEC, &[
            zero, add(X13, X13, 1), cmp(X13, 8), b_lo(-8), add(X12, X12, 1), cmp(X12, 8), b_lo(-24),
        ]));
    }

    #[test]
    fn the_cycle_budget_covers_a_counter_that_wraps_in_the_first_round() {
        // 5 instructions, 3 of them in the loop: x0 = 2^64 - 1 at the start gives 1 + 8 rounds.
        let body = [add(X0, X0, 1), cmp(X0, 8), b_lo(-8)];
        assert_eq!(
            gate(PcbmSpec { wcet_cycles: 28, ..SPEC }, &body),
            Err(Stage0VcgError::WcetBudgetExceeded { proved: 29, budget: 28 })
        );
        assert!(gate(PcbmSpec { wcet_cycles: 29, ..SPEC }, &body).is_ok());
    }

    #[test]
    fn more_open_branches_than_the_table_holds_are_refused() {
        // The entry point is consumed at instruction 0, so 12 targets fit and the 13th does not.
        let fan = |n: usize| {
            let mut body = [Nop; 40];
            for (i, insn) in body.iter_mut().enumerate().take(n) {
                *insn = Cbz { rt: X0, imm19: 52 + 4 * i as i32 };
            }
            gate(SPEC, &body[..])
        };
        assert!(fan(12).is_ok(), "{:?}", fan(12));
        assert!(matches!(fan(13), Err(Stage0VcgError::CfgJoinTableOverflow { .. })));
    }

    #[test]
    fn the_built_in_kernel_is_still_accepted() {
        assert_eq!(EL0_ARENA_BASE, 0x4003_0000);
        assert_eq!(gate_text(SPEC, &verified_aarch64_uart_kernel_text()), Ok((6, 7, 19)));
    }
}
