#![forbid(unsafe_code)]

//! `#![no_std]` zero-allocation Stage-0 RV64IM Verification Condition Gate (`PR-0b`).
//!
//! Runs inside M-mode (`vm-stage0`) directly over a `.pcbm` v1 header and raw 32-bit
//! RV64IM `.text` words without heap allocation. One sweep in address order decodes every
//! machine word and tracks an unsigned interval per register, checking the 6 hardware
//! capability and termination obligations listed at `STAGE0_VCG_CANONICAL_PACKED_CNF`.
//!
//! Control flow accepted by the sweep:
//! - Forward branches and jumps. Their register state is joined in at the target.
//! - Loops `head..=back` closed by `BLTU iv, bound`, neither nested nor overlapping, and
//!   entered only at `head`. `bound` is a known constant that the body never writes. The
//!   body writes `iv` only by adding positive immediates, at least one of them on every
//!   path from `head` to `back`. At `head` every other register written in the body becomes
//!   unknown, so one pass over the body covers all iterations and all ways out of it.
//! - The authorised exit `ECALL`. Every other backward branch and every `JALR` is refused.
//!
//! `tests/gate_fuzz.rs` checks admitted random programs against the emulator, and
//! `tests/gate_regressions.rs` holds one program per rule.
//!
//! **Epistemic Boundary (`CNL-20261220-BC75`):** This crate is an imperative `#![no_std]`
//! Rust abstract-interpretation gate inside `metal/tcb/` (not yet Lean-verified; Lean-proved
//! RV64IM VCG is P1). The emitted 19-byte packed CNF (`STAGE0_VCG_CANONICAL_PACKED_CNF`) is
//! a deterministic wire-protocol admission token bound by `stage0-lrat-check`, NOT a
//! bit-precise SMT reduction of machine semantics.

use vm_pcbm_format::{CAP_FB_MMIO, CAP_UART_MMIO, ISA_RV64GC, PcbmHeader};

use crate::decode::{Instruction, decode, reg};
use crate::kernel::PCBM_ECALL_EXIT;

/// Canonical variable count emitted by the Stage-0 RV64IM VCG refutation CNF.
pub const STAGE0_VCG_NUM_VARS: u32 = 6;
/// Canonical clause count (`6` discharged safety unit clauses + `1` negated target clause).
pub const STAGE0_VCG_NUM_CLAUSES: u32 = 7;
/// Exact byte length of the canonical packed `VMP1` VCG CNF (`6 * 2 + 7 = 19` bytes).
pub const STAGE0_VCG_PACKED_CNF_LEN: usize = 19;

/// Canonical 19-byte packed LEB128 wire representation of:
/// `[+1], [+2], [+3], [+4], [+5], [+6], [-1, -2, -3, -4, -5, -6]`.
pub const STAGE0_VCG_CANONICAL_PACKED_CNF: [u8; STAGE0_VCG_PACKED_CNF_LEN] = [
    2, 0, // Clause 1: [+1] CFI & non-privileged RV64IM decode
    4, 0, // Clause 2: [+2] Arena memory loads/stores strictly in-bounds
    6, 0, // Clause 3: [+3] MMIO memory loads/stores strictly within authorized aperture
    8, 0, // Clause 4: [+4] All effective addresses strictly disjoint from Stage-0 Monitor RAM
    10, 0, // Clause 5: [+5] Counted backward loops & total WCET <= header.wcet_cycles
    12, 0, // Clause 6: [+6] Every U-mode ECALL carries authorized exit ID (a7 == 93)
    3, 5, 7, 9, 11, 13, 0, // Clause 7: [-1, -2, -3, -4, -5, -6] (negated safety conjunction)
];

/// Canonical 11-byte binary `LRAT` UNSAT proof deriving empty clause `□` (ID 8)
/// from `[1, 2, 3, 4, 5, 6, 7]` in `O(|P|)` linear time.
pub const STAGE0_VCG_CANONICAL_LRAT: [u8; 11] = [b'a', 8, 0, 1, 2, 3, 4, 5, 6, 7, 0];

/// Explicit fail-closed Stage-0 VCG rejection reasons.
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
    UnauthorizedEcall { pc: u64 },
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

/// Bounded stack table of pending forward CFG branch-merge states (`12 * 520 B ~= 6.2 KiB`).
const MAX_PENDING_JOINS: usize = 12;

fn record_forward_join(
    joins: &mut [(usize, [RegBounds; 32]); MAX_PENDING_JOINS],
    count: &mut usize,
    target_idx: usize,
    state: &[RegBounds; 32],
    pc: u64,
) -> Result<(), Stage0VcgError> {
    let mut i = 0usize;
    while i < *count {
        if joins[i].0 == target_idx {
            let mut r = 1usize;
            while r < 32 {
                joins[i].1[r] = joins[i].1[r].join(state[r]);
                r += 1;
            }
            return Ok(());
        }
        i += 1;
    }
    if *count >= MAX_PENDING_JOINS {
        return Err(Stage0VcgError::CfgJoinTableOverflow { pc });
    }
    joins[*count] = (target_idx, *state);
    *count += 1;
    Ok(())
}

fn take_forward_join(
    joins: &mut [(usize, [RegBounds; 32]); MAX_PENDING_JOINS],
    count: &mut usize,
    idx: usize,
) -> Option<[RegBounds; 32]> {
    let mut i = 0usize;
    while i < *count {
        if joins[i].0 == idx {
            let state = joins[i].1;
            *count -= 1;
            joins[i] = joins[*count];
            return Some(state);
        }
        i += 1;
    }
    None
}

/// True if a recorded forward branch or jump still has to land at or before `last`.
///
/// Every recorded target lies after the instruction being swept, so at index `i` this
/// means "some earlier branch jumps over `i` into `i+1..=last`".
fn join_pending_within(
    joins: &[(usize, [RegBounds; 32]); MAX_PENDING_JOINS],
    count: usize,
    last: usize,
) -> bool {
    joins[..count].iter().any(|j| j.0 <= last)
}

/// Destination register of a decoded instruction, or `x0` if it writes none.
#[inline]
const fn insn_dest_reg(insn: Instruction, word: u32) -> u8 {
    match insn {
        Instruction::Sb { .. }
        | Instruction::Sh { .. }
        | Instruction::Sw { .. }
        | Instruction::Sd { .. }
        | Instruction::Beq { .. }
        | Instruction::Bne { .. }
        | Instruction::Blt { .. }
        | Instruction::Bge { .. }
        | Instruction::Bltu { .. }
        | Instruction::Bgeu { .. }
        | Instruction::Fence
        | Instruction::FenceI
        | Instruction::Ecall
        | Instruction::Ebreak
        | Instruction::Mret
        | Instruction::Wfi => reg::ZERO,
        _ => ((word >> 7) & 0x1F) as u8,
    }
}

#[inline]
fn fetch(text: &[u8], idx: usize) -> u32 {
    let off = idx * 4;
    u32::from_le_bytes([text[off], text[off + 1], text[off + 2], text[off + 3]])
}

/// Counted loop `head..=back`, closed by `BLTU iv, bound` at `back`.
#[derive(Clone, Copy)]
struct CountedLoop {
    head: usize,
    back: usize,
    iv: u8,
    bound: u8,
    /// Bit `r` is set if some instruction of the loop writes `x{r}`.
    written: u32,
}

/// Finds the first backward (or self-targeting) conditional branch at or after `from`
/// and checks the syntactic half of the loop rule:
///
/// * it is `BLTU iv, bound` with `iv`, `bound` distinct and not `x0`;
/// * its target is at or after `from`, so accepted loops neither nest nor overlap;
/// * the body writes `iv` only through `ADDI iv, iv, k` with `k > 0`, and never `bound`.
fn next_counted_loop(
    text: &[u8],
    code_base: u64,
    from: usize,
) -> Result<Option<CountedLoop>, Stage0VcgError> {
    let mut back = from;
    while back < text.len() / 4 {
        let (iv, bound, imm) = match decode(fetch(text, back)) {
            Ok(Instruction::Bltu { rs1, rs2, imm }) if imm <= 0 => (rs1, rs2, imm),
            Ok(
                Instruction::Beq { imm, .. }
                | Instruction::Bne { imm, .. }
                | Instruction::Blt { imm, .. }
                | Instruction::Bge { imm, .. }
                | Instruction::Bgeu { imm, .. },
            ) if imm <= 0 => (reg::ZERO, reg::ZERO, imm),
            // Undecodable words are rejected by the sweep itself.
            _ => {
                back += 1;
                continue;
            }
        };
        let pc = code_base + (back as u64) * 4;
        let dist = (imm.unsigned_abs() / 4) as usize;
        if (imm & 3) != 0 || dist > back {
            let target = (back as i128) * 4 + (imm as i128);
            return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
        }
        let head = back - dist;
        if iv == reg::ZERO || bound == reg::ZERO || iv == bound || head < from {
            return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
        }
        let mut written = 0u32;
        let mut i = head;
        while i < back {
            let word = fetch(text, i);
            if let Ok(insn) = decode(word) {
                let rd = insn_dest_reg(insn, word);
                let counts_up =
                    matches!(insn, Instruction::Addi { rs1, imm, .. } if rs1 == iv && imm > 0);
                if rd == bound || (rd == iv && !counts_up) {
                    let pc = code_base + (i as u64) * 4;
                    return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                }
                written |= 1u32 << rd;
            }
            i += 1;
        }
        return Ok(Some(CountedLoop { head, back, iv, bound, written }));
    }
    Ok(None)
}

#[inline]
const fn ranges_overlap(a_base: u64, a_end: u64, b_base: u64, b_end: u64) -> bool {
    a_base < b_end && b_base < a_end
}

#[inline]
fn check_mem_access(
    pc: u64,
    base: RegBounds,
    imm: i32,
    width: u64,
    is_store: bool,
    header: &PcbmHeader,
    code_base: u64,
    code_end: u64,
    mon_base: u64,
    mon_end: u64,
) -> Result<(bool, bool), Stage0VcgError> {
    let lo = if imm >= 0 {
        base.lo.checked_add(imm as u64)
    } else {
        base.lo.checked_sub(imm.unsigned_abs() as u64)
    }
    .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo: base.lo, hi: base.hi })?;

    let hi_base = if imm >= 0 {
        base.hi.checked_add(imm as u64)
    } else {
        base.hi.checked_sub(imm.unsigned_abs() as u64)
    }
    .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo: base.lo, hi: base.hi })?;

    let hi_end = hi_base
        .checked_add(width)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_base })?;

    if ranges_overlap(lo, hi_end, mon_base, mon_end) {
        return Err(Stage0VcgError::MonitorVaultOverlap { pc, lo, hi: hi_end });
    }
    // A header whose windows cover the code must not turn into permission to rewrite it.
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
    // Without an MMIO capability bit the header's window authorises nothing.
    let has_mmio = (header.cap_flags & (CAP_UART_MMIO | CAP_FB_MMIO)) != 0;
    if has_mmio && lo >= header.mmio_base && hi_end <= mmio_end {
        return Ok((false, true));
    }

    if !is_store && lo >= code_base && hi_end <= code_end {
        return Ok((false, false));
    }

    Err(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_end })
}

/// Deterministically verifies all 6 Stage-0 RV64IM safety & WCET obligations over `text`
/// using bounded stack state (`0` heap) and writes the canonical packed `VMP1` refutation
/// CNF into `out_cnf`, returning `(num_vars, num_orig_clauses, bytes_written)`.
pub fn emit_rv64_stage0_vcg_packed_cnf(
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
    if header.isa_id != ISA_RV64GC {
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

    let n_insns = text.len() / 4;
    let mut regs = [RegBounds::top(); 32];
    regs[reg::ZERO as usize] = RegBounds::exact(0);

    // Sound forward-CFG merge table: every forward branch/JAL records its pre-branch
    // register state at `target_idx` so fallthrough narrowing never leaks past a merge point.
    let mut pending_joins = [(usize::MAX, [RegBounds::top(); 32]); MAX_PENDING_JOINS];
    let mut pending_join_count = 0usize;
    let mut fallthrough_live = true;
    let mut extra_loop_cycles: u64 = 0;
    let mut terminal_exit = false;

    // Execution starts at `entry_offset` with unknown registers, whatever precedes it.
    let entry = header.entry_offset as usize;
    if (entry & 3) != 0 || entry >= text.len() {
        return Err(Stage0VcgError::InvalidControlFlowTarget { pc: code_base, target: entry as i128 });
    }
    record_forward_join(&mut pending_joins, &mut pending_join_count, entry / 4, &regs, code_base)?;

    // The next loop at or after `idx`, and whether every path from its head to `idx`
    // has already incremented the induction register.
    let mut next_loop = next_counted_loop(text, code_base, 0)?;
    let mut iv_advanced = false;

    let mut idx = 0usize;
    while idx < n_insns {
        if let Some(incoming) = take_forward_join(&mut pending_joins, &mut pending_join_count, idx) {
            if fallthrough_live {
                let mut r = 1usize;
                while r < 32 {
                    regs[r] = regs[r].join(incoming[r]);
                    r += 1;
                }
            } else {
                regs = incoming;
                fallthrough_live = true;
            }
        } else if !fallthrough_live {
            // Unreachable/dead basic block after unconditional JAL/ECALL: still verify
            // conservatively under `top()` so hidden illegal or unguarded memory ops fail closed.
            regs = [RegBounds::top(); 32];
            regs[reg::ZERO as usize] = RegBounds::exact(0);
            fallthrough_live = true;
        }

        let off = idx * 4;
        let pc = code_base + (off as u64);
        let word = fetch(text, idx);
        let Ok(insn) = decode(word) else {
            return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc, word });
        };

        if let Some(lp) = next_loop
            && idx == lp.head
        {
            // Loop head: replace the entry state by one that holds on every iteration.
            // `bound` keeps its value. `iv` is either the entry value or, after the back
            // edge, below `limit`. Any other register written in the loop is unknown.
            let limit = regs[lp.bound as usize].is_exact().unwrap_or(0);
            if limit == 0
                || limit > (header.wcet_cycles as u64)
                || join_pending_within(&pending_joins, pending_join_count, lp.back)
            {
                let pc = code_base + (lp.back as u64) * 4;
                return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
            }
            let iv_hi = regs[lp.iv as usize].hi.max(limit - 1);
            let mut r = 1usize;
            while r < 32 {
                if (lp.written & (1u32 << r)) != 0 {
                    regs[r] = RegBounds::top();
                }
                r += 1;
            }
            regs[lp.iv as usize] = RegBounds { lo: 0, hi: iv_hi };
            iv_advanced = false;
            // `iv` may wrap on the first iteration only; from then on it is below `limit`
            // at the head and grows by at least 1, so the back edge is taken at most
            // `limit` times. The sweep already counts one pass over the body.
            let body_len = (lp.back - lp.head + 1) as u64;
            extra_loop_cycles = extra_loop_cycles.saturating_add(body_len.saturating_mul(limit));
        }

        terminal_exit = false;
        regs[reg::ZERO as usize] = RegBounds::exact(0);

        match insn {
            // Forbidden privileged / CSR / debug traps in U-mode .pcbm payloads
            Instruction::Mret
            | Instruction::Wfi
            | Instruction::Ebreak
            | Instruction::Csrrw { .. }
            | Instruction::Csrrs { .. }
            | Instruction::Csrrc { .. }
            | Instruction::Csrrwi { .. } => {
                return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc, word });
            }

            Instruction::Lui { rd, imm } => {
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds::exact((imm as i64) as u64);
                }
            }
            Instruction::Auipc { rd, imm } => {
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds::exact(pc.wrapping_add((imm as i64) as u64));
                }
            }
            Instruction::Addi { rd, rs1, imm } => {
                // This increment lies on every path to the back edge unless an earlier
                // branch of the body jumps over it.
                if let Some(lp) = next_loop
                    && idx >= lp.head
                    && rd == lp.iv
                    && !join_pending_within(&pending_joins, pending_join_count, lp.back)
                {
                    iv_advanced = true;
                }
                if rd != reg::ZERO {
                    let b = regs[rs1 as usize];
                    if let Some(c) = b.is_exact() {
                        regs[rd as usize] = RegBounds::exact(c.wrapping_add((imm as i64) as u64));
                    } else if imm >= 0 && let Some(hi) = b.hi.checked_add(imm as u64) {
                        regs[rd as usize] = RegBounds { lo: b.lo + (imm as u64), hi };
                    } else {
                        regs[rd as usize] = RegBounds::top();
                    }
                }
            }
            Instruction::Andi { rd, rs1, imm } => {
                if rd != reg::ZERO {
                    let mask = (imm as i64) as u64;
                    let b = regs[rs1 as usize];
                    if let Some(c) = b.is_exact() {
                        regs[rd as usize] = RegBounds::exact(c & mask);
                    } else if imm >= 0 {
                        regs[rd as usize] = RegBounds { lo: 0, hi: mask.min(b.hi) };
                    } else {
                        regs[rd as usize] = RegBounds::top();
                    }
                }
            }
            Instruction::Slli { rd, rs1, shamt } => {
                if rd != reg::ZERO {
                    if let Some(c) = regs[rs1 as usize].is_exact() {
                        regs[rd as usize] = RegBounds::exact(c << (shamt & 63));
                    } else {
                        regs[rd as usize] = RegBounds::top();
                    }
                }
            }
            Instruction::Add { rd, rs1, rs2 } => {
                if rd != reg::ZERO {
                    let a = regs[rs1 as usize];
                    let b = regs[rs2 as usize];
                    if let (Some(lo), Some(hi)) = (a.lo.checked_add(b.lo), a.hi.checked_add(b.hi)) {
                        regs[rd as usize] = RegBounds { lo, hi };
                    } else {
                        regs[rd as usize] = RegBounds::top();
                    }
                }
            }

            // Memory Loads (PR-0b soundness fix: signed `Lb` sign-extends to 64 bits -> `top()`)
            Instruction::Lbu { rd, rs1, imm } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 1, false, header, code_base, code_end, monitor_base, mon_end)?;
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds { lo: 0, hi: 0xFF };
                }
            }
            Instruction::Lb { rd, rs1, imm } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 1, false, header, code_base, code_end, monitor_base, mon_end)?;
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds::top();
                }
            }
            Instruction::Lh { rd, rs1, imm } | Instruction::Lhu { rd, rs1, imm } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 2, false, header, code_base, code_end, monitor_base, mon_end)?;
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds::top();
                }
            }
            Instruction::Lw { rd, rs1, imm } | Instruction::Lwu { rd, rs1, imm } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 4, false, header, code_base, code_end, monitor_base, mon_end)?;
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds::top();
                }
            }
            Instruction::Ld { rd, rs1, imm } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 8, false, header, code_base, code_end, monitor_base, mon_end)?;
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds::top();
                }
            }

            // Memory Stores
            Instruction::Sb { rs1, imm, .. } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 1, true, header, code_base, code_end, monitor_base, mon_end)?;
            }
            Instruction::Sh { rs1, imm, .. } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 2, true, header, code_base, code_end, monitor_base, mon_end)?;
            }
            Instruction::Sw { rs1, imm, .. } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 4, true, header, code_base, code_end, monitor_base, mon_end)?;
            }
            Instruction::Sd { rs1, imm, .. } => {
                check_mem_access(pc, regs[rs1 as usize], imm, 8, true, header, code_base, code_end, monitor_base, mon_end)?;
            }

            // Branches & CFI
            Instruction::Beq { imm, .. }
            | Instruction::Bne { imm, .. }
            | Instruction::Blt { imm, .. }
            | Instruction::Bge { imm, .. }
            | Instruction::Bltu { imm, .. }
            | Instruction::Bgeu { imm, .. } => {
                let target = (off as i128) + (imm as i128);
                if target < 0 || (target & 3) != 0 || (target as usize) >= text.len() {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                }
                let target_idx = (target as usize) / 4;
                if target_idx <= idx {
                    // Back edge. `next_counted_loop` has checked its shape and the head has
                    // opened it; what is left is that `iv` grows on every iteration.
                    if !iv_advanced || next_loop.is_none_or(|lp| lp.back != idx) {
                        return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                    }
                    next_loop = next_counted_loop(text, code_base, idx + 1)?;
                    iv_advanced = false;
                } else {
                    // Forward conditional branch: record un-narrowed state at `target_idx` first
                    // so every CFG merge joins both paths soundly!
                    record_forward_join(&mut pending_joins, &mut pending_join_count, target_idx, &regs, pc)?;
                    if let Instruction::Bgeu { rs1, rs2, .. } = insn
                        && let Some(bound) = regs[rs2 as usize].is_exact()
                        && bound > 0
                        && rs1 != reg::ZERO
                    {
                        let prev = regs[rs1 as usize];
                        regs[rs1 as usize] = RegBounds {
                            lo: prev.lo.min(bound - 1),
                            hi: prev.hi.min(bound - 1),
                        };
                    }
                }
            }

            Instruction::Jal { rd, imm } => {
                let target = (off as i128) + (imm as i128);
                if target < 0 || (target & 3) != 0 || (target as usize) >= text.len() || imm <= 0 {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                }
                let target_idx = (target as usize) / 4;
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds::exact(pc + 4);
                }
                record_forward_join(&mut pending_joins, &mut pending_join_count, target_idx, &regs, pc)?;
                fallthrough_live = false;
            }
            Instruction::Jalr { .. } => {
                return Err(Stage0VcgError::UnprovedIndirectJump { pc });
            }

            Instruction::Ecall => {
                if regs[reg::A7 as usize].is_exact() != Some(PCBM_ECALL_EXIT) {
                    return Err(Stage0VcgError::UnauthorizedEcall { pc });
                }
                terminal_exit = true;
                fallthrough_live = false;
            }

            // Other pure scalar ALU / FENCE operations clobber `rd` to `top()`
            Instruction::Fence | Instruction::FenceI => {}
            _ => {
                // Any non-memory, non-branch scalar ALU op: conservatively over-approximate `rd` as Top
                let rd = ((word >> 7) & 0x1F) as u8;
                if rd != reg::ZERO {
                    regs[rd as usize] = RegBounds::top();
                }
            }
        }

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
