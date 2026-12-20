#![forbid(unsafe_code)]

//! `#![no_std]` zero-allocation Stage-0 RV64IM Verification Condition Gate (`PR-0b`).
//!
//! Runs inside M-mode (`vm-stage0`) directly over a `.pcbm` v1 header and raw 32-bit
//! RV64IM `.text` words without heap allocation, decoding every machine word, checking
//! the 6 hardware capability & termination invariants with sound forward CFG joins,
//! conservative signed-byte (`Lb`) widening, and full-width monotonic backward `BLTU`
//! loop verification.
//!
//! **Epistemic Boundary (`CNL-20261220-BC75`):** This crate is an imperative `#![no_std]`
//! Rust abstract-interpretation gate inside `metal/tcb/` (not yet Lean-verified; Lean-proved
//! RV64IM VCG is P1). The emitted 19-byte packed CNF (`STAGE0_VCG_CANONICAL_PACKED_CNF`) is
//! a deterministic wire-protocol admission token bound by `stage0-lrat-check`, NOT a
//! bit-precise SMT reduction of machine semantics.

use vm_pcbm_format::{ISA_RV64GC, PcbmHeader};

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
        Instruction::Lui { rd, .. }
        | Instruction::Auipc { rd, .. }
        | Instruction::Addi { rd, .. }
        | Instruction::Andi { rd, .. }
        | Instruction::Slli { rd, .. }
        | Instruction::Add { rd, .. }
        | Instruction::Lb { rd, .. }
        | Instruction::Lbu { rd, .. }
        | Instruction::Lh { rd, .. }
        | Instruction::Lhu { rd, .. }
        | Instruction::Lw { rd, .. }
        | Instruction::Lwu { rd, .. }
        | Instruction::Ld { rd, .. }
        | Instruction::Jal { rd, .. }
        | Instruction::Jalr { rd, .. }
        | Instruction::Csrrw { rd, .. }
        | Instruction::Csrrs { rd, .. }
        | Instruction::Csrrc { rd, .. }
        | Instruction::Csrrwi { rd, .. } => rd,
        _ => ((word >> 7) & 0x1F) as u8,
    }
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
        let word = u32::from_le_bytes([text[off], text[off + 1], text[off + 2], text[off + 3]]);
        let Ok(insn) = decode(word) else {
            return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc, word });
        };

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
                if imm < 0 {
                    // Backward loop branch: require counted `BLTU iv, bound` with exact positive bound,
                    // invariant `bound`, strict monotonic `addi iv, iv, +k` progress, and full-width
                    // memory re-verification across all loop-body instructions (`PR-0b`).
                    if let Instruction::Bltu { rs1, rs2, .. } = insn
                        && rs1 != reg::ZERO
                        && rs2 != reg::ZERO
                        && rs1 != rs2
                        && let Some(limit) = regs[rs2 as usize].is_exact()
                        && limit > 0
                        && limit <= (header.wcet_cycles as u64)
                    {
                        let body_len = (idx - target_idx + 1) as u64;
                        extra_loop_cycles = extra_loop_cycles.saturating_add(body_len.saturating_mul(limit));

                        // Pass 1: prove bound invariance, strict monotonic positive `iv` increment,
                        // reject nested backward branches, and collect all loop-written registers.
                        let mut iv_monotonic_steps = 0u32;
                        let mut written_mask = 0u32;
                        let mut s_idx = target_idx;
                        while s_idx < idx {
                            let soff = s_idx * 4;
                            let spc = code_base + (soff as u64);
                            let sw = u32::from_le_bytes([text[soff], text[soff + 1], text[soff + 2], text[soff + 3]]);
                            let Ok(sinsn) = decode(sw) else {
                                return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc: spc, word: sw });
                            };
                            match sinsn {
                                Instruction::Beq { imm: bimm, .. }
                                | Instruction::Bne { imm: bimm, .. }
                                | Instruction::Blt { imm: bimm, .. }
                                | Instruction::Bge { imm: bimm, .. }
                                | Instruction::Bltu { imm: bimm, .. }
                                | Instruction::Bgeu { imm: bimm, .. }
                                    if bimm < 0 =>
                                {
                                    return Err(Stage0VcgError::UnboundedBackwardBranch { pc: spc });
                                }
                                Instruction::Addi { rd, rs1: src, imm: step } if rd == rs1 => {
                                    if src != rs1 || step <= 0 {
                                        return Err(Stage0VcgError::UnboundedBackwardBranch { pc: spc });
                                    }
                                    iv_monotonic_steps += 1;
                                }
                                _ => {
                                    let rd = insn_dest_reg(sinsn, sw);
                                    if rd == rs1 || rd == rs2 {
                                        return Err(Stage0VcgError::UnboundedBackwardBranch { pc: spc });
                                    }
                                    if rd != reg::ZERO {
                                        written_mask |= 1u32 << (rd as u32);
                                    }
                                }
                            }
                            s_idx += 1;
                        }
                        if iv_monotonic_steps == 0 {
                            return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                        }

                        // Pass 2: widen `iv` to `[0, limit - 1]` and widen all other loop-written
                        // registers conservatively to `top()` at loop header before re-verifying
                        // ALL load/store widths (`Lb`/`Lbu`/`Lh`/`Lhu`/`Lw`/`Lwu`/`Ld`/`Sb`/`Sh`/`Sw`/`Sd`)
                        // and abstract transfers across the loop body!
                        let mut loop_regs = regs;
                        loop_regs[rs1 as usize] = RegBounds { lo: 0, hi: limit - 1 };
                        let mut r = 1usize;
                        while r < 32 {
                            if (written_mask & (1u32 << (r as u32))) != 0 {
                                loop_regs[r] = RegBounds::top();
                            }
                            r += 1;
                        }
                        let mut b_idx = target_idx;
                        while b_idx < idx {
                            let boff = b_idx * 4;
                            let bpc = code_base + (boff as u64);
                            let bw = u32::from_le_bytes([text[boff], text[boff + 1], text[boff + 2], text[boff + 3]]);
                            let Ok(binsn) = decode(bw) else {
                                return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc: bpc, word: bw });
                            };
                            loop_regs[reg::ZERO as usize] = RegBounds::exact(0);
                            match binsn {
                                Instruction::Lui { rd, imm: limm } if rd != reg::ZERO => {
                                    loop_regs[rd as usize] = RegBounds::exact((limm as i64) as u64);
                                }
                                Instruction::Auipc { rd, imm: limm } if rd != reg::ZERO => {
                                    loop_regs[rd as usize] = RegBounds::exact(bpc.wrapping_add((limm as i64) as u64));
                                }
                                Instruction::Addi { rd, rs1: a1, imm: limm } if rd != reg::ZERO => {
                                    if rd == rs1 {
                                        loop_regs[rs1 as usize] = RegBounds { lo: 0, hi: limit };
                                    } else {
                                        let b = loop_regs[a1 as usize];
                                        if let Some(c) = b.is_exact() {
                                            loop_regs[rd as usize] = RegBounds::exact(c.wrapping_add((limm as i64) as u64));
                                        } else if limm >= 0 && let Some(hi) = b.hi.checked_add(limm as u64) {
                                            loop_regs[rd as usize] = RegBounds { lo: b.lo + (limm as u64), hi };
                                        } else {
                                            loop_regs[rd as usize] = RegBounds::top();
                                        }
                                    }
                                }
                                Instruction::Andi { rd, rs1: a1, imm: limm } if rd != reg::ZERO => {
                                    let mask = (limm as i64) as u64;
                                    let b = loop_regs[a1 as usize];
                                    if let Some(c) = b.is_exact() {
                                        loop_regs[rd as usize] = RegBounds::exact(c & mask);
                                    } else if limm >= 0 {
                                        loop_regs[rd as usize] = RegBounds { lo: 0, hi: mask.min(b.hi) };
                                    } else {
                                        loop_regs[rd as usize] = RegBounds::top();
                                    }
                                }
                                Instruction::Slli { rd, rs1: a1, shamt } if rd != reg::ZERO => {
                                    if let Some(c) = loop_regs[a1 as usize].is_exact() {
                                        loop_regs[rd as usize] = RegBounds::exact(c << (shamt & 63));
                                    } else {
                                        loop_regs[rd as usize] = RegBounds::top();
                                    }
                                }
                                Instruction::Add { rd, rs1: a1, rs2: a2 } if rd != reg::ZERO => {
                                    let ra = loop_regs[a1 as usize];
                                    let rb = loop_regs[a2 as usize];
                                    if let (Some(lo), Some(hi)) = (ra.lo.checked_add(rb.lo), ra.hi.checked_add(rb.hi)) {
                                        loop_regs[rd as usize] = RegBounds { lo, hi };
                                    } else {
                                        loop_regs[rd as usize] = RegBounds::top();
                                    }
                                }
                                Instruction::Lbu { rd, rs1: mrs, imm: mimm } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 1, false, header, code_base, code_end, monitor_base, mon_end)?;
                                    if rd != reg::ZERO {
                                        loop_regs[rd as usize] = RegBounds { lo: 0, hi: 0xFF };
                                    }
                                }
                                Instruction::Lb { rd, rs1: mrs, imm: mimm } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 1, false, header, code_base, code_end, monitor_base, mon_end)?;
                                    if rd != reg::ZERO {
                                        loop_regs[rd as usize] = RegBounds::top();
                                    }
                                }
                                Instruction::Lh { rd, rs1: mrs, imm: mimm } | Instruction::Lhu { rd, rs1: mrs, imm: mimm } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 2, false, header, code_base, code_end, monitor_base, mon_end)?;
                                    if rd != reg::ZERO {
                                        loop_regs[rd as usize] = RegBounds::top();
                                    }
                                }
                                Instruction::Lw { rd, rs1: mrs, imm: mimm } | Instruction::Lwu { rd, rs1: mrs, imm: mimm } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 4, false, header, code_base, code_end, monitor_base, mon_end)?;
                                    if rd != reg::ZERO {
                                        loop_regs[rd as usize] = RegBounds::top();
                                    }
                                }
                                Instruction::Ld { rd, rs1: mrs, imm: mimm } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 8, false, header, code_base, code_end, monitor_base, mon_end)?;
                                    if rd != reg::ZERO {
                                        loop_regs[rd as usize] = RegBounds::top();
                                    }
                                }
                                Instruction::Sb { rs1: mrs, imm: mimm, .. } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 1, true, header, code_base, code_end, monitor_base, mon_end)?;
                                }
                                Instruction::Sh { rs1: mrs, imm: mimm, .. } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 2, true, header, code_base, code_end, monitor_base, mon_end)?;
                                }
                                Instruction::Sw { rs1: mrs, imm: mimm, .. } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 4, true, header, code_base, code_end, monitor_base, mon_end)?;
                                }
                                Instruction::Sd { rs1: mrs, imm: mimm, .. } => {
                                    check_mem_access(bpc, loop_regs[mrs as usize], mimm, 8, true, header, code_base, code_end, monitor_base, mon_end)?;
                                }
                                Instruction::Ecall => {
                                    if loop_regs[reg::A7 as usize].is_exact() != Some(PCBM_ECALL_EXIT) {
                                        return Err(Stage0VcgError::UnauthorizedEcall { pc: bpc });
                                    }
                                }
                                Instruction::Fence | Instruction::FenceI => {}
                                _ => {
                                    let rd = insn_dest_reg(binsn, bw);
                                    if rd != reg::ZERO {
                                        loop_regs[rd as usize] = RegBounds::top();
                                    }
                                }
                            }
                            b_idx += 1;
                        }
                        regs = loop_regs;
                    } else {
                        return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                    }
                } else {
                    // Forward conditional branch: record un-narrowed state at `target_idx` first
                    // so every CFG merge joins both paths soundly!
                    if target_idx > idx {
                        record_forward_join(&mut pending_joins, &mut pending_join_count, target_idx, &regs, pc)?;
                    }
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
