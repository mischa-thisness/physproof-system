#![forbid(unsafe_code)]

//! `#![no_std]` zero-allocation x86-64 `VMX` Stage-0 Verification Condition Generator (`VCG -> CNF`).
//!
//! Runs inside Stage-0 VMX Root (`Ring-0`) directly over a `.pcbm` v1 header and raw x86-64
//! `.text` bytes without heap allocation, decoding every variable-length instruction, verifying:
//! 1. CFI instruction-boundary alignment, zero privileged/timing ops (`RDTSC`/`CR*`/`WRMSR`),
//!    and zero secret-dependent conditional branches (requiring `CMOVcc` for secret data).
//! 2. 4KB `EPT` W^X Arena bounds + mandatory `LFENCE` speculation barrier after untrusted loads
//!    and bounds-check branches (`arXiv:2611.28436`).
//! 3. Authorized MMIO & `VT-d` DMA aperture containment + mandatory `MFENCE` before DMA doorbells.
//! 4. Strict disjointness of all memory & DMA addresses from Stage-0 VMX-Root Monitor RAM.
//! 5. Counted/acyclic loops & proved total WCET `<= header.wcet_cycles`.
//! 6. Authorized guest termination (`VMCALL` / `HLT` with `RAX == 93`).
//!
//! One sweep in address order starts at `header.entry_offset`. Control flow it accepts:
//! - Forward branches and jumps. Their state is joined in at the target. Code that no path
//!   reaches is decoded but never runs, so it does not touch the state.
//! - Loops `head..=back` closed by `CMP iv, bound; JB head`, neither nested nor overlapping,
//!   and entered only at `head`. `bound` is a known constant that the body never writes. The
//!   body writes `iv` only by adding positive immediates, at least one of them on every path
//!   from `head` to `back`. At `head` everything else the body can change becomes unknown and
//!   secret, so one pass over the body covers all iterations and all ways out of it.
//!
//! A load from memory where a secret may have been stored is secret. Memory at entry is public.
//!
//! Emits the exact 19-byte canonical packed refutation CNF (`num_vars = 6`, `num_orig_clauses = 7`)
//! bound to `stage0_lrat_check::vmp::verify_vmp_container_against_vcg_cnf` — deterministically
//! closing the `VMP1` dummy-CNF substitution vector (`arXiv:2611.28704`) on x86-64.

use vm_pcbm_format::{ISA_X86_64, PcbmHeader};

use crate::decode::{Cond, Instruction, decode, reg};
use crate::kernel::{DMA_DOORBELL_OFFSET, PCBM_VMCALL_EXIT_SYSCALL, VTD_DMA_BASE, VTD_DMA_SIZE};

/// Canonical variable count emitted by the Stage-0 x86-64 VMX VCG refutation CNF.
pub const STAGE0_VCG_NUM_VARS: u32 = 6;
/// Canonical clause count (`6` discharged safety unit clauses + `1` negated target clause).
pub const STAGE0_VCG_NUM_CLAUSES: u32 = 7;
/// Exact byte length of the canonical packed `VMP1` VCG CNF (`6 * 2 + 7 = 19` bytes).
pub const STAGE0_VCG_PACKED_CNF_LEN: usize = 19;

/// Maximum decoded instruction count supported in the zero-heap `#![no_std]` Stage-0 VCG.
pub const STAGE0_MAX_INSNS: usize = 512;

/// Canonical 19-byte packed LEB128 wire representation of:
/// `[+1], [+2], [+3], [+4], [+5], [+6], [-1, -2, -3, -4, -5, -6]`.
pub const STAGE0_VCG_CANONICAL_PACKED_CNF: [u8; STAGE0_VCG_PACKED_CNF_LEN] = [
    2, 0, // Clause 1: [+1] CFI, zero privileged/RDTSC, zero secret-dependent Jcc (CMOVcc only)
    4, 0, // Clause 2: [+2] EPT W^X Arena bounds + mandatory LFENCE speculation barriers
    6, 0, // Clause 3: [+3] Authorized MMIO & VT-d DMA aperture bounds + MFENCE before doorbell
    8, 0, // Clause 4: [+4] All effective & DMA addresses disjoint from Stage-0 VMX Monitor RAM
    10, 0, // Clause 5: [+5] Counted/acyclic loops & proved WCET <= header.wcet_cycles
    12, 0, // Clause 6: [+6] Authorized VMX exit (VMCALL/HLT with RAX == 93)
    3, 5, 7, 9, 11, 13, 0, // Clause 7: [-1, -2, -3, -4, -5, -6] (negated safety conjunction)
];

/// Canonical 11-byte binary `LRAT` UNSAT proof deriving empty clause `□` (ID 8)
/// from `[1, 2, 3, 4, 5, 6, 7]` in `O(|P|)` linear time.
pub const STAGE0_VCG_CANONICAL_LRAT: [u8; 11] = [b'a', 8, 0, 1, 2, 3, 4, 5, 6, 7, 0];

/// Explicit fail-closed x86-64 Stage-0 VCG rejection reasons.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage0VcgError {
    WrongIsa(u32),
    UnalignedTextSize(usize),
    TooManyInstructions(usize),
    CodeMonitorOverlap,
    IllegalOrPrivilegedInsn { pc: u64 },
    InvalidControlFlowTarget { pc: u64, target: i128 },
    UnprovedIndirectJump { pc: u64 },
    SecretDependentBranch { pc: u64, cond: Cond },
    SecretDependentMemoryAccess { pc: u64 },
    MissingSpeculationBarrier { pc: u64 },
    MissingDmaFence { pc: u64 },
    VtdDmaOutOfBounds { pc: u64, dma_gpa: u64, dma_len: u64 },
    FallthroughPastEnd,
    UnboundedBackwardBranch { pc: u64 },
    CfgJoinTableOverflow { pc: u64 },
    WcetBudgetExceeded { proved: u64, budget: u64 },
    MonitorVaultOverlap { pc: u64, lo: u64, hi: u64 },
    UnauthorizedMemoryWindow { pc: u64, lo: u64, hi: u64 },
    UnauthorizedExit { pc: u64 },
    OutputBufferTooSmall,
}

#[derive(Clone, Copy)]
struct RegState {
    lo: u64,
    hi: u64,
    secret: bool,
}

impl RegState {
    const fn top(secret: bool) -> Self {
        Self {
            lo: 0,
            hi: u64::MAX,
            secret,
        }
    }

    const fn exact(v: u64, secret: bool) -> Self {
        Self {
            lo: v,
            hi: v,
            secret,
        }
    }

    const fn is_exact(self) -> Option<u64> {
        if self.lo == self.hi { Some(self.lo) } else { None }
    }

    const fn join(self, other: Self) -> Self {
        Self {
            lo: if self.lo < other.lo { self.lo } else { other.lo },
            hi: if self.hi > other.hi { self.hi } else { other.hi },
            secret: self.secret || other.secret,
        }
    }
}

/// Operands of the `CMP` that set the current flags, while neither register has changed since.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LastCmp {
    None,
    RegImm { lhs: u8, rhs_val: u64 },
    RegReg { lhs: u8, rhs: u8 },
}

/// Everything the sweep knows before one instruction.
#[derive(Clone, Copy)]
struct GuestState {
    regs: [RegState; 16],
    last_cmp: LastCmp,
    flags_secret: bool,
    spec_fence_required: bool,
    mfence_armed: bool,
    staged_dma_gpa: Option<RegState>,
    staged_dma_len: Option<RegState>,
    /// Smallest range `[lo, hi)` around every address where a secret may have been stored.
    secret_mem: Option<(u64, u64)>,
}

impl GuestState {
    /// `RDI` enters as secret input; every other register enters as untrusted public input.
    const fn entry() -> Self {
        let mut regs = [RegState::top(false); 16];
        regs[reg::RDI as usize] = RegState::top(true);
        Self {
            regs,
            last_cmp: LastCmp::None,
            flags_secret: false,
            spec_fence_required: false,
            mfence_armed: false,
            staged_dma_gpa: None,
            staged_dma_len: None,
            secret_mem: None,
        }
    }

    fn set_reg(&mut self, r: u8, val: RegState) {
        self.regs[r as usize] = val;
        let stale = match self.last_cmp {
            LastCmp::None => false,
            LastCmp::RegImm { lhs, .. } => lhs == r,
            LastCmp::RegReg { lhs, rhs } => lhs == r || rhs == r,
        };
        if stale {
            self.last_cmp = LastCmp::None;
        }
    }

    /// Result of an ALU instruction that also sets the flags from that result.
    fn set_alu(&mut self, r: u8, val: RegState) {
        self.set_reg(r, val);
        self.last_cmp = LastCmp::None;
        self.flags_secret = val.secret;
    }

    fn join(&mut self, other: &Self) {
        for (a, b) in self.regs.iter_mut().zip(&other.regs) {
            *a = a.join(*b);
        }
        if self.last_cmp != other.last_cmp {
            self.last_cmp = LastCmp::None;
        }
        self.flags_secret |= other.flags_secret;
        self.spec_fence_required |= other.spec_fence_required;
        self.mfence_armed &= other.mfence_armed;
        self.staged_dma_gpa = join_staged(self.staged_dma_gpa, other.staged_dma_gpa);
        self.staged_dma_len = join_staged(self.staged_dma_len, other.staged_dma_len);
        if let Some((lo, hi)) = other.secret_mem {
            self.taint_mem(lo, hi);
        }
    }

    fn taint_mem(&mut self, lo: u64, hi: u64) {
        self.secret_mem = Some(match self.secret_mem {
            Some((a, b)) => (a.min(lo), b.max(hi)),
            None => (lo, hi),
        });
    }
}

fn join_staged(a: Option<RegState>, b: Option<RegState>) -> Option<RegState> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.join(b)),
        _ => None,
    }
}

/// Fixed capacity for states that wait at the target of a forward branch.
const MAX_PENDING_JOINS: usize = 12;

/// States that wait at the target of a forward branch.
struct PendingJoins {
    slots: [(usize, GuestState); MAX_PENDING_JOINS],
    count: usize,
}

impl PendingJoins {
    fn record(&mut self, target_idx: usize, st: &GuestState, pc: u64) -> Result<(), Stage0VcgError> {
        for slot in &mut self.slots[..self.count] {
            if slot.0 == target_idx {
                slot.1.join(st);
                return Ok(());
            }
        }
        if self.count >= MAX_PENDING_JOINS {
            return Err(Stage0VcgError::CfgJoinTableOverflow { pc });
        }
        self.slots[self.count] = (target_idx, *st);
        self.count += 1;
        Ok(())
    }

    fn take(&mut self, idx: usize) -> Option<GuestState> {
        let i = self.slots[..self.count].iter().position(|s| s.0 == idx)?;
        let st = self.slots[i].1;
        self.count -= 1;
        self.slots[i] = self.slots[self.count];
        Some(st)
    }

    fn any_up_to(&self, last: usize) -> bool {
        self.slots[..self.count].iter().any(|s| s.0 <= last)
    }
}

/// Destination register of an instruction, if it writes one.
const fn insn_dest_reg(insn: Instruction) -> Option<u8> {
    match insn {
        Instruction::MovReg { dst, .. }
        | Instruction::MovImm64 { dst, .. }
        | Instruction::MovImm32 { dst, .. }
        | Instruction::Cmov { dst, .. }
        | Instruction::AddReg { dst, .. }
        | Instruction::AddImm { dst, .. }
        | Instruction::SubReg { dst, .. }
        | Instruction::SubImm { dst, .. }
        | Instruction::XorReg { dst, .. }
        | Instruction::XorImm { dst, .. }
        | Instruction::AndReg { dst, .. }
        | Instruction::AndImm { dst, .. }
        | Instruction::OrReg { dst, .. }
        | Instruction::ShlImm { dst, .. }
        | Instruction::ShrImm { dst, .. }
        | Instruction::Load8 { dst, .. }
        | Instruction::Load32 { dst, .. }
        | Instruction::Load64 { dst, .. } => Some(dst),
        _ => None,
    }
}

/// Loop `head..=back` whose `CMP` compares `iv`. `written` has a bit for every register
/// written in the body.
#[derive(Clone, Copy)]
struct CountedLoop {
    head: usize,
    back: usize,
    iv: u8,
    cmp: LastCmp,
    written: u16,
    stores: bool,
}

/// Find the first backward `Jcc` at or after `from` and check the part of the loop rule that
/// needs no register state.
fn next_counted_loop(
    insns: &[Instruction],
    offsets: &[u32; STAGE0_MAX_INSNS],
    lengths: &[u8; STAGE0_MAX_INSNS],
    code_base: u64,
    from: usize,
) -> Result<Option<CountedLoop>, Stage0VcgError> {
    for back in from..insns.len() {
        let Instruction::JccRel32 { cond, rel } = insns[back] else {
            continue;
        };
        if rel >= 0 {
            continue;
        }
        let pc = code_base + (offsets[back] as u64);
        let target = (offsets[back] as i128) + (lengths[back] as i128) + (rel as i128);
        let head = if target < 0 {
            None
        } else {
            find_insn_by_off(offsets, insns.len(), target as u32)
        };
        let Some(head) = head else {
            return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
        };
        if cond != Cond::B || head < from {
            return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
        }
        let mut found = None;
        let mut written = 0u16;
        let mut stores = false;
        for &insn in &insns[head..back] {
            match insn {
                Instruction::CmpReg { lhs, rhs } => found = Some((lhs, LastCmp::RegReg { lhs, rhs })),
                Instruction::CmpImm { lhs, imm } => {
                    found = Some((lhs, LastCmp::RegImm { lhs, rhs_val: (imm as i64) as u64 }));
                }
                Instruction::Store8 { .. } | Instruction::Store32 { .. } | Instruction::Store64 { .. } => {
                    stores = true;
                }
                _ => {}
            }
            if let Some(r) = insn_dest_reg(insn) {
                written |= 1 << r;
            }
        }
        let Some((iv, cmp)) = found else {
            return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
        };
        let only_counts_up = insns[head..back].iter().all(|&insn| {
            insn_dest_reg(insn) != Some(iv) || matches!(insn, Instruction::AddImm { imm, .. } if imm > 0)
        });
        let bound_written = matches!(cmp, LastCmp::RegReg { rhs, .. } if (written >> rhs) & 1 != 0);
        if !only_counts_up || bound_written {
            return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
        }
        return Ok(Some(CountedLoop { head, back, iv, cmp, written, stores }));
    }
    Ok(None)
}

#[inline]
const fn ranges_overlap(a_base: u64, a_end: u64, b_base: u64, b_end: u64) -> bool {
    a_base < b_end && b_base < a_end
}

#[inline]
fn find_insn_by_off(offsets: &[u32; STAGE0_MAX_INSNS], count: usize, target_off: u32) -> Option<usize> {
    let mut i = 0;
    while i < count {
        if offsets[i] == target_off {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn check_mem_access(
    pc: u64,
    base: RegState,
    disp: i32,
    width: u64,
    is_store: bool,
    header: &PcbmHeader,
    code_base: u64,
    code_end: u64,
    mon_base: u64,
    mon_end: u64,
) -> Result<(bool, bool, u64, u64), Stage0VcgError> {
    if base.secret {
        return Err(Stage0VcgError::SecretDependentMemoryAccess { pc });
    }
    let (lo, hi_base) = if disp >= 0 {
        let d = disp as u64;
        let lo = base
            .lo
            .checked_add(d)
            .ok_or(Stage0VcgError::UnauthorizedMemoryWindow {
                pc,
                lo: base.lo,
                hi: base.hi,
            })?;
        let hi_b = base
            .hi
            .checked_add(d)
            .ok_or(Stage0VcgError::UnauthorizedMemoryWindow {
                pc,
                lo: base.lo,
                hi: base.hi,
            })?;
        (lo, hi_b)
    } else {
        let d = disp.unsigned_abs() as u64;
        let lo = base
            .lo
            .checked_sub(d)
            .ok_or(Stage0VcgError::UnauthorizedMemoryWindow {
                pc,
                lo: base.lo,
                hi: base.hi,
            })?;
        let hi_b = base
            .hi
            .checked_sub(d)
            .ok_or(Stage0VcgError::UnauthorizedMemoryWindow {
                pc,
                lo: base.lo,
                hi: base.hi,
            })?;
        (lo, hi_b)
    };
    let hi_end = hi_base
        .checked_add(width)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow {
            pc,
            lo,
            hi: hi_base,
        })?;

    if ranges_overlap(lo, hi_end, mon_base, mon_end) {
        return Err(Stage0VcgError::MonitorVaultOverlap { pc, lo, hi: hi_end });
    }

    let arena_end = header
        .arena_base
        .checked_add(header.arena_size)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_end })?;
    if lo >= header.arena_base && hi_end <= arena_end {
        return Ok((true, false, lo, hi_end));
    }

    let mmio_end = header
        .mmio_base
        .checked_add(header.mmio_size)
        .ok_or(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_end })?;
    if header.mmio_size > 0 && lo >= header.mmio_base && hi_end <= mmio_end {
        return Ok((false, true, lo, hi_end));
    }

    if !is_store && lo >= code_base && hi_end <= code_end {
        return Ok((false, false, lo, hi_end));
    }

    Err(Stage0VcgError::UnauthorizedMemoryWindow { pc, lo, hi: hi_end })
}

/// Deterministically verifies all 6 Stage-0 x86-64 VMX safety, constant-time, `LFENCE`,
/// `EPT` W^X, `VT-d` DMA, and WCET obligations over `text` using strictly bounded stack state
/// (`0` heap) and writes the canonical packed `VMP1` refutation CNF into `out_cnf`,
/// returning `(num_vars, num_orig_clauses, bytes_written)`.
pub fn emit_x86_64_stage0_vcg_packed_cnf(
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
    if header.isa_id != ISA_X86_64 {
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

    let check_mem = |pc: u64, base: RegState, disp: i32, width: u64, is_store: bool| {
        check_mem_access(
            pc, base, disp, width, is_store, header, code_base, code_end, monitor_base, mon_end,
        )
    };

    let vtd_end = VTD_DMA_BASE + VTD_DMA_SIZE;
    let check_doorbell = |pc: u64, st: &GuestState| {
        if !st.mfence_armed {
            return Err(Stage0VcgError::MissingDmaFence { pc });
        }
        let (Some(gpa), Some(dlen)) = (st.staged_dma_gpa, st.staged_dma_len) else {
            return Err(Stage0VcgError::VtdDmaOutOfBounds {
                pc,
                dma_gpa: 0,
                dma_len: 0,
            });
        };
        if gpa.secret || dlen.secret || dlen.lo == 0 {
            return Err(Stage0VcgError::VtdDmaOutOfBounds {
                pc,
                dma_gpa: gpa.lo,
                dma_len: dlen.hi,
            });
        }
        let Some(dma_end) = gpa.hi.checked_add(dlen.hi) else {
            return Err(Stage0VcgError::VtdDmaOutOfBounds {
                pc,
                dma_gpa: gpa.hi,
                dma_len: dlen.hi,
            });
        };
        if ranges_overlap(gpa.lo, dma_end, monitor_base, mon_end)
            || gpa.lo < VTD_DMA_BASE
            || dma_end > vtd_end
        {
            return Err(Stage0VcgError::VtdDmaOutOfBounds {
                pc,
                dma_gpa: gpa.lo,
                dma_len: dlen.hi,
            });
        }
        Ok(())
    };

    let check_load = |pc: u64, st: &mut GuestState, dst: u8, base: u8, disp: i32, width: u64| {
        if st.spec_fence_required {
            return Err(Stage0VcgError::MissingSpeculationBarrier { pc });
        }
        let (_, _, lo, hi_end) = check_mem(pc, st.regs[base as usize], disp, width, false)?;
        let hi = if width < 8 { (1u64 << (width * 8)) - 1 } else { u64::MAX };
        let secret = st.secret_mem.is_some_and(|(a, b)| ranges_overlap(lo, hi_end, a, b));
        st.set_reg(dst, RegState { lo: 0, hi, secret });
        st.spec_fence_required = true;
        Ok(())
    };

    let check_store = |pc: u64, st: &mut GuestState, base: u8, disp: i32, src: u8, width: u64| {
        if st.spec_fence_required {
            return Err(Stage0VcgError::MissingSpeculationBarrier { pc });
        }
        let (_, is_mmio, lo, hi_end) = check_mem(pc, st.regs[base as usize], disp, width, true)?;
        let val = st.regs[src as usize];
        if is_mmio {
            let doorbell = header.mmio_base.saturating_add(DMA_DOORBELL_OFFSET);
            // Any width rings the doorbell, so every store that may touch it is checked.
            if ranges_overlap(lo, hi_end, doorbell, doorbell.saturating_add(4)) {
                check_doorbell(pc, st)?;
            }
        }
        for (field, staged) in [
            (VTD_DMA_BASE + 0x10, &mut st.staged_dma_gpa),
            (VTD_DMA_BASE + 0x18, &mut st.staged_dma_len),
        ] {
            if lo == field && hi_end == field + 8 && width == 8 {
                *staged = Some(val);
            } else if ranges_overlap(lo, hi_end, field, field + 8) {
                *staged = None;
            }
        }
        if val.secret {
            st.taint_mem(lo, hi_end);
        }
        st.mfence_armed = false;
        Ok(())
    };

    // Pass 1: Zero-heap decode of all x86-64 variable-length instructions and byte offsets
    let mut insns = [Instruction::Nop; STAGE0_MAX_INSNS];
    let mut offsets = [0u32; STAGE0_MAX_INSNS];
    let mut lengths = [0u8; STAGE0_MAX_INSNS];
    let mut n_insns = 0usize;
    let mut cursor = 0usize;

    while cursor < text.len() {
        if n_insns >= STAGE0_MAX_INSNS {
            return Err(Stage0VcgError::TooManyInstructions(n_insns + 1));
        }
        let pc = code_base + (cursor as u64);
        let Ok((inst, len)) = decode(&text[cursor..]) else {
            return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc });
        };
        if inst.is_privileged_or_timing() {
            return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc });
        }
        insns[n_insns] = inst;
        offsets[n_insns] = cursor as u32;
        lengths[n_insns] = len as u8;
        n_insns += 1;
        cursor += len;
    }

    let entry_off = header.entry_offset;
    let Some(entry_idx) = find_insn_by_off(&offsets, n_insns, entry_off) else {
        return Err(Stage0VcgError::InvalidControlFlowTarget {
            pc: code_base,
            target: entry_off as i128,
        });
    };

    // Pass 2: Abstract constant-time, LFENCE, EPT W^X, VT-d DMA, and WCET verification
    let mut st = GuestState::entry();
    let mut joins = PendingJoins {
        slots: [(usize::MAX, st); MAX_PENDING_JOINS],
        count: 0,
    };
    joins.record(entry_idx, &st, code_base)?;
    // Whether any path reaches the current instruction.
    let mut live = false;
    let mut extra_loop_cycles: u64 = 0;

    let insns = &insns[..n_insns];
    let mut next_loop = next_counted_loop(insns, &offsets, &lengths, code_base, 0)?;
    let mut loop_entered = false;
    let mut iv_advanced = false;

    for (idx, &insn) in insns.iter().enumerate() {
        if next_loop.is_some_and(|lp| lp.back < idx) {
            next_loop = next_counted_loop(insns, &offsets, &lengths, code_base, idx)?;
            loop_entered = false;
            iv_advanced = false;
        }
        if let Some(incoming) = joins.take(idx) {
            if live {
                st.join(&incoming);
            } else {
                st = incoming;
                live = true;
            }
        }
        if !live {
            continue;
        }

        let off = offsets[idx] as usize;
        let len = lengths[idx] as usize;
        let pc = code_base + (off as u64);

        if let Some(lp) = next_loop
            && idx == lp.head
        {
            let limit = match lp.cmp {
                LastCmp::RegReg { rhs, .. } => st.regs[rhs as usize].is_exact().unwrap_or(0),
                LastCmp::RegImm { rhs_val, .. } => rhs_val,
                LastCmp::None => 0,
            };
            if limit == 0 || limit > (header.wcet_cycles as u64) || joins.any_up_to(lp.back) {
                return Err(Stage0VcgError::UnboundedBackwardBranch {
                    pc: code_base + (offsets[lp.back] as u64),
                });
            }
            let iv = st.regs[lp.iv as usize];
            for r in 0..16 {
                if (lp.written >> r) & 1 != 0 {
                    st.regs[r] = RegState::top(true);
                }
            }
            st.regs[lp.iv as usize] = RegState {
                lo: 0,
                hi: iv.hi.max(limit - 1),
                secret: iv.secret,
            };
            // The back edge arrives with the flags of the loop's `CMP`, which must be public
            // there, and with an open speculation window.
            st.last_cmp = LastCmp::None;
            st.spec_fence_required = true;
            st.mfence_armed = false;
            if lp.stores {
                st.staged_dma_gpa = None;
                st.staged_dma_len = None;
                st.secret_mem = Some((0, u64::MAX));
            }
            loop_entered = true;
            iv_advanced = false;
            // `iv` may start above `limit` and wrap once, so up to `limit + 1` iterations.
            extra_loop_cycles = extra_loop_cycles
                .saturating_add(((lp.back - lp.head + 1) as u64).saturating_mul(limit));
        }
        if let Some(lp) = next_loop
            && loop_entered
            && insn_dest_reg(insn) == Some(lp.iv)
            && !joins.any_up_to(lp.back)
        {
            iv_advanced = true;
        }

        match insn {
            Instruction::MovReg { dst, src } => {
                st.set_reg(dst, st.regs[src as usize]);
            }
            Instruction::MovImm64 { dst, imm } => {
                st.set_reg(dst, RegState::exact(imm, false));
            }
            Instruction::MovImm32 { dst, imm } => {
                st.set_reg(dst, RegState::exact((imm as i64) as u64, false));
            }
            Instruction::Cmov { dst, src, .. } => {
                let mut merged = st.regs[dst as usize].join(st.regs[src as usize]);
                merged.secret = merged.secret || st.flags_secret;
                st.set_reg(dst, merged);
            }
            Instruction::AddReg { dst, src } => {
                let a = st.regs[dst as usize];
                let b = st.regs[src as usize];
                let secret = a.secret || b.secret;
                if let (Some(lo), Some(hi)) = (a.lo.checked_add(b.lo), a.hi.checked_add(b.hi)) {
                    st.set_alu(dst, RegState { lo, hi, secret });
                } else {
                    st.set_alu(dst, RegState::top(secret));
                }
            }
            Instruction::AddImm { dst, imm } => {
                let a = st.regs[dst as usize];
                let k = (imm as i64) as u64;
                if let Some(c) = a.is_exact() {
                    st.set_alu(dst, RegState::exact(c.wrapping_add(k), a.secret));
                } else if imm >= 0 {
                    if let Some(hi) = a.hi.checked_add(imm as u64) {
                        st.set_alu(dst, RegState {
                            lo: a.lo + (imm as u64),
                            hi,
                            secret: a.secret,
                        });
                    } else {
                        st.set_alu(dst, RegState::top(a.secret));
                    }
                } else {
                    st.set_alu(dst, RegState::top(a.secret));
                }
            }
            Instruction::SubReg { dst, src } => {
                let a = st.regs[dst as usize];
                let b = st.regs[src as usize];
                let secret = a.secret || b.secret;
                if let (Some(ca), Some(cb)) = (a.is_exact(), b.is_exact()) {
                    st.set_alu(dst, RegState::exact(ca.wrapping_sub(cb), secret));
                } else if a.lo >= b.hi {
                    st.set_alu(dst, RegState {
                        lo: a.lo - b.hi,
                        hi: a.hi - b.lo,
                        secret,
                    });
                } else {
                    st.set_alu(dst, RegState::top(secret));
                }
            }
            Instruction::SubImm { dst, imm } => {
                let a = st.regs[dst as usize];
                let k = (imm as i64) as u64;
                if let Some(c) = a.is_exact() {
                    st.set_alu(dst, RegState::exact(c.wrapping_sub(k), a.secret));
                } else if imm >= 0 && a.lo >= (imm as u64) {
                    let d = imm as u64;
                    st.set_alu(dst, RegState {
                        lo: a.lo - d,
                        hi: a.hi - d,
                        secret: a.secret,
                    });
                } else {
                    st.set_alu(dst, RegState::top(a.secret));
                }
            }
            Instruction::XorReg { dst, src } => {
                if dst == src {
                    // `XOR r, r` deterministically zeroes & declassifies register r!
                    st.set_alu(dst, RegState::exact(0, false));
                } else {
                    let a = st.regs[dst as usize];
                    let b = st.regs[src as usize];
                    let secret = a.secret || b.secret;
                    if let (Some(ca), Some(cb)) = (a.is_exact(), b.is_exact()) {
                        st.set_alu(dst, RegState::exact(ca ^ cb, secret));
                    } else {
                        st.set_alu(dst, RegState::top(secret));
                    }
                }
            }
            Instruction::XorImm { dst, imm } => {
                let a = st.regs[dst as usize];
                if let Some(ca) = a.is_exact() {
                    st.set_alu(dst, RegState::exact(ca ^ ((imm as i64) as u64), a.secret));
                } else {
                    st.set_alu(dst, RegState::top(a.secret));
                }
            }
            Instruction::AndReg { dst, src } => {
                let a = st.regs[dst as usize];
                let b = st.regs[src as usize];
                let secret = a.secret || b.secret;
                if let (Some(ca), Some(cb)) = (a.is_exact(), b.is_exact()) {
                    st.set_alu(dst, RegState::exact(ca & cb, secret));
                } else {
                    st.set_alu(dst, RegState {
                        lo: 0,
                        hi: a.hi.min(b.hi),
                        secret,
                    });
                }
            }
            Instruction::AndImm { dst, imm } => {
                let a = st.regs[dst as usize];
                let mask = (imm as i64) as u64;
                if let Some(ca) = a.is_exact() {
                    st.set_alu(dst, RegState::exact(ca & mask, a.secret));
                } else {
                    st.set_alu(dst, RegState {
                        lo: 0,
                        hi: a.hi.min(mask),
                        secret: a.secret,
                    });
                }
            }
            Instruction::OrReg { dst, src } => {
                let a = st.regs[dst as usize];
                let b = st.regs[src as usize];
                let secret = a.secret || b.secret;
                if let (Some(ca), Some(cb)) = (a.is_exact(), b.is_exact()) {
                    st.set_alu(dst, RegState::exact(ca | cb, secret));
                } else {
                    st.set_alu(dst, RegState::top(secret));
                }
            }
            Instruction::ShlImm { dst, shift } => {
                let a = st.regs[dst as usize];
                let s = shift & 63;
                // A shift by 0 leaves the flags as they were.
                let kept_secret = s == 0 && st.flags_secret;
                if let Some(ca) = a.is_exact() {
                    st.set_alu(dst, RegState::exact(ca << s, a.secret));
                } else if a.hi <= (u64::MAX >> s) {
                    st.set_alu(dst, RegState {
                        lo: a.lo << s,
                        hi: a.hi << s,
                        secret: a.secret,
                    });
                } else {
                    st.set_alu(dst, RegState::top(a.secret));
                }
                st.flags_secret |= kept_secret;
            }
            Instruction::ShrImm { dst, shift } => {
                let a = st.regs[dst as usize];
                let s = shift & 63;
                // A shift by 0 leaves the flags as they were.
                let kept_secret = s == 0 && st.flags_secret;
                st.set_alu(dst, RegState {
                    lo: a.lo >> s,
                    hi: a.hi >> s,
                    secret: a.secret,
                });
                st.flags_secret |= kept_secret;
            }
            Instruction::CmpReg { lhs, rhs } => {
                st.flags_secret = st.regs[lhs as usize].secret || st.regs[rhs as usize].secret;
                st.last_cmp = LastCmp::RegReg { lhs, rhs };
            }
            Instruction::CmpImm { lhs, imm } => {
                st.flags_secret = st.regs[lhs as usize].secret;
                st.last_cmp = LastCmp::RegImm {
                    lhs,
                    rhs_val: (imm as i64) as u64,
                };
            }

            // Loads: require prior LFENCE if speculation window open, then open post-load window!
            Instruction::Load8 { dst, base, disp } => {
                check_load(pc, &mut st, dst, base, disp, 1)?;
            }
            Instruction::Load32 { dst, base, disp } => {
                check_load(pc, &mut st, dst, base, disp, 4)?;
            }
            Instruction::Load64 { dst, base, disp } => {
                check_load(pc, &mut st, dst, base, disp, 8)?;
            }

            // Stores: enforce LFENCE, EPT W^X bounds, VT-d descriptor tracking, and MFENCE before doorbell!
            Instruction::Store8 { base, disp, src } => {
                check_store(pc, &mut st, base, disp, src, 1)?;
            }
            Instruction::Store32 { base, disp, src } => {
                check_store(pc, &mut st, base, disp, src, 4)?;
            }
            Instruction::Store64 { base, disp, src } => {
                check_store(pc, &mut st, base, disp, src, 8)?;
            }

            // Barriers
            Instruction::Nop => {}
            Instruction::Lfence => {
                st.spec_fence_required = false;
            }
            Instruction::Mfence => {
                st.spec_fence_required = false;
                st.mfence_armed = true;
            }

            // Control Flow & Constant-Time Enforcement
            Instruction::JmpRel32 { rel } => {
                let target = (off as i128) + (len as i128) + (rel as i128);
                if target < 0 || (target as usize) >= text.len() {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                }
                let Some(target_idx) = find_insn_by_off(&offsets, n_insns, target as u32) else {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                };
                if rel <= 0 {
                    return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                }
                joins.record(target_idx, &st, pc)?;
                live = false;
            }
            Instruction::JccRel32 { cond, rel } => {
                if st.flags_secret {
                    return Err(Stage0VcgError::SecretDependentBranch { pc, cond });
                }
                let target = (off as i128) + (len as i128) + (rel as i128);
                if target < 0 || (target as usize) >= text.len() {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                }
                let Some(target_idx) = find_insn_by_off(&offsets, n_insns, target as u32) else {
                    return Err(Stage0VcgError::InvalidControlFlowTarget { pc, target });
                };
                // Either way opens a Spectre-v1 speculation window requiring LFENCE!
                st.spec_fence_required = true;
                if target_idx <= idx {
                    // Counted backward loop: `CMP iv, bound; JB loop`, checked by `next_counted_loop`
                    // and at its head. Here the flags must still be those of that `CMP`.
                    let counted = next_loop.is_some_and(|lp| lp.back == idx && lp.cmp == st.last_cmp);
                    if !counted || !loop_entered || !iv_advanced {
                        return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
                    }
                } else {
                    joins.record(target_idx, &st, pc)?;
                    if cond == Cond::Ae {
                        let narrowed = match st.last_cmp {
                            LastCmp::RegImm { lhs, rhs_val } if rhs_val > 0 => Some((lhs, rhs_val)),
                            LastCmp::RegReg { lhs, rhs } => st.regs[rhs as usize]
                                .is_exact()
                                .filter(|&v| v > 0)
                                .map(|v| (lhs, v)),
                            _ => None,
                        };
                        if let Some((lhs, bound)) = narrowed {
                            let prev = st.regs[lhs as usize];
                            st.regs[lhs as usize] = RegState {
                                lo: prev.lo.min(bound - 1),
                                hi: prev.hi.min(bound - 1),
                                secret: prev.secret,
                            };
                        }
                    }
                }
            }
            Instruction::JmpReg { .. } | Instruction::Ret => {
                return Err(Stage0VcgError::UnprovedIndirectJump { pc });
            }
            Instruction::Vmcall | Instruction::Hlt => {
                if st.regs[reg::RAX as usize].is_exact() != Some(PCBM_VMCALL_EXIT_SYSCALL) {
                    return Err(Stage0VcgError::UnauthorizedExit { pc });
                }
                live = false;
            }
            Instruction::Rdtsc
            | Instruction::Rdmsr
            | Instruction::Wrmsr
            | Instruction::MovFromCr { .. }
            | Instruction::MovToCr { .. }
            | Instruction::Cli
            | Instruction::Sti
            | Instruction::Invd
            | Instruction::Vmlaunch
            | Instruction::Vmxoff => {
                return Err(Stage0VcgError::IllegalOrPrivilegedInsn { pc });
            }
        }

    }

    if live {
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
    Ok((
        STAGE0_VCG_NUM_VARS,
        STAGE0_VCG_NUM_CLAUSES,
        STAGE0_VCG_PACKED_CNF_LEN,
    ))
}
