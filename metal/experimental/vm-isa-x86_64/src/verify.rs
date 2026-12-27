#![forbid(unsafe_code)]

//! Static x86-64 machine-code verifier & 64-bit constant-time / Spectre-v1 / EPT / VT-d lifter.
//!
//! Directly inspects raw variable-length x86-64 machine bytes inside a `.pcbm` v1 bundle's
//! `.text` section without trusting any source code or compiler:
//! 1. Strict instruction-boundary CFI & whitelist (rejects `RDTSC`, `RDMSR`/`WRMSR`, `CR*`,
//!    `CLI`/`STI`, `INVD`, `VMLAUNCH`/`VMXOFF`, and unproved indirect jumps).
//! 2. Constant-time secret-taint analysis (`arXiv:2611.28436`): rejects any secret-dependent
//!    conditional branch `Jcc` (requiring branchless `CMOVcc`) and any secret-dependent
//!    memory address. A load from memory where a secret may have been stored is secret;
//!    memory at entry counts as public.
//! 3. Spectre-v1 / load-value speculation barrier enforcement: mandates `LFENCE` (or `MFENCE`)
//!    after every conditional branch `Jcc` and every memory load before any subsequent memory
//!    load/store.
//! 4. 4KB `EPT` W^X + `VT-d` DMA aperture containment + mandatory `MFENCE` before DMA doorbells.
//! 5. Counted-loop induction ranking, static WCET cycle bound, and `SmtRefutationOracle` hook
//!    for `metal-smt` `QF_BV` + `stage0-lrat-check` proof emission.

#[cfg(any(feature = "std", test))]
extern crate std;

use core::fmt;

#[cfg(any(feature = "std", test))]
use std::collections::VecDeque;
#[cfg(any(feature = "std", test))]
use std::vec::Vec;

use vm_pcbm_format::{ISA_X86_64, PcbmBundle};

#[cfg(any(feature = "std", test))]
use crate::decode::{Cond, Instruction, decode, reg};
#[cfg(any(feature = "std", test))]
use crate::kernel::DMA_DOORBELL_OFFSET;
use crate::kernel::{
    GUEST_CODE_BASE, PCBM_VMCALL_EXIT_SYSCALL, STAGE0_VMX_MONITOR_BASE,
    STAGE0_VMX_MONITOR_SIZE, VTD_DMA_BASE, VTD_DMA_SIZE,
};
use crate::stage0_vcg::{
    STAGE0_VCG_PACKED_CNF_LEN, Stage0VcgError, emit_x86_64_stage0_vcg_packed_cnf,
};

/// Verification policy configuration for [`verify_bundle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyConfig {
    /// Guest-physical load address where `.text` is mapped in 4KB EPT (`R|X`, W^X locked).
    pub code_base: u64,
    /// Stage-0 VMX-Root Monitor RAM base (unmapped in EPT, forbidden in VT-d).
    pub monitor_base: u64,
    /// Stage-0 VMX-Root Monitor RAM size in bytes.
    pub monitor_size: u64,
    /// Locked VT-d SLPT DMA aperture base address.
    pub vtd_dma_base: u64,
    /// Locked VT-d SLPT DMA aperture size in bytes.
    pub vtd_dma_size: u64,
    /// Bitmask of GPRs considered secret-tainted on entry (default: `1 << RDI`).
    pub secret_input_regs: u16,
    /// Authorized `VMCALL`/`HLT` exit syscall constant in `RAX` (`Some(93)` by default).
    pub exit_syscall_id: Option<u64>,
    /// Allow clean `HLT` exit (in addition to `VMCALL`).
    pub allow_hlt_exit: bool,
    /// Allow clean `RET` exit.
    pub allow_ret_exit: bool,
    /// Reject ALL backward branches unconditionally (strict acyclic DAG mode).
    pub forbid_backward_branches: bool,
    /// Enforce mandatory `LFENCE` after conditional branches & memory loads.
    pub enforce_lfence: bool,
    /// Enforce mandatory `MFENCE` before DMA doorbell MMIO writes.
    pub enforce_mfence_dma: bool,
}

impl Default for VerifyConfig {
    fn default() -> Self {
        Self {
            code_base: GUEST_CODE_BASE,
            monitor_base: STAGE0_VMX_MONITOR_BASE,
            monitor_size: STAGE0_VMX_MONITOR_SIZE,
            vtd_dma_base: VTD_DMA_BASE,
            vtd_dma_size: VTD_DMA_SIZE,
            secret_input_regs: 1u16 << 7, // RDI
            exit_syscall_id: Some(PCBM_VMCALL_EXIT_SYSCALL),
            allow_hlt_exit: false,
            allow_ret_exit: false,
            forbid_backward_branches: false,
            enforce_lfence: true,
            enforce_mfence_dma: true,
        }
    }
}

/// Abstract pointer provenance tag tracked through base+offset arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provenance {
    Scalar,
    Arena,
    VtdDma,
    Mmio,
    Code,
    Unknown,
}

#[cfg(any(feature = "std", test))]
impl Provenance {
    fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }

    fn combine_add(self, other: Self) -> Self {
        match (self, other) {
            (Self::Scalar, p) | (p, Self::Scalar) => p,
            _ => Self::Unknown,
        }
    }
}

/// Sound 64-bit abstract register value combining unsigned intervals, known bits,
/// pointer provenance, and constant-time secret taint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbsVal {
    pub min: u64,
    pub max: u64,
    pub known_zero: u64,
    pub known_one: u64,
    pub prov: Provenance,
    pub secret: bool,
}

impl AbsVal {
    pub const fn top(secret: bool) -> Self {
        Self {
            min: 0,
            max: u64::MAX,
            known_zero: 0,
            known_one: 0,
            prov: Provenance::Scalar,
            secret,
        }
    }

    pub const fn const_u64(v: u64, prov: Provenance, secret: bool) -> Self {
        Self {
            min: v,
            max: v,
            known_zero: !v,
            known_one: v,
            prov,
            secret,
        }
    }

    pub const fn range(min: u64, max: u64, prov: Provenance, secret: bool) -> Self {
        let mut kz = 0u64;
        if max == 0 {
            kz = !0u64;
        } else {
            let leading = max.leading_zeros();
            if leading > 0 {
                kz = !0u64 << (64 - leading);
            }
        }
        let ko = if min == max { min } else { 0 };
        Self {
            min,
            max,
            known_zero: kz,
            known_one: ko,
            prov,
            secret,
        }
    }

    pub const fn is_const(&self) -> Option<u64> {
        if self.min == self.max { Some(self.min) } else { None }
    }

    #[cfg(any(feature = "std", test))]
    fn normalize(mut self) -> Self {
        let kz_upper = !self.known_zero;
        if self.max > kz_upper {
            self.max = kz_upper;
        }
        if self.min < self.known_one {
            self.min = self.known_one;
        }
        if self.max == 0 {
            self.known_zero = !0u64;
        } else {
            let leading = self.max.leading_zeros();
            if leading > 0 {
                self.known_zero |= !0u64 << (64 - leading);
            }
        }
        if self.min == self.max {
            self.known_one = self.min;
            self.known_zero = !self.min;
        }
        self
    }

    #[cfg(any(feature = "std", test))]
    fn join(self, other: Self) -> Self {
        Self {
            min: self.min.min(other.min),
            max: self.max.max(other.max),
            known_zero: self.known_zero & other.known_zero,
            known_one: self.known_one & other.known_one,
            prov: self.prov.join(other.prov),
            secret: self.secret || other.secret,
        }
        .normalize()
    }

    #[cfg(any(feature = "std", test))]
    fn widen(old: Self, new: Self) -> Self {
        let min = if new.min < old.min { 0 } else { old.min };
        let max = if new.max > old.max { u64::MAX } else { old.max };
        let mut out = Self {
            min,
            max,
            known_zero: old.known_zero & new.known_zero,
            known_one: old.known_one & new.known_one,
            prov: old.prov.join(new.prov),
            secret: old.secret || new.secret,
        };
        if max == u64::MAX {
            out.known_zero = 0;
        }
        if min == 0 {
            out.known_one = 0;
        }
        out.normalize()
    }
}

/// Memory access kind recorded in a lifted [`MemoryObligation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemAccessKind {
    Load,
    Store,
    VtdDmaTransfer,
}

/// Authorized physical capability region proved for a memory or VT-d DMA instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthorizedRegion {
    Arena,
    VtdDma,
    Mmio,
    CodeReadOnly,
}

/// Structured memory or VT-d DMA safety proof obligation emitted for every reachable access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryObligation {
    pub pc: u64,
    pub kind: MemAccessKind,
    pub width_bytes: u64,
    pub addr_min: u64,
    pub addr_max: u64,
    pub provenance: Provenance,
    pub region: AuthorizedRegion,
}

/// Structured loop termination proof obligation emitted for every CFG back-edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopObligation {
    pub header_pc: u64,
    pub back_edge_pc: u64,
    pub induction_reg: u8,
    pub step: i32,
    pub max_iterations: u64,
}

/// Pluggable SMT refutation oracle interface for `metal-smt` integration.
pub trait SmtRefutationOracle {
    fn verify_obligations(
        &self,
        bundle: &PcbmBundle<'_>,
        code_base: u64,
        vtd_dma_base: u64,
        vtd_dma_size: u64,
        mem_obligations: &[MemoryObligation],
        loop_obligations: &[LoopObligation],
    ) -> Result<Option<u64>, VerifyError>;
}

/// Complete machine-code verification certificate returned on success.
#[cfg(any(feature = "std", test))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerificationReport {
    pub decoded_instructions: usize,
    pub reachable_instructions: usize,
    pub lfence_barriers_verified: usize,
    pub mfence_barriers_verified: usize,
    pub cmov_constant_time_ops: usize,
    pub proved_wcet_cycles: u64,
    pub header_wcet_budget: u64,
    pub memory_obligations: Vec<MemoryObligation>,
    pub loop_obligations: Vec<LoopObligation>,
    pub oracle_proof_id: Option<u64>,
}

/// Deterministic rejection reasons produced by [`verify_bundle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    WrongIsa(u32),
    AddressOverflow { pc: u64 },
    CodeRegionOverlap,
    IllegalInstruction { pc: u64 },
    PrivilegedInstruction { pc: u64 },
    SecretDependentBranch { pc: u64, cond: crate::decode::Cond },
    SecretDependentMemoryAccess { pc: u64 },
    MissingSpeculationBarrier { pc: u64 },
    MissingDmaFence { pc: u64 },
    VtdDmaOutOfBounds { pc: u64, addr_min: u64, addr_max: u64 },
    UnauthorizedExit { pc: u64 },
    OutOfBoundsControlFlow { pc: u64, target: i128 },
    InvalidBranchBoundary { pc: u64, target: u64 },
    UnprovedIndirectJump { pc: u64 },
    FallthroughPastCodeEnd { pc: u64 },
    UnboundedLoop { back_edge_pc: u64, target_pc: u64 },
    WcetExceeded { proved: u64, budget: u64 },
    MonitorVaultViolation { pc: u64, addr_min: u64, addr_max: u64 },
    ArenaOutOfBounds { pc: u64, addr_min: u64, addr_max: u64, arena_end: u64 },
    UnauthorizedMmio { pc: u64, addr_min: u64, addr_max: u64 },
    WxViolation { pc: u64, addr_min: u64, addr_max: u64 },
    UnauthorizedMemoryAccess { pc: u64, addr_min: u64, addr_max: u64 },
    FixpointDidNotConverge,
    OracleRefuted { pc: u64 },
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongIsa(id) => write!(f, "expected x86_64 ISA ({ISA_X86_64}), got {id}"),
            Self::AddressOverflow { pc } => write!(f, "64-bit address overflow at RIP 0x{pc:08x}"),
            Self::CodeRegionOverlap => write!(f, "code/arena/MMIO/monitor windows overlap"),
            Self::IllegalInstruction { pc } => write!(f, "illegal x86_64 encoding at RIP 0x{pc:08x}"),
            Self::PrivilegedInstruction { pc } => {
                write!(f, "forbidden privileged or timing instruction at RIP 0x{pc:08x}")
            }
            Self::SecretDependentBranch { pc, cond } => {
                write!(f, "constant-time violation: secret-dependent J{cond:?} at RIP 0x{pc:08x} (use CMOVcc)")
            }
            Self::SecretDependentMemoryAccess { pc } => {
                write!(f, "constant-time violation: secret-dependent memory address at RIP 0x{pc:08x}")
            }
            Self::MissingSpeculationBarrier { pc } => {
                write!(f, "Spectre-v1 violation: missing LFENCE before memory access at RIP 0x{pc:08x}")
            }
            Self::MissingDmaFence { pc } => {
                write!(f, "DMA ordering violation: missing MFENCE before doorbell at RIP 0x{pc:08x}")
            }
            Self::VtdDmaOutOfBounds { pc, addr_min, addr_max } => write!(
                f,
                "VT-d DMA aperture violation at RIP 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::UnauthorizedExit { pc } => write!(f, "unauthorized VMCALL/HLT/RET exit at RIP 0x{pc:08x}"),
            Self::OutOfBoundsControlFlow { pc, target } => {
                write!(f, "branch at RIP 0x{pc:08x} escapes .text (target 0x{target:x})")
            }
            Self::InvalidBranchBoundary { pc, target } => {
                write!(f, "branch at RIP 0x{pc:08x} lands mid-instruction (target 0x{target:x})")
            }
            Self::UnprovedIndirectJump { pc } => write!(f, "unproved indirect jump at RIP 0x{pc:08x}"),
            Self::FallthroughPastCodeEnd { pc } => write!(f, "fallthrough past .text end at RIP 0x{pc:08x}"),
            Self::UnboundedLoop { back_edge_pc, target_pc } => {
                write!(f, "unbounded loop 0x{back_edge_pc:08x} -> 0x{target_pc:08x}")
            }
            Self::WcetExceeded { proved, budget } => {
                write!(f, "proved WCET ({proved}) exceeds header budget ({budget})")
            }
            Self::MonitorVaultViolation { pc, addr_min, addr_max } => write!(
                f,
                "Stage-0 VMX Monitor RAM violation at RIP 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::ArenaOutOfBounds { pc, addr_min, addr_max, arena_end } => write!(
                f,
                "EPT Arena out-of-bounds at RIP 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}] > 0x{arena_end:x}"
            ),
            Self::UnauthorizedMmio { pc, addr_min, addr_max } => write!(
                f,
                "unauthorized MMIO access at RIP 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::WxViolation { pc, addr_min, addr_max } => write!(
                f,
                "EPT W^X violation (write to executable code) at RIP 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::UnauthorizedMemoryAccess { pc, addr_min, addr_max } => write!(
                f,
                "unauthorized memory access at RIP 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::FixpointDidNotConverge => write!(f, "abstract interpretation fixpoint failed to converge"),
            Self::OracleRefuted { pc } => write!(f, "SMT oracle rejected obligation at RIP 0x{pc:08x}"),
        }
    }
}

impl core::error::Error for VerifyError {}

/// Zero-heap `#![no_std]` fast-path verification delegating to the Stage-0 VMX VCG.
pub fn verify_bundle_no_std(
    bundle: &PcbmBundle<'_>,
    config: &VerifyConfig,
) -> Result<(u32, u32, usize), Stage0VcgError> {
    let mut cnf = [0u8; STAGE0_VCG_PACKED_CNF_LEN];
    emit_x86_64_stage0_vcg_packed_cnf(
        &bundle.header,
        bundle.text,
        config.code_base,
        config.monitor_base,
        config.monitor_size,
        &mut cnf,
    )
}

#[cfg(any(feature = "std", test))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CmpTrack {
    None,
    RegImm { lhs: u8, imm: u64 },
    RegReg { lhs: u8, rhs: u8 },
}

#[cfg(any(feature = "std", test))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AbsState {
    regs: [AbsVal; 16],
    last_cmp: CmpTrack,
    /// Whether the current CPU flags depend on a secret.
    flags_secret: bool,
    spec_fence_required: bool,
    mfence_armed: bool,
    staged_dma_gpa: Option<AbsVal>,
    staged_dma_len: Option<AbsVal>,
    /// Smallest range (both ends included) around every address where a secret may be stored.
    secret_mem: Option<(u64, u64)>,
}

#[cfg(any(feature = "std", test))]
impl AbsState {
    fn entry(secret_mask: u16) -> Self {
        let mut regs = [AbsVal::top(false); 16];
        for (i, r) in regs.iter_mut().enumerate() {
            if ((secret_mask >> i) & 1) != 0 {
                *r = AbsVal::top(true);
            }
        }
        Self {
            regs,
            last_cmp: CmpTrack::None,
            flags_secret: false,
            spec_fence_required: false,
            mfence_armed: false,
            staged_dma_gpa: None,
            staged_dma_len: None,
            secret_mem: None,
        }
    }

    fn set_reg(&mut self, r: u8, val: AbsVal) {
        self.regs[r as usize] = val.normalize();
        match self.last_cmp {
            CmpTrack::RegImm { lhs, .. } if lhs == r => self.last_cmp = CmpTrack::None,
            CmpTrack::RegReg { lhs, rhs, .. } if lhs == r || rhs == r => {
                self.last_cmp = CmpTrack::None;
            }
            _ => {}
        }
    }

    /// Result of an ALU instruction that also sets the flags from that result.
    fn set_alu(&mut self, r: u8, val: AbsVal) {
        self.set_reg(r, val);
        self.last_cmp = CmpTrack::None;
        self.flags_secret = val.secret;
    }

    fn join(&self, other: &Self) -> Self {
        let mut out = *self;
        for i in 0..16 {
            out.regs[i] = self.regs[i].join(other.regs[i]);
        }
        out.last_cmp = if self.last_cmp == other.last_cmp {
            self.last_cmp
        } else {
            CmpTrack::None
        };
        out.flags_secret = self.flags_secret || other.flags_secret;
        out.spec_fence_required = self.spec_fence_required || other.spec_fence_required;
        out.mfence_armed = self.mfence_armed && other.mfence_armed;
        out.staged_dma_gpa = match (self.staged_dma_gpa, other.staged_dma_gpa) {
            (Some(a), Some(b)) => Some(a.join(b)),
            _ => None,
        };
        out.staged_dma_len = match (self.staged_dma_len, other.staged_dma_len) {
            (Some(a), Some(b)) => Some(a.join(b)),
            _ => None,
        };
        out.secret_mem = match (self.secret_mem, other.secret_mem) {
            (Some(a), Some(b)) => Some((a.0.min(b.0), a.1.max(b.1))),
            (a, b) => a.or(b),
        };
        out
    }

    fn widen(&self, new: &Self) -> Self {
        let mut out = *self;
        for i in 0..16 {
            out.regs[i] = AbsVal::widen(self.regs[i], new.regs[i]);
        }
        out.last_cmp = if self.last_cmp == new.last_cmp {
            self.last_cmp
        } else {
            CmpTrack::None
        };
        out.flags_secret = self.flags_secret || new.flags_secret;
        out.spec_fence_required = self.spec_fence_required || new.spec_fence_required;
        out.mfence_armed = self.mfence_armed && new.mfence_armed;
        out.staged_dma_gpa = match (self.staged_dma_gpa, new.staged_dma_gpa) {
            (Some(a), Some(b)) => Some(AbsVal::widen(a, b)),
            _ => None,
        };
        out.staged_dma_len = match (self.staged_dma_len, new.staged_dma_len) {
            (Some(a), Some(b)) => Some(AbsVal::widen(a, b)),
            _ => None,
        };
        out.secret_mem = match (self.secret_mem, new.secret_mem) {
            (Some(a), Some(b)) if b.0 < a.0 || b.1 > a.1 => Some((0, u64::MAX)),
            (a, b) => a.or(b),
        };
        out
    }
}

#[cfg(any(feature = "std", test))]
#[derive(Clone, Copy)]
struct RegionLayout {
    code_base: u64,
    code_end: u64,
    arena_base: u64,
    arena_end: u64,
    vtd_dma_base: u64,
    vtd_dma_end: u64,
    mmio_base: u64,
    mmio_end: u64,
    monitor_base: u64,
    monitor_end: u64,
}

#[cfg(any(feature = "std", test))]
impl RegionLayout {
    fn tag_const_prov(&self, addr: u64) -> Provenance {
        if addr >= self.vtd_dma_base && addr < self.vtd_dma_end {
            Provenance::VtdDma
        } else if addr >= self.arena_base && addr < self.arena_end {
            Provenance::Arena
        } else if self.mmio_base < self.mmio_end && addr >= self.mmio_base && addr < self.mmio_end {
            Provenance::Mmio
        } else if addr >= self.code_base && addr < self.code_end {
            Provenance::Code
        } else {
            Provenance::Scalar
        }
    }

    fn overlaps(a0: u64, a1: u64, b0: u64, b1: u64) -> bool {
        a0 < a1 && b0 < b1 && a0 < b1 && b0 < a1
    }

    fn check_access(
        &self,
        pc: u64,
        ea_min: u64,
        ea_max: u64,
        width: u64,
        kind: MemAccessKind,
    ) -> Result<AuthorizedRegion, VerifyError> {
        let ea_last_max = ea_max
            .checked_add(width - 1)
            .ok_or(VerifyError::AddressOverflow { pc })?;
        let ea_end_excl = ea_last_max.saturating_add(1);

        if self.monitor_base < self.monitor_end
            && ea_min < self.monitor_end
            && ea_last_max >= self.monitor_base
            && ea_min >= self.monitor_base
        {
            return Err(VerifyError::MonitorVaultViolation {
                pc,
                addr_min: ea_min,
                addr_max: ea_last_max,
            });
        }

        if ea_min >= self.vtd_dma_base && ea_last_max < self.vtd_dma_end {
            return Ok(AuthorizedRegion::VtdDma);
        }
        if ea_min >= self.arena_base && ea_last_max < self.arena_end {
            return Ok(AuthorizedRegion::Arena);
        }
        if self.mmio_base < self.mmio_end
            && ea_min >= self.mmio_base
            && ea_last_max < self.mmio_end
        {
            return Ok(AuthorizedRegion::Mmio);
        }
        if ea_min >= self.code_base && ea_last_max < self.code_end {
            return match kind {
                MemAccessKind::Load => Ok(AuthorizedRegion::CodeReadOnly),
                MemAccessKind::Store | MemAccessKind::VtdDmaTransfer => {
                    Err(VerifyError::WxViolation {
                        pc,
                        addr_min: ea_min,
                        addr_max: ea_last_max,
                    })
                }
            };
        }

        if self.monitor_base < self.monitor_end
            && ea_min < self.monitor_end
            && ea_end_excl > self.monitor_base
            && ea_min != 0
        {
            return Err(VerifyError::MonitorVaultViolation {
                pc,
                addr_min: ea_min,
                addr_max: ea_last_max,
            });
        }
        if ea_min >= self.arena_base && ea_min < self.arena_end && ea_last_max >= self.arena_end {
            return Err(VerifyError::ArenaOutOfBounds {
                pc,
                addr_min: ea_min,
                addr_max: ea_last_max,
                arena_end: self.arena_end,
            });
        }
        if ea_min >= 0xFE00_0000 && ea_last_max < 0xFF00_0000 {
            return Err(VerifyError::UnauthorizedMmio {
                pc,
                addr_min: ea_min,
                addr_max: ea_last_max,
            });
        }
        if ea_min == 0 && ea_last_max == u64::MAX {
            return Err(VerifyError::ArenaOutOfBounds {
                pc,
                addr_min: ea_min,
                addr_max: ea_last_max,
                arena_end: self.arena_end,
            });
        }
        Err(VerifyError::UnauthorizedMemoryAccess {
            pc,
            addr_min: ea_min,
            addr_max: ea_last_max,
        })
    }
}

#[cfg(any(feature = "std", test))]
#[derive(Clone, Copy)]
struct DecodedSlot {
    inst: Instruction,
    offset: usize,
    len: usize,
}

#[cfg(any(feature = "std", test))]
#[derive(Clone, Copy)]
struct ProvedLoop {
    header: usize,
    tail: usize,
    induction_reg: u8,
    step: i32,
    max_iters: u64,
}

/// Verify a `.pcbm` v1 x86-64 bundle statically without executing a single instruction.
#[cfg(any(feature = "std", test))]
pub fn verify_bundle(
    bundle: &PcbmBundle<'_>,
    config: &VerifyConfig,
) -> Result<VerificationReport, VerifyError> {
    verify_bundle_internal(bundle, config, None)
}

/// Verify a `.pcbm` v1 x86-64 bundle and cross-check all lifted obligations through
/// an external [`SmtRefutationOracle`] (such as `metal-smt`).
#[cfg(any(feature = "std", test))]
pub fn verify_bundle_with_oracle(
    bundle: &PcbmBundle<'_>,
    config: &VerifyConfig,
    oracle: &dyn SmtRefutationOracle,
) -> Result<VerificationReport, VerifyError> {
    verify_bundle_internal(bundle, config, Some(oracle))
}

#[cfg(any(feature = "std", test))]
fn verify_bundle_internal(
    bundle: &PcbmBundle<'_>,
    config: &VerifyConfig,
    oracle: Option<&dyn SmtRefutationOracle>,
) -> Result<VerificationReport, VerifyError> {
    let hdr = &bundle.header;
    if hdr.isa_id != ISA_X86_64 {
        return Err(VerifyError::WrongIsa(hdr.isa_id));
    }

    let code_end = config
        .code_base
        .checked_add(hdr.text_size as u64)
        .ok_or(VerifyError::AddressOverflow { pc: config.code_base })?;
    let arena_end = hdr
        .arena_end()
        .ok_or(VerifyError::AddressOverflow { pc: config.code_base })?;
    let mmio_end = hdr
        .mmio_end()
        .ok_or(VerifyError::AddressOverflow { pc: config.code_base })?;
    let monitor_end = config
        .monitor_base
        .checked_add(config.monitor_size)
        .ok_or(VerifyError::AddressOverflow { pc: config.monitor_base })?;
    let vtd_dma_end = config
        .vtd_dma_base
        .checked_add(config.vtd_dma_size)
        .ok_or(VerifyError::AddressOverflow { pc: config.vtd_dma_base })?;

    if RegionLayout::overlaps(config.code_base, code_end, hdr.arena_base, arena_end)
        || RegionLayout::overlaps(config.code_base, code_end, hdr.mmio_base, mmio_end)
        || RegionLayout::overlaps(config.code_base, code_end, config.monitor_base, monitor_end)
        || RegionLayout::overlaps(hdr.arena_base, arena_end, config.monitor_base, monitor_end)
        || RegionLayout::overlaps(hdr.mmio_base, mmio_end, config.monitor_base, monitor_end)
        || RegionLayout::overlaps(config.vtd_dma_base, vtd_dma_end, config.monitor_base, monitor_end)
    {
        return Err(VerifyError::CodeRegionOverlap);
    }

    let layout = RegionLayout {
        code_base: config.code_base,
        code_end,
        arena_base: hdr.arena_base,
        arena_end,
        vtd_dma_base: config.vtd_dma_base,
        vtd_dma_end,
        mmio_base: hdr.mmio_base,
        mmio_end,
        monitor_base: config.monitor_base,
        monitor_end,
    };

    // Pass 1: Variable-length x86-64 decode & whitelist
    let mut slots: Vec<DecodedSlot> = Vec::new();
    let mut cursor = 0usize;
    while cursor < bundle.text.len() {
        let pc = config.code_base + (cursor as u64);
        let (inst, len) =
            decode(&bundle.text[cursor..]).map_err(|_| VerifyError::IllegalInstruction { pc })?;
        if inst.is_privileged_or_timing() {
            return Err(VerifyError::PrivilegedInstruction { pc });
        }
        match inst {
            Instruction::JmpReg { .. } => return Err(VerifyError::UnprovedIndirectJump { pc }),
            Instruction::Ret if !config.allow_ret_exit => {
                return Err(VerifyError::UnauthorizedExit { pc });
            }
            Instruction::Hlt if !config.allow_hlt_exit => {
                return Err(VerifyError::UnauthorizedExit { pc });
            }
            _ => {}
        }
        slots.push(DecodedSlot {
            inst,
            offset: cursor,
            len,
        });
        cursor += len;
    }

    let n = slots.len();
    let entry_idx = slots
        .iter()
        .position(|s| s.offset == hdr.entry_offset as usize)
        .ok_or(VerifyError::InvalidBranchBoundary {
            pc: config.code_base,
            target: config.code_base + (hdr.entry_offset as u64),
        })?;

    // Pass 2: Resolve exact branch targets against decoded instruction boundaries & build CFG
    let mut succs: Vec<[Option<usize>; 2]> = std::vec![[None, None]; n];
    for i in 0..n {
        let s = slots[i];
        let pc = config.code_base + (s.offset as u64);
        let next_off = (s.offset + s.len) as i128;
        match s.inst {
            Instruction::JmpRel32 { rel } => {
                let target_off = next_off + (rel as i128);
                if target_off < 0 || target_off >= (bundle.text.len() as i128) {
                    return Err(VerifyError::OutOfBoundsControlFlow {
                        pc,
                        target: (config.code_base as i128) + target_off,
                    });
                }
                let tgt = slots
                    .iter()
                    .position(|sl| sl.offset == target_off as usize)
                    .ok_or(VerifyError::InvalidBranchBoundary {
                        pc,
                        target: config.code_base + (target_off as u64),
                    })?;
                succs[i][0] = Some(tgt);
            }
            Instruction::JccRel32 { rel, .. } => {
                let target_off = next_off + (rel as i128);
                if target_off < 0 || target_off >= (bundle.text.len() as i128) {
                    return Err(VerifyError::OutOfBoundsControlFlow {
                        pc,
                        target: (config.code_base as i128) + target_off,
                    });
                }
                let tgt = slots
                    .iter()
                    .position(|sl| sl.offset == target_off as usize)
                    .ok_or(VerifyError::InvalidBranchBoundary {
                        pc,
                        target: config.code_base + (target_off as u64),
                    })?;
                succs[i][0] = Some(tgt);
                if i + 1 < n {
                    succs[i][1] = Some(i + 1);
                }
            }
            Instruction::Vmcall | Instruction::Hlt | Instruction::Ret => {}
            _ => {
                if i + 1 < n {
                    succs[i][0] = Some(i + 1);
                }
            }
        }
    }

    let mut color = std::vec![0u8; n];
    let mut back_edges: Vec<(usize, usize)> = Vec::new();
    dfs_cfg(entry_idx, &succs, &mut color, &mut back_edges);

    for i in 0..n {
        if color[i] == 0 {
            continue;
        }
        let is_term = matches!(
            slots[i].inst,
            Instruction::JmpRel32 { .. }
                | Instruction::Vmcall
                | Instruction::Hlt
                | Instruction::Ret
        );
        if !is_term && i + 1 >= n {
            return Err(VerifyError::FallthroughPastCodeEnd {
                pc: config.code_base + (slots[i].offset as u64),
            });
        }
    }

    if config.forbid_backward_branches
        && let Some(&(tail, header)) = back_edges.first()
    {
        return Err(VerifyError::UnboundedLoop {
            back_edge_pc: config.code_base + (slots[tail].offset as u64),
            target_pc: config.code_base + (slots[header].offset as u64),
        });
    }

    for &(tail, header) in &back_edges {
        let tail_pc = config.code_base + (slots[tail].offset as u64);
        let hdr_pc = config.code_base + (slots[header].offset as u64);
        if header > tail || matches!(slots[tail].inst, Instruction::JmpRel32 { .. }) {
            return Err(VerifyError::UnboundedLoop {
                back_edge_pc: tail_pc,
                target_pc: hdr_pc,
            });
        }
        // A loop may be entered only at its header: no jump from outside `header..=tail`,
        // and no program entry, into the rest of it.
        let into_middle = |dst: usize| dst > header && dst <= tail;
        let jumped_into = (0..header).chain(tail + 1..n).any(|src| {
            color[src] != 0 && succs[src].into_iter().flatten().any(into_middle)
        });
        if into_middle(entry_idx) || jumped_into {
            return Err(VerifyError::UnboundedLoop {
                back_edge_pc: tail_pc,
                target_pc: hdr_pc,
            });
        }
    }

    // Pass 3A: Path-sensitive abstract fixpoint over the complete CFG. `states[i]` holds
    // before every execution of instruction `i`.
    let mut states: Vec<Option<AbsState>> = std::vec![None; n];
    run_abstract_fixpoint(&slots, &succs, entry_idx, config, &layout, &mut states)?;

    // Pass 3B: Prove finite loop ranking witness for every back-edge
    let mut proved_loops = Vec::with_capacity(back_edges.len());
    for &(tail, header) in &back_edges {
        let err = VerifyError::UnboundedLoop {
            back_edge_pc: config.code_base + (slots[tail].offset as u64),
            target_pc: config.code_base + (slots[header].offset as u64),
        };
        // State in which the loop is entered: join over every edge into the header from
        // outside the loop. Taken from the full fixpoint, so it covers entries on later
        // rounds of an enclosing loop.
        let mut entry = (header == entry_idx).then(|| AbsState::entry(config.secret_input_regs));
        for src in (0..header).chain(tail + 1..n) {
            let Some(st) = states[src] else { continue };
            for (dst, out) in flow(&st, slots[src].inst, succs[src], &layout).into_iter().flatten() {
                if dst == header {
                    entry = Some(entry.map_or(out, |e| e.join(&out)));
                }
            }
        }
        let (Some(entry), Some(tail_st)) = (entry, states[tail]) else {
            return Err(err);
        };
        proved_loops.push(prove_bounded_loop(
            &slots, &succs, &back_edges, header, tail, &entry, &tail_st, err,
        )?);
    }

    // Pass 4: Enforce constant-time branches, LFENCE, EPT W^X, VT-d DMA, MFENCE, and authorized exit
    let mut mem_obligations = Vec::new();
    let mut reachable_count = 0usize;
    let mut lfence_count = 0usize;
    let mut mfence_count = 0usize;
    let mut cmov_count = 0usize;

    for i in 0..n {
        let Some(st) = states[i] else {
            continue;
        };
        reachable_count += 1;
        let pc = config.code_base + (slots[i].offset as u64);

        match slots[i].inst {
            Instruction::Lfence => lfence_count += 1,
            Instruction::Mfence => mfence_count += 1,
            Instruction::Cmov { .. } => cmov_count += 1,
            Instruction::JccRel32 { cond, .. } => {
                if st.flags_secret {
                    return Err(VerifyError::SecretDependentBranch { pc, cond });
                }
            }
            Instruction::Load8 { base, disp, .. } => {
                mem_obligations.push(checked_mem_op(pc, &st, base, disp, 1, MemAccessKind::Load, &layout, config)?);
            }
            Instruction::Load32 { base, disp, .. } => {
                mem_obligations.push(checked_mem_op(pc, &st, base, disp, 4, MemAccessKind::Load, &layout, config)?);
            }
            Instruction::Load64 { base, disp, .. } => {
                mem_obligations.push(checked_mem_op(pc, &st, base, disp, 8, MemAccessKind::Load, &layout, config)?);
            }
            Instruction::Store8 { base, disp, .. }
            | Instruction::Store32 { base, disp, .. }
            | Instruction::Store64 { base, disp, .. } => {
                let width = match slots[i].inst {
                    Instruction::Store8 { .. } => 1,
                    Instruction::Store32 { .. } => 4,
                    _ => 8,
                };
                let ob = checked_mem_op(pc, &st, base, disp, width, MemAccessKind::Store, &layout, config)?;
                // Any width rings the doorbell, so every store that may touch it is checked.
                let doorbell = layout.mmio_base.saturating_add(DMA_DOORBELL_OFFSET);
                if ob.region == AuthorizedRegion::Mmio
                    && ob.addr_min <= doorbell.saturating_add(3)
                    && ob.addr_max + (width - 1) >= doorbell
                {
                    mem_obligations.push(checked_dma_transfer(pc, &st, &layout, config)?);
                }
                mem_obligations.push(ob);
            }
            Instruction::Vmcall => {
                let Some(allowed_id) = config.exit_syscall_id else {
                    return Err(VerifyError::UnauthorizedExit { pc });
                };
                if st.regs[reg::RAX as usize].is_const() != Some(allowed_id) {
                    return Err(VerifyError::UnauthorizedExit { pc });
                }
            }
            Instruction::Hlt => {
                if !config.allow_hlt_exit {
                    return Err(VerifyError::UnauthorizedExit { pc });
                }
                if let Some(allowed_id) = config.exit_syscall_id
                    && st.regs[reg::RAX as usize].is_const() != Some(allowed_id)
                {
                    return Err(VerifyError::UnauthorizedExit { pc });
                }
            }
            Instruction::Ret => {
                if !config.allow_ret_exit {
                    return Err(VerifyError::UnauthorizedExit { pc });
                }
            }
            _ => {}
        }
    }

    let proved_wcet = compute_wcet(&succs, &back_edges, &proved_loops, entry_idx, &states);
    let budget = hdr.wcet_cycles as u64;
    if proved_wcet > budget {
        return Err(VerifyError::WcetExceeded {
            proved: proved_wcet,
            budget,
        });
    }

    let loop_obligations: Vec<LoopObligation> = proved_loops
        .iter()
        .map(|lp| LoopObligation {
            header_pc: config.code_base + (slots[lp.header].offset as u64),
            back_edge_pc: config.code_base + (slots[lp.tail].offset as u64),
            induction_reg: lp.induction_reg,
            step: lp.step,
            max_iterations: lp.max_iters,
        })
        .collect();

    let oracle_proof_id = match oracle {
        Some(o) => o.verify_obligations(
            bundle,
            config.code_base,
            config.vtd_dma_base,
            config.vtd_dma_size,
            &mem_obligations,
            &loop_obligations,
        )?,
        None => None,
    };

    Ok(VerificationReport {
        decoded_instructions: n,
        reachable_instructions: reachable_count,
        lfence_barriers_verified: lfence_count,
        mfence_barriers_verified: mfence_count,
        cmov_constant_time_ops: cmov_count,
        proved_wcet_cycles: proved_wcet,
        header_wcet_budget: budget,
        memory_obligations: mem_obligations,
        loop_obligations,
        oracle_proof_id,
    })
}

/// Check the staged DMA descriptor and the `MFENCE` before a store that rings the doorbell.
#[cfg(any(feature = "std", test))]
fn checked_dma_transfer(
    pc: u64,
    st: &AbsState,
    layout: &RegionLayout,
    config: &VerifyConfig,
) -> Result<MemoryObligation, VerifyError> {
    if config.enforce_mfence_dma && !st.mfence_armed {
        return Err(VerifyError::MissingDmaFence { pc });
    }
    let (Some(gpa), Some(dlen)) = (st.staged_dma_gpa, st.staged_dma_len) else {
        return Err(VerifyError::VtdDmaOutOfBounds {
            pc,
            addr_min: 0,
            addr_max: 0,
        });
    };
    if gpa.secret || dlen.secret || dlen.min == 0 {
        return Err(VerifyError::VtdDmaOutOfBounds {
            pc,
            addr_min: gpa.min,
            addr_max: gpa.max,
        });
    }
    let dma_end = gpa
        .max
        .checked_add(dlen.max)
        .ok_or(VerifyError::AddressOverflow { pc })?;
    if RegionLayout::overlaps(gpa.min, dma_end, layout.monitor_base, layout.monitor_end)
        || gpa.min < layout.vtd_dma_base
        || dma_end > layout.vtd_dma_end
    {
        return Err(VerifyError::VtdDmaOutOfBounds {
            pc,
            addr_min: gpa.min,
            addr_max: dma_end.saturating_sub(1),
        });
    }
    Ok(MemoryObligation {
        pc,
        kind: MemAccessKind::VtdDmaTransfer,
        width_bytes: dlen.max,
        addr_min: gpa.min,
        addr_max: gpa.max,
        provenance: Provenance::VtdDma,
        region: AuthorizedRegion::VtdDma,
    })
}

#[cfg(any(feature = "std", test))]
fn dfs_cfg(
    u: usize,
    succs: &[[Option<usize>; 2]],
    color: &mut [u8],
    back_edges: &mut Vec<(usize, usize)>,
) {
    color[u] = 1;
    for v in succs[u].into_iter().flatten() {
        if color[v] == 1 {
            back_edges.push((u, v));
        } else if color[v] == 0 {
            dfs_cfg(v, succs, color, back_edges);
        }
    }
    color[u] = 2;
}

#[cfg(any(feature = "std", test))]
fn inst_dest_reg(inst: Instruction) -> Option<u8> {
    match inst {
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

/// Prove that the loop `header..=tail` ends and bound the iterations per entry, or return
/// `err`. `entry` holds whenever the loop is entered from outside, `tail_st` before `tail`.
#[cfg(any(feature = "std", test))]
#[allow(clippy::too_many_arguments)]
fn prove_bounded_loop(
    slots: &[DecodedSlot],
    succs: &[[Option<usize>; 2]],
    back_edges: &[(usize, usize)],
    header: usize,
    tail: usize,
    entry: &AbsState,
    tail_st: &AbsState,
    err: VerifyError,
) -> Result<ProvedLoop, VerifyError> {
    enum Pattern {
        IncLtReg { idx: u8, bound: u8 },
        IncLtImm { idx: u8, bound_val: u64 },
        DecNeZero { idx: u8 },
    }

    let pattern = match slots[tail].inst {
        Instruction::JccRel32 { cond: Cond::B, .. } => match tail_st.last_cmp {
            CmpTrack::RegReg { lhs, rhs } => {
                Pattern::IncLtReg { idx: lhs, bound: rhs }
            }
            CmpTrack::RegImm { lhs, imm } => {
                Pattern::IncLtImm { idx: lhs, bound_val: imm }
            }
            _ => return Err(err),
        },
        Instruction::JccRel32 { cond: Cond::Ne, .. } => match tail_st.last_cmp {
            CmpTrack::RegImm { lhs, imm: 0 } => Pattern::DecNeZero { idx: lhs },
            _ => return Err(err),
        },
        _ => return Err(err),
    };

    let (idx_reg, bound_reg_opt) = match pattern {
        Pattern::IncLtReg { idx, bound } => (idx, Some(bound)),
        Pattern::IncLtImm { idx, .. } | Pattern::DecNeZero { idx } => (idx, None),
    };

    let mut update_idx: Option<(usize, i32)> = None;
    for pos in header..=tail {
        if let Some(rd) = inst_dest_reg(slots[pos].inst) {
            if Some(rd) == bound_reg_opt {
                return Err(err);
            }
            if rd == idx_reg {
                if update_idx.is_some() {
                    return Err(err);
                }
                match slots[pos].inst {
                    Instruction::AddImm { imm, .. } if imm > 0 => {
                        update_idx = Some((pos, imm));
                    }
                    Instruction::SubImm { imm, .. } if imm > 0 => {
                        update_idx = Some((pos, -imm));
                    }
                    _ => return Err(err),
                }
            }
        }
    }

    let (upd_pos, step) = update_idx.ok_or(err)?;

    // The update must run at most once per iteration, so it may not sit in an inner loop.
    let in_inner_loop = back_edges.iter().any(|&(t, h)| {
        (t, h) != (tail, header) && h >= header && t <= tail && h <= upd_pos && upd_pos <= t
    });
    if in_inner_loop {
        return Err(err);
    }

    let mut vis = std::vec![false; tail - header + 1];
    let mut stack = std::vec![header];
    while let Some(u) = stack.pop() {
        if u == upd_pos {
            continue;
        }
        if u == tail {
            return Err(err);
        }
        let rel = u - header;
        if vis[rel] {
            continue;
        }
        vis[rel] = true;
        for v in succs[u].into_iter().flatten() {
            if v >= header && v <= tail && !(u == tail && v == header) {
                stack.push(v);
            }
        }
    }

    // do { idx += step } while (idx < bound): an update that starts below `bound` must not
    // wrap. Only the first one may start above, and then it can wrap once.
    let init = entry.regs[idx_reg as usize];
    let count_up = |bound: u64| {
        let step_u = step as u64;
        if step <= 0 || bound.checked_add(step_u).is_none() {
            return Err(err);
        }
        Ok(if init.max.checked_add(step_u).is_none() {
            1 + bound.div_ceil(step_u)
        } else {
            bound.saturating_sub(init.min).div_ceil(step_u).max(1)
        })
    };
    let max_iters = match pattern {
        Pattern::IncLtReg { bound, .. } => count_up(entry.regs[bound as usize].max)?,
        Pattern::IncLtImm { bound_val, .. } => count_up(bound_val)?,
        Pattern::DecNeZero { .. } => {
            if step != -1 || init.min == 0 || init.max == u64::MAX {
                return Err(err);
            }
            init.max
        }
    };

    Ok(ProvedLoop {
        header,
        tail,
        induction_reg: idx_reg,
        step,
        max_iters,
    })
}

/// Successors of one instruction with the state that flows along each edge.
#[cfg(any(feature = "std", test))]
fn flow(
    st: &AbsState,
    inst: Instruction,
    succs: [Option<usize>; 2],
    layout: &RegionLayout,
) -> [Option<(usize, AbsState)>; 2] {
    match inst {
        Instruction::JccRel32 { cond, .. } => {
            let (taken, fall) = refine_jcc(st, cond);
            [succs[0].zip(taken), succs[1].zip(fall)].map(|edge| {
                edge.map(|(dst, mut next)| {
                    next.spec_fence_required = true;
                    (dst, next)
                })
            })
        }
        // `succs` is empty for VMCALL, HLT, and RET: they leave the payload.
        _ => [succs[0].map(|dst| (dst, step_abstract(st, inst, layout))), None],
    }
}

#[cfg(any(feature = "std", test))]
fn run_abstract_fixpoint(
    slots: &[DecodedSlot],
    succs: &[[Option<usize>; 2]],
    entry_idx: usize,
    config: &VerifyConfig,
    layout: &RegionLayout,
    states: &mut [Option<AbsState>],
) -> Result<(), VerifyError> {
    let n = slots.len();
    let mut visits = std::vec![0u32; n];
    let mut in_queue = std::vec![false; n];
    let mut queue = VecDeque::new();

    states[entry_idx] = Some(AbsState::entry(config.secret_input_regs));
    queue.push_back(entry_idx);
    in_queue[entry_idx] = true;

    let max_pops = (n as u64).saturating_mul(256).saturating_add(1024);
    let mut pops = 0u64;

    while let Some(u) = queue.pop_front() {
        in_queue[u] = false;
        pops += 1;
        if pops > max_pops {
            return Err(VerifyError::FixpointDidNotConverge);
        }
        visits[u] = visits[u].saturating_add(1);

        let Some(st) = states[u] else {
            continue;
        };
        for (dst, next_st) in flow(&st, slots[u].inst, succs[u], layout).into_iter().flatten() {
            let changed = match states[dst] {
                None => {
                    states[dst] = Some(next_st);
                    true
                }
                Some(prev) => {
                    let merged = if visits[dst] > 32 {
                        prev.widen(&next_st)
                    } else {
                        prev.join(&next_st)
                    };
                    if merged != prev {
                        states[dst] = Some(merged);
                        true
                    } else {
                        false
                    }
                }
            };
            if changed && !in_queue[dst] {
                queue.push_back(dst);
                in_queue[dst] = true;
            }
        }
    }
    Ok(())
}

#[cfg(any(feature = "std", test))]
fn add_u64_abs(v: AbsVal, k: u64, layout: &RegionLayout) -> AbsVal {
    if let Some(c) = v.is_const() {
        let res = c.wrapping_add(k);
        let prov = if v.prov == Provenance::Scalar {
            layout.tag_const_prov(res)
        } else {
            v.prov
        };
        return AbsVal::const_u64(res, prov, v.secret);
    }
    match v.max.checked_add(k) {
        Some(hi) => AbsVal::range(v.min + k, hi, v.prov, v.secret),
        None => AbsVal::top(v.secret),
    }
}

/// First and last address an access may touch, or the whole address space if one can wrap.
#[cfg(any(feature = "std", test))]
fn touched_range(base: AbsVal, disp: i32, width: u64) -> (u64, u64) {
    let lo = base.min.checked_add_signed(disp as i64);
    let last = base
        .max
        .checked_add_signed(disp as i64)
        .and_then(|hi| hi.checked_add(width - 1));
    lo.zip(last).unwrap_or((0, u64::MAX))
}

#[cfg(any(feature = "std", test))]
fn loads_secret(st: &AbsState, base: u8, disp: i32, width: u64) -> bool {
    let (lo, last) = touched_range(st.regs[base as usize], disp, width);
    st.secret_mem.is_some_and(|(a, b)| lo <= b && a <= last)
}

/// Effect of a store on the staged DMA descriptor, the secret memory range, and the fence.
#[cfg(any(feature = "std", test))]
fn step_store(next: &mut AbsState, base: u8, disp: i32, src: u8, width: u64, layout: &RegionLayout) {
    let (lo, last) = touched_range(next.regs[base as usize], disp, width);
    let val = next.regs[src as usize];
    for (field, staged) in [
        (layout.vtd_dma_base.saturating_add(0x10), &mut next.staged_dma_gpa),
        (layout.vtd_dma_base.saturating_add(0x18), &mut next.staged_dma_len),
    ] {
        if width == 8 && lo == field && last == field.saturating_add(7) {
            *staged = Some(val);
        } else if lo <= field.saturating_add(7) && last >= field {
            *staged = None;
        }
    }
    if val.secret {
        let (a, b) = next.secret_mem.unwrap_or((lo, last));
        next.secret_mem = Some((a.min(lo), b.max(last)));
    }
    next.mfence_armed = false;
}

#[cfg(any(feature = "std", test))]
fn step_abstract(st: &AbsState, inst: Instruction, layout: &RegionLayout) -> AbsState {
    let mut next = *st;
    match inst {
        Instruction::MovReg { dst, src } => {
            next.set_reg(dst, st.regs[src as usize]);
        }
        Instruction::MovImm64 { dst, imm } => {
            next.set_reg(dst, AbsVal::const_u64(imm, layout.tag_const_prov(imm), false));
        }
        Instruction::MovImm32 { dst, imm } => {
            let v = (imm as i64) as u64;
            next.set_reg(dst, AbsVal::const_u64(v, layout.tag_const_prov(v), false));
        }
        Instruction::Cmov { dst, src, .. } => {
            let mut merged = st.regs[dst as usize].join(st.regs[src as usize]);
            merged.secret = merged.secret || st.flags_secret;
            next.set_reg(dst, merged);
        }
        Instruction::AddReg { dst, src } => {
            let a = st.regs[dst as usize];
            let b = st.regs[src as usize];
            let sec = a.secret || b.secret;
            let prov = a.prov.combine_add(b.prov);
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                let sum = ca.wrapping_add(cb);
                AbsVal::const_u64(
                    sum,
                    if prov == Provenance::Scalar {
                        layout.tag_const_prov(sum)
                    } else {
                        prov
                    },
                    sec,
                )
            } else if let (Some(lo), Some(hi)) = (a.min.checked_add(b.min), a.max.checked_add(b.max))
            {
                AbsVal::range(lo, hi, prov, sec)
            } else {
                AbsVal::top(sec)
            };
            next.set_alu(dst, res);
        }
        Instruction::AddImm { dst, imm } => {
            let a = st.regs[dst as usize];
            let res = if imm >= 0 {
                add_u64_abs(a, imm as u64, layout)
            } else {
                AbsVal::top(a.secret)
            };
            next.set_alu(dst, res);
        }
        Instruction::SubReg { dst, src } => {
            let a = st.regs[dst as usize];
            let b = st.regs[src as usize];
            let sec = a.secret || b.secret;
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                AbsVal::const_u64(ca.wrapping_sub(cb), Provenance::Scalar, sec)
            } else if a.min >= b.max {
                AbsVal::range(a.min - b.max, a.max - b.min, a.prov, sec)
            } else {
                AbsVal::top(sec)
            };
            next.set_alu(dst, res);
        }
        Instruction::SubImm { dst, imm } => {
            let a = st.regs[dst as usize];
            let d = (imm as i64) as u64;
            let res = if let Some(c) = a.is_const() {
                AbsVal::const_u64(c.wrapping_sub(d), a.prov, a.secret)
            } else if imm >= 0 && a.min >= (imm as u64) {
                AbsVal::range(a.min - (imm as u64), a.max - (imm as u64), a.prov, a.secret)
            } else {
                AbsVal::top(a.secret)
            };
            next.set_alu(dst, res);
        }
        Instruction::XorReg { dst, src } => {
            if dst == src {
                next.set_alu(dst, AbsVal::const_u64(0, Provenance::Scalar, false));
            } else {
                let a = st.regs[dst as usize];
                let b = st.regs[src as usize];
                let sec = a.secret || b.secret;
                if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                    next.set_alu(dst, AbsVal::const_u64(ca ^ cb, Provenance::Scalar, sec));
                } else {
                    next.set_alu(dst, AbsVal::top(sec));
                }
            }
        }
        Instruction::XorImm { dst, imm } => {
            let a = st.regs[dst as usize];
            if let Some(ca) = a.is_const() {
                next.set_alu(
                    dst,
                    AbsVal::const_u64(ca ^ ((imm as i64) as u64), Provenance::Scalar, a.secret),
                );
            } else {
                next.set_alu(dst, AbsVal::top(a.secret));
            }
        }
        Instruction::AndReg { dst, src } => {
            let a = st.regs[dst as usize];
            let b = st.regs[src as usize];
            let sec = a.secret || b.secret;
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                AbsVal::const_u64(ca & cb, Provenance::Scalar, sec)
            } else {
                AbsVal {
                    min: a.known_one & b.known_one,
                    max: a.max.min(b.max),
                    known_zero: a.known_zero | b.known_zero,
                    known_one: a.known_one & b.known_one,
                    prov: Provenance::Scalar,
                    secret: sec,
                }
                .normalize()
            };
            next.set_alu(dst, res);
        }
        Instruction::AndImm { dst, imm } => {
            let a = st.regs[dst as usize];
            let mask = (imm as i64) as u64;
            let res = if let Some(ca) = a.is_const() {
                AbsVal::const_u64(ca & mask, Provenance::Scalar, a.secret)
            } else {
                AbsVal {
                    min: a.known_one & mask,
                    max: a.max.min(mask),
                    known_zero: a.known_zero | !mask,
                    known_one: a.known_one & mask,
                    prov: Provenance::Scalar,
                    secret: a.secret,
                }
                .normalize()
            };
            next.set_alu(dst, res);
        }
        Instruction::OrReg { dst, src } => {
            let a = st.regs[dst as usize];
            let b = st.regs[src as usize];
            let sec = a.secret || b.secret;
            if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                next.set_alu(dst, AbsVal::const_u64(ca | cb, Provenance::Scalar, sec));
            } else {
                next.set_alu(dst, AbsVal::top(sec));
            }
        }
        Instruction::ShlImm { dst, shift } => {
            let a = st.regs[dst as usize];
            let s = (shift & 63) as u32;
            let res = if let Some(ca) = a.is_const() {
                AbsVal::const_u64(ca << s, Provenance::Scalar, a.secret)
            } else if s == 0 {
                a
            } else if a.max <= (u64::MAX >> s) {
                AbsVal::range(a.min << s, a.max << s, Provenance::Scalar, a.secret)
            } else {
                AbsVal::top(a.secret)
            };
            next.set_alu(dst, res);
            // A shift by 0 leaves the flags as they were.
            next.flags_secret |= s == 0 && st.flags_secret;
        }
        Instruction::ShrImm { dst, shift } => {
            let a = st.regs[dst as usize];
            let s = (shift & 63) as u32;
            next.set_alu(
                dst,
                AbsVal::range(a.min >> s, a.max >> s, Provenance::Scalar, a.secret),
            );
            // A shift by 0 leaves the flags as they were.
            next.flags_secret |= s == 0 && st.flags_secret;
        }
        Instruction::CmpReg { lhs, rhs } => {
            next.flags_secret = st.regs[lhs as usize].secret || st.regs[rhs as usize].secret;
            next.last_cmp = CmpTrack::RegReg { lhs, rhs };
        }
        Instruction::CmpImm { lhs, imm } => {
            next.flags_secret = st.regs[lhs as usize].secret;
            next.last_cmp = CmpTrack::RegImm {
                lhs,
                imm: (imm as i64) as u64,
            };
        }
        Instruction::Load8 { dst, base, disp } => {
            let secret = loads_secret(st, base, disp, 1);
            next.set_reg(dst, AbsVal::range(0, 0xFF, Provenance::Scalar, secret));
            next.spec_fence_required = true;
        }
        Instruction::Load32 { dst, base, disp } => {
            let secret = loads_secret(st, base, disp, 4);
            next.set_reg(dst, AbsVal::range(0, 0xFFFF_FFFF, Provenance::Scalar, secret));
            next.spec_fence_required = true;
        }
        Instruction::Load64 { dst, base, disp } => {
            next.set_reg(dst, AbsVal::top(loads_secret(st, base, disp, 8)));
            next.spec_fence_required = true;
        }
        Instruction::Store8 { base, disp, src } => step_store(&mut next, base, disp, src, 1, layout),
        Instruction::Store32 { base, disp, src } => step_store(&mut next, base, disp, src, 4, layout),
        Instruction::Store64 { base, disp, src } => step_store(&mut next, base, disp, src, 8, layout),
        Instruction::Lfence => {
            next.spec_fence_required = false;
        }
        Instruction::Mfence => {
            next.spec_fence_required = false;
            next.mfence_armed = true;
        }
        Instruction::Nop | Instruction::JmpRel32 { .. } => {}
        _ => {}
    }
    next
}

/// States after a taken and after a fallen-through `jb` or `jae`; `None` if that side cannot happen.
#[cfg(any(feature = "std", test))]
fn refine_jcc(st: &AbsState, cond: Cond) -> (Option<AbsState>, Option<AbsState>) {
    let (lhs, lo, hi) = match st.last_cmp {
        CmpTrack::RegImm { lhs, imm, .. } => (lhs, imm, imm),
        CmpTrack::RegReg { lhs, rhs, .. } => {
            let b = st.regs[rhs as usize];
            (lhs, b.min, b.max)
        }
        CmpTrack::None => return (Some(*st), Some(*st)),
    };
    let a = st.regs[lhs as usize];
    let narrowed = |min: u64, max: u64| {
        let mut s = *st;
        s.regs[lhs as usize] = AbsVal::range(min, max, a.prov, a.secret);
        s
    };
    let below = (hi != 0 && a.min < hi).then(|| narrowed(a.min, a.max.min(hi - 1)));
    let not_below = (a.max >= lo).then(|| narrowed(a.min.max(lo), a.max));
    match cond {
        Cond::B => (below, not_below),
        Cond::Ae => (not_below, below),
        _ => (Some(*st), Some(*st)),
    }
}

/// [`verify_mem_op`], after the check that no speculation window is open.
#[cfg(any(feature = "std", test))]
#[allow(clippy::too_many_arguments)]
fn checked_mem_op(
    pc: u64,
    st: &AbsState,
    base: u8,
    disp: i32,
    width: u64,
    kind: MemAccessKind,
    layout: &RegionLayout,
    config: &VerifyConfig,
) -> Result<MemoryObligation, VerifyError> {
    if config.enforce_lfence && st.spec_fence_required {
        return Err(VerifyError::MissingSpeculationBarrier { pc });
    }
    verify_mem_op(pc, st, base, disp, width, kind, layout)
}

#[cfg(any(feature = "std", test))]
fn verify_mem_op(
    pc: u64,
    st: &AbsState,
    base: u8,
    disp: i32,
    width: u64,
    kind: MemAccessKind,
    layout: &RegionLayout,
) -> Result<MemoryObligation, VerifyError> {
    let b = st.regs[base as usize];
    if b.secret {
        return Err(VerifyError::SecretDependentMemoryAccess { pc });
    }
    let (ea_min, ea_max) = if disp >= 0 {
        let d = disp as u64;
        let lo = b.min.checked_add(d).ok_or(VerifyError::AddressOverflow { pc })?;
        let hi = b.max.checked_add(d).ok_or(VerifyError::AddressOverflow { pc })?;
        (lo, hi)
    } else {
        let d = disp.unsigned_abs() as u64;
        let lo = b.min.checked_sub(d).ok_or(VerifyError::AddressOverflow { pc })?;
        let hi = b.max.checked_sub(d).ok_or(VerifyError::AddressOverflow { pc })?;
        (lo, hi)
    };
    let region = layout.check_access(pc, ea_min, ea_max, width, kind)?;
    Ok(MemoryObligation {
        pc,
        kind,
        width_bytes: width,
        addr_min: ea_min,
        addr_max: ea_max,
        provenance: b.prov,
        region,
    })
}

#[cfg(any(feature = "std", test))]
fn compute_wcet(
    succs: &[[Option<usize>; 2]],
    back_edges: &[(usize, usize)],
    proved_loops: &[ProvedLoop],
    entry: usize,
    states: &[Option<AbsState>],
) -> u64 {
    let n = succs.len();
    let mut weight = std::vec![1u64; n];
    for lp in proved_loops {
        for w in &mut weight[lp.header..=lp.tail] {
            *w = w.saturating_mul(lp.max_iters);
        }
    }
    let mut memo: Vec<Option<u64>> = std::vec![None; n];
    fn longest(
        u: usize,
        succs: &[[Option<usize>; 2]],
        back_edges: &[(usize, usize)],
        weight: &[u64],
        states: &[Option<AbsState>],
        memo: &mut [Option<u64>],
    ) -> u64 {
        if let Some(v) = memo[u] {
            return v;
        }
        let mut best_next = 0u64;
        for v in succs[u].into_iter().flatten() {
            if back_edges.contains(&(u, v)) || states[v].is_none() {
                continue;
            }
            best_next = best_next.max(longest(v, succs, back_edges, weight, states, memo));
        }
        let ans = weight[u].saturating_add(best_next);
        memo[u] = Some(ans);
        ans
    }
    longest(entry, succs, back_edges, &weight, states, &mut memo)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::encode;
    use crate::decode::reg::*;
    use crate::exec::{HaltReason, RunOutcome, X86_64Emulator};
    use crate::kernel::{
        GUEST_ARENA_BASE, UART_MMIO_BASE, assemble_x86_64_text,
        verified_x86_64_dma_vmx_kernel_spec,
    };
    use Instruction::*;
    use std::vec;
    use vm_pcbm_format::{PcbmSpec, encode_pcbm};

    const EXIT: [Instruction; 2] = [MovImm32 { dst: RAX, imm: 93 }, Vmcall];

    /// Jump and branch whose `rel` is first the index of the target instruction; [`text`]
    /// turns it into the byte distance.
    fn jmp(target: usize) -> Instruction {
        JmpRel32 { rel: target as i32 }
    }
    fn jcc(cond: Cond, target: usize) -> Instruction {
        JccRel32 { cond, rel: target as i32 }
    }

    fn text(prog: &[Instruction]) -> Vec<u8> {
        let mut offsets = vec![0i32];
        for &inst in prog {
            offsets.push(offsets[offsets.len() - 1] + encode(inst).unwrap().len as i32);
        }
        let mut out = prog.to_vec();
        for (i, inst) in out.iter_mut().enumerate() {
            if let JmpRel32 { rel } | JccRel32 { rel, .. } = inst {
                *rel = offsets[*rel as usize] - offsets[i + 1];
            }
        }
        assemble_x86_64_text(&out)
    }

    type Full = Result<u64, VerifyError>;
    type Stage0 = Result<(u32, u32, usize), Stage0VcgError>;

    fn check(spec: &PcbmSpec, text: &[u8]) -> (Full, Stage0) {
        let blob = encode_pcbm(spec, text, &[]).unwrap();
        let bundle = PcbmBundle::parse(&blob).unwrap();
        let config = VerifyConfig::default();
        (
            verify_bundle(&bundle, &config).map(|r| r.proved_wcet_cycles),
            verify_bundle_no_std(&bundle, &config),
        )
    }

    fn check_prog(prog: &[Instruction]) -> (Full, Stage0) {
        check(&verified_x86_64_dma_vmx_kernel_spec(), &text(prog))
    }

    fn run(text: &[u8], secret: u64, public: u64) -> RunOutcome {
        X86_64Emulator::new().run_guest_payload(text, 0, secret, public, 4096)
    }

    #[test]
    fn entry_offset_is_where_the_checks_start() {
        let mut spec = verified_x86_64_dma_vmx_kernel_spec();
        let prog = [
            MovImm64 { dst: R10, imm: GUEST_ARENA_BASE },
            Nop,
            Nop,
            Store8 { base: R10, disp: 0, src: RAX },
            EXIT[0],
            EXIT[1],
        ];
        let text = text(&prog);
        assert!(matches!(check(&spec, &text), (Ok(_), Ok(_))));
        // Inside the 10-byte MOV.
        spec.entry_offset = 4;
        assert!(matches!(
            check(&spec, &text),
            (
                Err(VerifyError::InvalidBranchBoundary { .. }),
                Err(Stage0VcgError::InvalidControlFlowTarget { .. })
            )
        ));
        // After the MOV that sets the store address.
        spec.entry_offset = 12;
        assert!(matches!(
            check(&spec, &text),
            (Err(_), Err(Stage0VcgError::UnauthorizedMemoryWindow { .. }))
        ));
    }

    #[test]
    fn skipped_code_does_not_set_the_state() {
        let prog = [
            jmp(2),
            MovImm64 { dst: R10, imm: GUEST_ARENA_BASE },
            Store8 { base: R10, disp: 0, src: RAX },
            EXIT[0],
            EXIT[1],
        ];
        assert!(matches!(
            check_prog(&prog),
            (Err(_), Err(Stage0VcgError::UnauthorizedMemoryWindow { .. }))
        ));
    }

    #[test]
    fn branch_on_flags_from_a_secret_is_rejected() {
        let and = AndImm { dst: RDI, imm: 1 };
        let cmp = CmpImm { lhs: RDI, imm: 5 };
        let clear = MovImm32 { dst: RDI, imm: 0 };
        for prelude in [
            vec![and],
            vec![cmp, clear],
            vec![ShrImm { dst: RDI, shift: 1 }],
            vec![SubImm { dst: RDI, imm: 5 }, MovImm32 { dst: RCX, imm: 0 }, ShlImm { dst: RCX, shift: 0 }],
        ] {
            let l = prelude.len() + 2;
            let mut prog = prelude;
            prog.extend([jcc(Cond::E, l), Nop, EXIT[0], EXIT[1]]);
            let got = check_prog(&prog);
            assert!(
                matches!(
                    got,
                    (
                        Err(VerifyError::SecretDependentBranch { .. }),
                        Err(Stage0VcgError::SecretDependentBranch { .. })
                    )
                ),
                "{prog:?}: {got:?}"
            );
        }
        // Flags of a public result are public again.
        let prog = [and, AndImm { dst: RSI, imm: 1 }, jcc(Cond::E, 4), Nop, EXIT[0], EXIT[1]];
        assert!(matches!(check_prog(&prog), (Ok(_), Ok(_))));
    }

    #[test]
    fn a_secret_stays_secret_through_memory() {
        let prog = |load_disp| {
            [
                MovImm64 { dst: R10, imm: GUEST_ARENA_BASE },
                Store64 { base: R10, disp: 0, src: RDI },
                Load64 { dst: RAX, base: R10, disp: load_disp },
                Lfence,
                CmpImm { lhs: RAX, imm: 0 },
                jcc(Cond::E, 7),
                Nop,
                EXIT[0],
                EXIT[1],
            ]
        };
        for disp in [0, 7] {
            assert!(matches!(
                check_prog(&prog(disp)),
                (
                    Err(VerifyError::SecretDependentBranch { .. }),
                    Err(Stage0VcgError::SecretDependentBranch { .. })
                )
            ));
        }
        assert!(matches!(check_prog(&prog(8)), (Ok(_), Ok(_))));
    }

    #[test]
    fn loops_without_a_real_bound_are_rejected() {
        let cmp = |lhs, imm| CmpImm { lhs, imm };
        let mov = |dst, imm| MovImm32 { dst, imm };
        let add = |dst, imm| AddImm { dst, imm };
        let sub = |dst, imm| SubImm { dst, imm };
        // The body sets the counter back.
        let reset = vec![mov(RCX, 0), mov(RCX, 0), add(RCX, 1), cmp(RCX, 11), jcc(Cond::B, 1)];
        // The inner loop counts the counter of the outer loop.
        let shared = vec![
            mov(RCX, 0),
            mov(RBX, 0),
            sub(RCX, 0),
            add(RBX, 1),
            cmp(RBX, 3),
            jcc(Cond::B, 2),
            mov(RCX, 0),
            add(RCX, 1),
            cmp(RCX, 2),
            jcc(Cond::B, 1),
        ];
        // The path through 7 -> 5 skips the counter update at 2.
        let detour = vec![
            mov(RCX, 0),
            Nop,
            add(RCX, 1),
            cmp(RSI, 0),
            jcc(Cond::E, 9),
            cmp(RCX, 4),
            jcc(Cond::B, 1),
            EXIT[0],
            EXIT[1],
            Nop,
            jmp(5),
        ];
        // Inner countdown that starts its second round at 0.
        let nested = vec![
            mov(RCX, 0),
            mov(RBX, 3),
            sub(RBX, 1),
            cmp(RBX, 0),
            jcc(Cond::Ne, 2),
            mov(RBX, 0),
            add(RCX, 1),
            cmp(RCX, 2),
            jcc(Cond::B, 2),
        ];
        for mut prog in [reset, shared, detour, nested] {
            prog.extend(EXIT);
            let got = check_prog(&prog);
            assert!(
                matches!(
                    got,
                    (
                        Err(VerifyError::UnboundedLoop { .. }),
                        Err(Stage0VcgError::UnboundedBackwardBranch { .. })
                    )
                ),
                "{prog:?}: {got:?}"
            );
        }
    }

    #[test]
    fn stage0_loop_checks_every_iteration_of_the_body() {
        let prog = [
            MovImm64 { dst: R10, imm: GUEST_ARENA_BASE },
            MovImm32 { dst: RCX, imm: 0 },
            Lfence,
            Store8 { base: R10, disp: 0, src: RCX },
            AddImm { dst: R10, imm: 0x7000 },
            AddImm { dst: RCX, imm: 1 },
            CmpImm { lhs: RCX, imm: 8 },
            jcc(Cond::B, 2),
            EXIT[0],
            EXIT[1],
        ];
        let (full, stage0) = check_prog(&prog);
        assert!(full.is_err());
        assert!(stage0.is_err());
    }

    #[test]
    fn a_counter_that_wraps_first_is_counted_in_full() {
        let prog = [
            MovImm32 { dst: RCX, imm: -1 },
            AddImm { dst: RCX, imm: 1 },
            CmpImm { lhs: RCX, imm: 11 },
            jcc(Cond::B, 1),
            EXIT[0],
            EXIT[1],
        ];
        let text = text(&prog);
        let cycles = run(&text, 0, 0).cycles;
        assert_eq!(cycles, 39);
        let mut spec = verified_x86_64_dma_vmx_kernel_spec();
        assert_eq!(check(&spec, &text).0, Ok(cycles));
        spec.wcet_cycles = 38;
        assert!(matches!(
            check(&spec, &text),
            (
                Err(VerifyError::WcetExceeded { .. }),
                Err(Stage0VcgError::WcetBudgetExceeded { .. })
            )
        ));
    }

    #[test]
    fn every_store_that_rings_the_doorbell_is_checked() {
        let staged = [
            MovImm64 { dst: R12, imm: VTD_DMA_BASE },
            MovImm64 { dst: R14, imm: VTD_DMA_BASE + 0x100 },
            MovImm32 { dst: R15, imm: 64 },
            Store64 { base: R12, disp: 0x10, src: R14 },
            Store64 { base: R12, disp: 0x18, src: R15 },
        ];
        let ring = |fence, store| {
            [
                fence,
                MovImm64 { dst: RDX, imm: UART_MMIO_BASE },
                MovImm32 { dst: RAX, imm: 1 },
                store,
                EXIT[0],
                EXIT[1],
            ]
        };
        let (base, disp, src) = (RDX, DMA_DOORBELL_OFFSET as i32, RAX);
        for store in [
            Store8 { base, disp, src },
            Store32 { base, disp, src },
            Store64 { base, disp, src },
        ] {
            assert!(matches!(
                check_prog(&ring(Nop, store)),
                (Err(VerifyError::MissingDmaFence { .. }), Err(Stage0VcgError::MissingDmaFence { .. }))
            ));
            assert!(matches!(
                check_prog(&ring(Mfence, store)),
                (Err(VerifyError::VtdDmaOutOfBounds { .. }), Err(Stage0VcgError::VtdDmaOutOfBounds { .. }))
            ));
            let good = [&staged[..], &ring(Mfence, store)].concat();
            assert!(matches!(check_prog(&good), (Ok(_), Ok(_))));
            assert_eq!(run(&text(&good), 0, 0).dma_transfers, 1);
        }
        // Part of the checked descriptor is overwritten before the doorbell.
        let store = Store32 { base, disp, src };
        for overwrite in [
            Store32 { base: R12, disp: 0x10, src: RSI },
            Store8 { base: R12, disp: 0x1F, src: RSI },
            Store64 { base: R12, disp: 0x14, src: RSI },
        ] {
            let bad = [&staged[..], &[overwrite], &ring(Mfence, store)].concat();
            assert!(matches!(
                check_prog(&bad),
                (Err(VerifyError::VtdDmaOutOfBounds { .. }), Err(Stage0VcgError::VtdDmaOutOfBounds { .. }))
            ));
        }
    }

    #[test]
    fn mmio_window_must_not_reach_monitor_ram() {
        let mut spec = verified_x86_64_dma_vmx_kernel_spec();
        spec.mmio_base = STAGE0_VMX_MONITOR_BASE - 0x1000;
        spec.mmio_size = 0x2000;
        let prog = [
            MovImm64 { dst: R10, imm: STAGE0_VMX_MONITOR_BASE - 4 },
            Store64 { base: R10, disp: 0, src: RAX },
            EXIT[0],
            EXIT[1],
        ];
        assert!(matches!(
            check(&spec, &text(&prog)),
            (Err(VerifyError::CodeRegionOverlap), Err(Stage0VcgError::MonitorVaultOverlap { .. }))
        ));
    }

    /// Whatever a checker accepts must end cleanly within its budget, with the same trace
    /// for every secret.
    #[test]
    fn accepted_random_programs_run_as_proved() {
        let mut seed = 0x5EED_0004u64;
        let mut rng = |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed >> 11) % n
        };
        let spec = verified_x86_64_dma_vmx_kernel_spec();
        let budget = spec.wcet_cycles as u64;
        let (mut full_ok, mut stage0_ok) = (0, 0);
        for _ in 0..5_000 {
            const REGS: [u8; 5] = [RCX, RBX, RSI, RDI, R10];
            let n = 4 + rng(9) as usize;
            let mut prog = vec![MovImm64 { dst: R10, imm: GUEST_ARENA_BASE }];
            for _ in 1..n {
                let mut r = || REGS[rng(5) as usize];
                let (dst, src) = (r(), r());
                let imm = [0, 1, 1, 2, 3, 5, -1][rng(7) as usize];
                let target = rng(n as u64 + 1) as usize;
                let cond = [Cond::B, Cond::B, Cond::Ne, Cond::E, Cond::Ae][rng(5) as usize];
                let inst = match rng(20) {
                    0 | 1 => MovImm32 { dst, imm },
                    2 | 3 => AddImm { dst, imm },
                    4 => SubImm { dst, imm },
                    5 => AndImm { dst, imm: 7 },
                    6 => AddReg { dst, src },
                    7 => MovReg { dst, src },
                    8 => ShrImm { dst, shift: imm as u8 & 3 },
                    9 => XorReg { dst, src },
                    10 => Cmov { cond, dst, src },
                    11 => Load8 { dst, base: R10, disp: imm.max(0) },
                    12 => Store8 { base: R10, disp: imm.max(0), src },
                    13 => jmp(target),
                    14 => jcc(cond, target),
                    15 | 16 => {
                        prog.push(CmpImm { lhs: dst, imm: imm.max(0) });
                        jcc(cond, target.min(prog.len()))
                    }
                    17 => CmpReg { lhs: dst, rhs: src },
                    _ => Lfence,
                };
                prog.push(inst);
            }
            prog.extend(EXIT);
            let text = text(&prog);
            let (full, stage0) = check(&spec, &text);
            full_ok += full.is_ok() as u32;
            stage0_ok += stage0.is_ok() as u32;
            let Some(limit) = full.ok().into_iter().chain(stage0.ok().map(|_| budget)).min() else {
                continue;
            };
            for public in [0, 1, 2, 3, 5, u64::MAX] {
                let outs = [0, 1, 6, u64::MAX].map(|secret| run(&text, secret, public));
                for out in &outs {
                    assert!(
                        matches!(out.halt, HaltReason::VmcallExit { syscall_id: 93, .. }) && out.cycles <= limit,
                        "{prog:?} {out:?} limit {limit}"
                    );
                    assert_eq!(out.ct_trace_digest, outs[0].ct_trace_digest, "{prog:?}");
                }
            }
        }
        assert!(full_ok > 0 && stage0_ok > 0);
    }
}
