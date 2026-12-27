#![forbid(unsafe_code)]

//! Static ARMv8-A (`A64`) machine-code verifier & 64-bit abstract-interval / provenance lifter.
//!
//! Directly inspects raw 32-bit A64 instruction words inside a `.pcbm` bundle's `.text`
//! section without trusting any source code or compiler:
//! 1. Strict EL0 instruction whitelist & W^X Control-Flow Integrity (CFI).
//! 2. Total bounded execution (exact CFG cycle detection, optional zero-backward-branch
//!    mode, induction-variable ranking witnesses, and static WCET cycle proof).
//! 3. Path-sensitive 64-bit unsigned interval + known-bits + pointer-provenance abstract
//!    interpretation proving every Load/Store lands strictly inside authorized Stage-2
//!    Arena / PL011 MMIO windows and never touches Stage-0 EL2 Monitor RAM.
//! 4. Valid authorized `SVC` / `HVC` / `HLT` termination verification.
//!
//! Core types and [`verify_bundle_no_std`] compile in `#![no_std]` with zero heap.

#[cfg(any(feature = "std", test))]
extern crate std;

use core::fmt;

#[cfg(any(feature = "std", test))]
use std::collections::VecDeque;
#[cfg(any(feature = "std", test))]
use std::vec::Vec;

#[cfg(any(feature = "std", test))]
use vm_pcbm_format::{CAP_FB_MMIO, CAP_UART_MMIO};
use vm_pcbm_format::{ISA_AARCH64, PcbmBundle};

#[cfg(any(feature = "std", test))]
use crate::decode::{Cond, reg};
use crate::decode::{Instruction, decode};
use crate::kernel::{
    EL0_CODE_BASE, PCBM_SVC_EXIT_SYSCALL, STAGE0_EL2_MONITOR_BASE, STAGE0_EL2_MONITOR_SIZE,
};
use crate::stage0_vcg::{
    STAGE0_VCG_PACKED_CNF_LEN, Stage0VcgError, emit_aarch64_stage0_vcg_packed_cnf,
};

/// Verification policy configuration for [`verify_bundle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyConfig {
    /// Physical/IPA load address where `.text` will be mapped in EL0 (`R|X`, W^X locked).
    pub code_base: u64,
    /// Stage-0 EL2 Monitor RAM base address (strictly forbidden to EL0/EL1 workloads).
    pub monitor_base: u64,
    /// Stage-0 EL2 Monitor RAM size in bytes.
    pub monitor_size: u64,
    /// Authorized exit syscall constant in `x8` (`Some(93)` by default).
    /// Set to `None` to reject every `SVC` instruction unconditionally.
    pub exit_svc_id: Option<u64>,
    /// Allow clean EL1-to-EL2 termination via `HVC #0` with `x8 == exit_svc_id`.
    pub allow_hvc_exit: bool,
    /// Allow clean static halt termination via `HLT #0` with `x8 == exit_svc_id`.
    pub allow_hlt_exit: bool,
    /// Allow returning to caller via `RET x30` when entry `LR` is unmodified.
    pub allow_entry_return: bool,
    /// Reject ALL backward branches unconditionally (strict acyclic DAG mode).
    pub forbid_backward_branches: bool,
}

impl Default for VerifyConfig {
    fn default() -> Self {
        Self {
            code_base: EL0_CODE_BASE,
            monitor_base: STAGE0_EL2_MONITOR_BASE,
            monitor_size: STAGE0_EL2_MONITOR_SIZE,
            exit_svc_id: Some(PCBM_SVC_EXIT_SYSCALL),
            allow_hvc_exit: false,
            allow_hlt_exit: false,
            allow_entry_return: false,
            forbid_backward_branches: false,
        }
    }
}

/// Abstract pointer provenance tag tracked through base+offset arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provenance {
    Scalar,
    Arena,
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
/// and pointer provenance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbsVal {
    pub min: u64,
    pub max: u64,
    pub known_zero: u64,
    pub known_one: u64,
    pub prov: Provenance,
}

impl AbsVal {
    pub const fn top() -> Self {
        Self {
            min: 0,
            max: u64::MAX,
            known_zero: 0,
            known_one: 0,
            prov: Provenance::Scalar,
        }
    }

    pub const fn const_u64(v: u64, prov: Provenance) -> Self {
        Self {
            min: v,
            max: v,
            known_zero: !v,
            known_one: v,
            prov,
        }
    }

    pub const fn range(min: u64, max: u64, prov: Provenance) -> Self {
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
}

/// Authorized physical capability region proved for a memory instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthorizedRegion {
    Arena,
    Mmio,
    CodeReadOnly,
}

/// Structured memory safety proof obligation emitted for every reachable Load/Store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryObligation {
    pub pc: u64,
    pub kind: MemAccessKind,
    pub width_bytes: u8,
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
    IllegalInstruction { pc: u64, word: u32 },
    PrivilegedInstruction { pc: u64, word: u32 },
    UnauthorizedExit { pc: u64 },
    OutOfBoundsControlFlow { pc: u64, target: i128 },
    UnalignedControlFlow { pc: u64, target: i128 },
    UnprovedIndirectJump { pc: u64, rn: u8 },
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
            Self::WrongIsa(id) => write!(f, "expected AArch64 ISA ({ISA_AARCH64}), got {id}"),
            Self::AddressOverflow { pc } => {
                write!(f, "64-bit effective address overflow at PC 0x{pc:08x}")
            }
            Self::CodeRegionOverlap => {
                write!(f, "code, EL2 Monitor, Arena, or MMIO windows overlap")
            }
            Self::IllegalInstruction { pc, word } => {
                write!(f, "illegal A64 word 0x{word:08x} at PC 0x{pc:08x}")
            }
            Self::PrivilegedInstruction { pc, word } => {
                write!(f, "forbidden privileged/EL2 instruction 0x{word:08x} at PC 0x{pc:08x}")
            }
            Self::UnauthorizedExit { pc } => {
                write!(f, "unauthorized SVC/HVC/HLT exit at PC 0x{pc:08x}")
            }
            Self::OutOfBoundsControlFlow { pc, target } => {
                write!(f, "branch at PC 0x{pc:08x} escapes code section (target 0x{target:x})")
            }
            Self::UnalignedControlFlow { pc, target } => {
                write!(f, "unaligned branch target 0x{target:x} at PC 0x{pc:08x}")
            }
            Self::UnprovedIndirectJump { pc, rn } => {
                write!(f, "unproved indirect BR/RET x{rn} at PC 0x{pc:08x}")
            }
            Self::FallthroughPastCodeEnd { pc } => {
                write!(f, "reachable fallthrough past end of .text at PC 0x{pc:08x}")
            }
            Self::UnboundedLoop { back_edge_pc, target_pc } => write!(
                f,
                "unbounded loop back-edge 0x{back_edge_pc:08x} -> 0x{target_pc:08x} lacks proved ranking witness"
            ),
            Self::WcetExceeded { proved, budget } => {
                write!(f, "proved WCET ({proved} cycles) exceeds header budget ({budget} cycles)")
            }
            Self::MonitorVaultViolation { pc, addr_min, addr_max } => write!(
                f,
                "Stage-0 EL2 Monitor RAM vault violation at PC 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::ArenaOutOfBounds { pc, addr_min, addr_max, arena_end } => write!(
                f,
                "Stage-2 Arena out-of-bounds access at PC 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}] exceeds 0x{arena_end:x}"
            ),
            Self::UnauthorizedMmio { pc, addr_min, addr_max } => write!(
                f,
                "unauthorized MMIO access at PC 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::WxViolation { pc, addr_min, addr_max } => write!(
                f,
                "W^X violation (write to executable code) at PC 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::UnauthorizedMemoryAccess { pc, addr_min, addr_max } => write!(
                f,
                "unproved memory access at PC 0x{pc:08x}: [0x{addr_min:x}, 0x{addr_max:x}]"
            ),
            Self::FixpointDidNotConverge => {
                write!(f, "abstract interpretation fixpoint failed to converge within bound")
            }
            Self::OracleRefuted { pc } => {
                write!(f, "SMT refutation oracle rejected obligation at PC 0x{pc:08x}")
            }
        }
    }
}

impl core::error::Error for VerifyError {}

/// Zero-heap `#![no_std]` fast-path verification delegating to the Stage-0 EL2 VCG.
///
/// The VCG knows one fixed policy: exit ID [`PCBM_SVC_EXIT_SYSCALL`], no `HVC` and no `RET`. A
/// stricter `config` is checked here; one that allows more than the VCG gets the VCG's answer.
pub fn verify_bundle_no_std(
    bundle: &PcbmBundle<'_>,
    config: &VerifyConfig,
) -> Result<(u32, u32, usize), Stage0VcgError> {
    let exit_id_allowed = config.exit_svc_id == Some(PCBM_SVC_EXIT_SYSCALL);
    for (i, w) in bundle.text.chunks_exact(4).enumerate() {
        let pc = config.code_base.wrapping_add((i as u64) * 4);
        match decode(u32::from_le_bytes([w[0], w[1], w[2], w[3]])) {
            Ok(Instruction::Svc { .. }) if !exit_id_allowed => {
                return Err(Stage0VcgError::UnauthorizedExit { pc });
            }
            Ok(Instruction::Hlt { .. }) if !exit_id_allowed || !config.allow_hlt_exit => {
                return Err(Stage0VcgError::UnauthorizedExit { pc });
            }
            Ok(
                Instruction::B { imm26: disp }
                | Instruction::Bl { imm26: disp }
                | Instruction::BCond { imm19: disp, .. }
                | Instruction::Cbz { imm19: disp, .. }
                | Instruction::Cbnz { imm19: disp, .. },
            ) if config.forbid_backward_branches && disp <= 0 => {
                return Err(Stage0VcgError::UnboundedBackwardBranch { pc });
            }
            _ => {}
        }
    }
    let mut cnf = [0u8; STAGE0_VCG_PACKED_CNF_LEN];
    emit_aarch64_stage0_vcg_packed_cnf(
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
    /// `reg` holds the difference that set the flags: only `Z` says something about it.
    Diff { reg: u8 },
}

#[cfg(any(feature = "std", test))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AbsState {
    /// `x0..x30`, then `SP` in slot 31. `XZR` has no slot.
    regs: [AbsVal; 32],
    lr_valid: bool,
    last_cmp: CmpTrack,
}

#[cfg(any(feature = "std", test))]
impl AbsState {
    fn entry(allow_entry_return: bool) -> Self {
        Self {
            regs: [AbsVal::top(); 32],
            lr_valid: allow_entry_return,
            last_cmp: CmpTrack::None,
        }
    }

    fn reg(&self, r: u8) -> AbsVal {
        if r == reg::XZR {
            AbsVal::const_u64(0, Provenance::Scalar)
        } else {
            self.regs[(r & 0x1F) as usize]
        }
    }

    /// Like `reg`, for an operand slot in which 31 means `SP`.
    fn reg_sp(&self, r: u8) -> AbsVal {
        self.regs[(r & 0x1F) as usize]
    }

    /// Like `set_reg`, for a destination slot in which 31 means `SP`.
    fn set_reg_sp(&mut self, r: u8, val: AbsVal) {
        if r == reg::SP {
            self.regs[reg::SP as usize] = val.normalize();
        } else {
            self.set_reg(r, val);
        }
    }

    fn set_reg(&mut self, r: u8, val: AbsVal) {
        let idx = (r & 0x1F) as usize;
        if idx != reg::XZR as usize {
            self.regs[idx] = val.normalize();
            if idx == reg::LR as usize {
                self.lr_valid = false;
            }
            match self.last_cmp {
                CmpTrack::RegImm { lhs, .. } | CmpTrack::Diff { reg: lhs } if lhs == r => {
                    self.last_cmp = CmpTrack::None;
                }
                CmpTrack::RegReg { lhs, rhs } if lhs == r || rhs == r => {
                    self.last_cmp = CmpTrack::None;
                }
                _ => {}
            }
        }
    }

    fn join(&self, other: &Self) -> Self {
        let mut out = *self;
        for i in 0..32 {
            out.regs[i] = self.regs[i].join(other.regs[i]);
        }
        out.lr_valid = self.lr_valid && other.lr_valid;
        out.last_cmp = if self.last_cmp == other.last_cmp {
            self.last_cmp
        } else {
            CmpTrack::None
        };
        out
    }

    fn widen(&self, new: &Self) -> Self {
        let mut out = *self;
        for i in 0..32 {
            out.regs[i] = AbsVal::widen(self.regs[i], new.regs[i]);
        }
        out.lr_valid = self.lr_valid && new.lr_valid;
        out.last_cmp = if self.last_cmp == new.last_cmp {
            self.last_cmp
        } else {
            CmpTrack::None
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
    mmio_base: u64,
    mmio_end: u64,
    monitor_base: u64,
    monitor_end: u64,
}

#[cfg(any(feature = "std", test))]
impl RegionLayout {
    fn tag_const_prov(&self, addr: u64) -> Provenance {
        if addr >= self.arena_base && addr < self.arena_end {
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
        width: u8,
        kind: MemAccessKind,
    ) -> Result<AuthorizedRegion, VerifyError> {
        let ea_last_max = ea_max
            .checked_add((width as u64) - 1)
            .ok_or(VerifyError::AddressOverflow { pc })?;
        let ea_end_excl = ea_last_max.saturating_add(1);

        // 1. Explicit Stage-0 EL2 Monitor Vault exclusion check.
        if ea_min >= self.monitor_base && ea_min < self.monitor_end {
            return Err(VerifyError::MonitorVaultViolation {
                pc,
                addr_min: ea_min,
                addr_max: ea_last_max,
            });
        }

        // 2. Strict containment in Authorized Stage-2 Arena [arena_base, arena_end).
        if ea_min >= self.arena_base && ea_last_max < self.arena_end {
            return Ok(AuthorizedRegion::Arena);
        }

        // 3. Strict containment in Authorized MMIO [mmio_base, mmio_end).
        if self.mmio_base < self.mmio_end
            && ea_min >= self.mmio_base
            && ea_last_max < self.mmio_end
        {
            return Ok(AuthorizedRegion::Mmio);
        }

        // 4. Strict containment in Code window (Load ONLY — W^X forbids Store!).
        if ea_min >= self.code_base && ea_last_max < self.code_end {
            return match kind {
                MemAccessKind::Load => Ok(AuthorizedRegion::CodeReadOnly),
                MemAccessKind::Store => Err(VerifyError::WxViolation {
                    pc,
                    addr_min: ea_min,
                    addr_max: ea_last_max,
                }),
            };
        }

        // 5. Diagnostic classification for rejected access.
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
        // Heuristic diagnostic for ARM peripheral MMIO range (e.g., 0x0800_0000..0x4000_0000).
        if ea_min >= 0x0000_1000 && ea_last_max < 0x4000_0000 {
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
struct ProvedLoop {
    header: usize,
    tail: usize,
    induction_reg: u8,
    step: i32,
    max_iters: u64,
}

/// Verify a `.pcbm` v1 AArch64 bundle statically without executing a single instruction.
#[cfg(any(feature = "std", test))]
pub fn verify_bundle(
    bundle: &PcbmBundle<'_>,
    config: &VerifyConfig,
) -> Result<VerificationReport, VerifyError> {
    verify_bundle_internal(bundle, config, None)
}

/// Verify a `.pcbm` v1 AArch64 bundle and cross-check all lifted obligations through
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
    if hdr.isa_id != ISA_AARCH64 {
        return Err(VerifyError::WrongIsa(hdr.isa_id));
    }

    let code_end = config
        .code_base
        .checked_add(hdr.text_size as u64)
        .ok_or(VerifyError::AddressOverflow { pc: config.code_base })?;
    let arena_end = hdr
        .arena_end()
        .ok_or(VerifyError::AddressOverflow { pc: config.code_base })?;
    // Without an MMIO capability bit the header's window authorises nothing.
    let mmio_end = if (hdr.cap_flags & (CAP_UART_MMIO | CAP_FB_MMIO)) == 0 {
        hdr.mmio_base
    } else {
        hdr.mmio_end()
            .ok_or(VerifyError::AddressOverflow { pc: config.code_base })?
    };
    let monitor_end = config
        .monitor_base
        .checked_add(config.monitor_size)
        .ok_or(VerifyError::AddressOverflow { pc: config.monitor_base })?;

    if RegionLayout::overlaps(config.code_base, code_end, hdr.arena_base, arena_end)
        || RegionLayout::overlaps(config.code_base, code_end, hdr.mmio_base, mmio_end)
        || RegionLayout::overlaps(config.code_base, code_end, config.monitor_base, monitor_end)
        || RegionLayout::overlaps(hdr.arena_base, arena_end, config.monitor_base, monitor_end)
        || RegionLayout::overlaps(hdr.mmio_base, mmio_end, config.monitor_base, monitor_end)
    {
        return Err(VerifyError::CodeRegionOverlap);
    }

    let layout = RegionLayout {
        code_base: config.code_base,
        code_end,
        arena_base: hdr.arena_base,
        arena_end,
        mmio_base: hdr.mmio_base,
        mmio_end,
        monitor_base: config.monitor_base,
        monitor_end,
    };

    let n = bundle.text.len() / 4;
    let mut insns = Vec::with_capacity(n);

    // Pass 1: Decode ALL A64 machine words + Instruction Whitelist + Direct-Target CFI.
    for i in 0..n {
        let pc = config.code_base + (i as u64) * 4;
        let word = u32::from_le_bytes([
            bundle.text[i * 4],
            bundle.text[i * 4 + 1],
            bundle.text[i * 4 + 2],
            bundle.text[i * 4 + 3],
        ]);
        let inst = decode(word).map_err(|_| VerifyError::IllegalInstruction { pc, word })?;
        match inst {
            Instruction::Mrs { .. }
            | Instruction::Msr { .. }
            | Instruction::Eret
            | Instruction::Wfi
            | Instruction::Smc { .. } => {
                return Err(VerifyError::PrivilegedInstruction { pc, word });
            }
            Instruction::Hvc { .. } if !config.allow_hvc_exit => {
                return Err(VerifyError::PrivilegedInstruction { pc, word });
            }
            Instruction::Hlt { .. } if !config.allow_hlt_exit => {
                return Err(VerifyError::UnauthorizedExit { pc });
            }
            Instruction::Br { rn } => {
                return Err(VerifyError::UnprovedIndirectJump { pc, rn });
            }
            Instruction::Ret { rn } => {
                if rn != reg::LR || !config.allow_entry_return {
                    return Err(VerifyError::UnprovedIndirectJump { pc, rn });
                }
            }
            Instruction::B { imm26: disp }
            | Instruction::Bl { imm26: disp }
            | Instruction::BCond { imm19: disp, .. }
            | Instruction::Cbz { imm19: disp, .. }
            | Instruction::Cbnz { imm19: disp, .. } => {
                let target = (pc as i128) + (disp as i128);
                if (target & 3) != 0 {
                    return Err(VerifyError::UnalignedControlFlow { pc, target });
                }
                if target < (config.code_base as i128) || target >= (code_end as i128) {
                    return Err(VerifyError::OutOfBoundsControlFlow { pc, target });
                }
            }
            _ => {}
        }
        insns.push(inst);
    }

    let entry_idx = (hdr.entry_offset / 4) as usize;

    // Pass 2: Build the CFG, its reachable nodes and its back edges.
    let mut succs: Vec<[Option<usize>; 2]> = std::vec![[None, None]; n];
    for i in 0..n {
        let pc = config.code_base + (i as u64) * 4;
        match insns[i] {
            Instruction::B { imm26: disp }
            | Instruction::Bl { imm26: disp }
            | Instruction::BCond { cond: Cond::Al | Cond::Nv, imm19: disp } => {
                let tgt =
                    (((pc as i128) + (disp as i128) - (config.code_base as i128)) / 4) as usize;
                succs[i][0] = Some(tgt);
            }
            Instruction::Ret { .. }
            | Instruction::Br { .. }
            | Instruction::Svc { .. }
            | Instruction::Hvc { .. }
            | Instruction::Hlt { .. } => {}
            Instruction::BCond { imm19, .. }
            | Instruction::Cbz { imm19, .. }
            | Instruction::Cbnz { imm19, .. } => {
                let tgt =
                    (((pc as i128) + (imm19 as i128) - (config.code_base as i128)) / 4) as usize;
                succs[i][0] = Some(tgt);
                if i + 1 < n {
                    succs[i][1] = Some(i + 1);
                }
            }
            _ => {
                if i + 1 < n {
                    succs[i][0] = Some(i + 1);
                }
            }
        }
    }

    let mut reachable = std::vec![false; n];
    let mut stack = std::vec![entry_idx];
    while let Some(u) = stack.pop() {
        if !std::mem::replace(&mut reachable[u], true) {
            stack.extend(succs[u].into_iter().flatten().filter(|&v| !reachable[v]));
        }
    }

    // Every edge that does not go forward must close a loop `header..=tail`. All other
    // edges then form a DAG in address order, and because a loop is entered only at its
    // header (checked below), two loops are either disjoint or nested.
    let mut back_edges: Vec<(usize, usize)> = Vec::new();
    for tail in (0..n).filter(|&u| reachable[u]) {
        back_edges.extend(succs[tail].into_iter().flatten().filter(|&v| v <= tail).map(|v| (tail, v)));
    }

    for i in 0..n {
        if !reachable[i] {
            continue;
        }
        let is_term = matches!(
            insns[i],
            Instruction::B { .. }
                | Instruction::Bl { .. }
                | Instruction::Ret { .. }
                | Instruction::Svc { .. }
                | Instruction::Hvc { .. }
                | Instruction::Hlt { .. }
                | Instruction::BCond { cond: Cond::Al | Cond::Nv, .. }
        );
        if !is_term && i + 1 >= n {
            return Err(VerifyError::FallthroughPastCodeEnd {
                pc: config.code_base + (i as u64) * 4,
            });
        }
    }

    if config.forbid_backward_branches && let Some(&(tail, header)) = back_edges.first() {
        return Err(VerifyError::UnboundedLoop {
            back_edge_pc: config.code_base + (tail as u64) * 4,
            target_pc: config.code_base + (header as u64) * 4,
        });
    }

    // Reject unconditional loops and irreducible multi-entry loops before abstract interpretation.
    for &(tail, header) in &back_edges {
        let tail_pc = config.code_base + (tail as u64) * 4;
        let hdr_pc = config.code_base + (header as u64) * 4;
        if entry_idx > header && entry_idx <= tail {
            return Err(VerifyError::UnboundedLoop {
                back_edge_pc: tail_pc,
                target_pc: hdr_pc,
            });
        }
        if matches!(
            insns[tail],
            Instruction::B { .. }
                | Instruction::Bl { .. }
                | Instruction::BCond { cond: Cond::Al | Cond::Nv, .. }
        ) {
            return Err(VerifyError::UnboundedLoop {
                back_edge_pc: tail_pc,
                target_pc: hdr_pc,
            });
        }
        for src in 0..n {
            if !reachable[src] || (src >= header && src <= tail) {
                continue;
            }
            for dst in succs[src].into_iter().flatten() {
                if dst > header && dst <= tail {
                    return Err(VerifyError::UnboundedLoop {
                        back_edge_pc: tail_pc,
                        target_pc: hdr_pc,
                    });
                }
            }
        }
    }

    // Pass 3A: Path-sensitive abstract interpretation over the COMPLETE CFG with
    // widening and branch narrowing. `states[i]` holds before every execution of `i`.
    let mut states: Vec<Option<AbsState>> = std::vec![None; n];
    run_abstract_fixpoint(&insns, &succs, entry_idx, config, &layout, &mut states)?;

    // Pass 3B: Prove a strictly monotone ranking witness and finite max_iters for EVERY back-edge.
    let mut proved_loops = Vec::with_capacity(back_edges.len());
    for &(tail, header) in &back_edges {
        let err = VerifyError::UnboundedLoop {
            back_edge_pc: config.code_base + (tail as u64) * 4,
            target_pc: config.code_base + (header as u64) * 4,
        };
        // State in which the loop is entered: join over every edge into the header from
        // outside the loop. Taken from the full fixpoint, it covers entries after an
        // earlier loop has run and entries on later iterations of an enclosing loop.
        let mut entry = (header == entry_idx).then(|| AbsState::entry(config.allow_entry_return));
        for src in (0..header).chain(tail + 1..n) {
            if !succs[src].contains(&Some(header)) {
                continue;
            }
            let Some(st) = states[src] else { continue };
            let pc = config.code_base + (src as u64) * 4;
            for (dst, out) in flow(&st, pc, insns[src], succs[src], &layout).into_iter().flatten() {
                if dst == header {
                    entry = Some(entry.map_or(out, |e| e.join(&out)));
                }
            }
        }
        let entry = entry.ok_or(err)?;
        let tail_cmp = states[tail].ok_or(err)?.last_cmp;
        proved_loops.push(prove_bounded_loop(
            &insns, &succs, &back_edges, header, tail, &entry, tail_cmp, err,
        )?);
    }

    // Pass 4: Verify EVERY reachable Load/Store, SVC/HVC/HLT exit, and RET against invariants.
    let mut mem_obligations = Vec::new();
    let mut reachable_count = 0usize;

    for i in 0..n {
        let Some(st) = states[i] else {
            continue;
        };
        reachable_count += 1;
        let pc = config.code_base + (i as u64) * 4;

        match insns[i] {
            Instruction::Ldrb { rn, offset, .. } => {
                mem_obligations.push(verify_mem_op(pc, &st, rn, offset, 1, MemAccessKind::Load, &layout)?);
            }
            Instruction::Ldrh { rn, offset, .. } => {
                mem_obligations.push(verify_mem_op(pc, &st, rn, offset, 2, MemAccessKind::Load, &layout)?);
            }
            Instruction::Ldrw { rn, offset, .. } => {
                mem_obligations.push(verify_mem_op(pc, &st, rn, offset, 4, MemAccessKind::Load, &layout)?);
            }
            Instruction::Ldrx { rn, offset, .. } => {
                mem_obligations.push(verify_mem_op(pc, &st, rn, offset, 8, MemAccessKind::Load, &layout)?);
            }
            Instruction::Strb { rn, offset, .. } => {
                mem_obligations.push(verify_mem_op(pc, &st, rn, offset, 1, MemAccessKind::Store, &layout)?);
            }
            Instruction::Strh { rn, offset, .. } => {
                mem_obligations.push(verify_mem_op(pc, &st, rn, offset, 2, MemAccessKind::Store, &layout)?);
            }
            Instruction::Strw { rn, offset, .. } => {
                mem_obligations.push(verify_mem_op(pc, &st, rn, offset, 4, MemAccessKind::Store, &layout)?);
            }
            Instruction::Strx { rn, offset, .. } => {
                mem_obligations.push(verify_mem_op(pc, &st, rn, offset, 8, MemAccessKind::Store, &layout)?);
            }
            Instruction::Svc { imm16 } => {
                let Some(allowed_id) = config.exit_svc_id else {
                    return Err(VerifyError::UnauthorizedExit { pc });
                };
                if imm16 != 0 || st.reg(reg::X8).is_const() != Some(allowed_id) {
                    return Err(VerifyError::UnauthorizedExit { pc });
                }
            }
            Instruction::Hvc { imm16 } => {
                let Some(allowed_id) = config.exit_svc_id else {
                    return Err(VerifyError::UnauthorizedExit { pc });
                };
                if !config.allow_hvc_exit
                    || imm16 != 0
                    || st.reg(reg::X8).is_const() != Some(allowed_id)
                {
                    return Err(VerifyError::UnauthorizedExit { pc });
                }
            }
            Instruction::Hlt { imm16 } => {
                let Some(allowed_id) = config.exit_svc_id else {
                    return Err(VerifyError::UnauthorizedExit { pc });
                };
                if !config.allow_hlt_exit
                    || imm16 != 0
                    || st.reg(reg::X8).is_const() != Some(allowed_id)
                {
                    return Err(VerifyError::UnauthorizedExit { pc });
                }
            }
            Instruction::Ret { rn } => {
                if !st.lr_valid || rn != reg::LR {
                    return Err(VerifyError::UnprovedIndirectJump { pc, rn });
                }
            }
            _ => {}
        }
    }

    // Static WCET bound over the forward DAG and the proved loop counts.
    let proved_wcet = compute_wcet(&succs, &proved_loops, entry_idx, &states);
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
            header_pc: config.code_base + (lp.header as u64) * 4,
            back_edge_pc: config.code_base + (lp.tail as u64) * 4,
            induction_reg: lp.induction_reg,
            step: lp.step,
            max_iterations: lp.max_iters,
        })
        .collect();

    let oracle_proof_id = match oracle {
        Some(o) => o.verify_obligations(bundle, config.code_base, &mem_obligations, &loop_obligations)?,
        None => None,
    };

    Ok(VerificationReport {
        decoded_instructions: n,
        reachable_instructions: reachable_count,
        proved_wcet_cycles: proved_wcet,
        header_wcet_budget: budget,
        memory_obligations: mem_obligations,
        loop_obligations,
        oracle_proof_id,
    })
}

#[cfg(any(feature = "std", test))]
fn inst_dest_reg(inst: Instruction) -> Option<u8> {
    match inst {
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
        | Instruction::Csel { rd, .. } => {
            if rd == reg::XZR { None } else { Some(rd) }
        }
        Instruction::Ldrb { rt, .. }
        | Instruction::Ldrh { rt, .. }
        | Instruction::Ldrw { rt, .. }
        | Instruction::Ldrx { rt, .. } => {
            if rt == reg::XZR { None } else { Some(rt) }
        }
        Instruction::Bl { .. } => Some(reg::LR),
        _ => None,
    }
}

#[cfg(any(feature = "std", test))]
#[allow(clippy::too_many_arguments)]
fn prove_bounded_loop(
    insns: &[Instruction],
    succs: &[[Option<usize>; 2]],
    back_edges: &[(usize, usize)],
    header: usize,
    tail: usize,
    entry: &AbsState,
    tail_cmp: CmpTrack,
    err: VerifyError,
) -> Result<ProvedLoop, VerifyError> {
    enum Pattern {
        IncLtReg { idx: u8, bound: u8 },
        IncLtImm { idx: u8, bound_val: u64 },
        DecNeZero { idx: u8 },
    }

    let pattern = match insns[tail] {
        Instruction::BCond { cond: Cond::Cc, .. } => match tail_cmp {
            CmpTrack::RegReg { lhs, rhs } if lhs != reg::XZR && rhs != reg::XZR => {
                Pattern::IncLtReg { idx: lhs, bound: rhs }
            }
            CmpTrack::RegImm { lhs, imm } if lhs != reg::XZR => {
                Pattern::IncLtImm { idx: lhs, bound_val: imm }
            }
            _ => return Err(err),
        },
        Instruction::Cbnz { rt, .. } if rt != reg::XZR => Pattern::DecNeZero { idx: rt },
        Instruction::BCond { cond: Cond::Ne, .. } => match tail_cmp {
            CmpTrack::RegImm { lhs, imm: 0 } | CmpTrack::Diff { reg: lhs } if lhs != reg::XZR => {
                Pattern::DecNeZero { idx: lhs }
            }
            CmpTrack::RegReg { lhs, rhs } if lhs != reg::XZR && rhs == reg::XZR => {
                Pattern::DecNeZero { idx: lhs }
            }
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
        if let Some(rd) = inst_dest_reg(insns[pos]) {
            if Some(rd) == bound_reg_opt {
                return Err(err);
            }
            if rd == idx_reg {
                if update_idx.is_some() {
                    return Err(err);
                }
                match insns[pos] {
                    Instruction::AddImm { rn, imm12, shift12: false, .. }
                        if rn == idx_reg && imm12 > 0 =>
                    {
                        update_idx = Some((pos, imm12 as i32));
                    }
                    Instruction::SubImm { rn, imm12, shift12: false, .. }
                    | Instruction::SubsImm { rn, imm12, shift12: false, .. }
                        if rn == idx_reg && imm12 > 0 =>
                    {
                        update_idx = Some((pos, -(imm12 as i32)));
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

    // Prove upd_pos dominates tail inside [header..=tail].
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

    // The update runs exactly once per iteration, before the test at `tail`.
    let init = entry.reg(idx_reg);
    // do { idx += step } while (idx < bound): an update that starts below `bound` must not
    // wrap. Only the first one may start above, and then it can wrap once.
    let count_up = |bound: u64| {
        let step_u = u64::try_from(step).ok().filter(|&s| s > 0)?;
        bound.checked_add(step_u)?;
        Some(if init.max.checked_add(step_u).is_none() {
            1 + bound.div_ceil(step_u)
        } else {
            bound.saturating_sub(init.min).div_ceil(step_u).max(1)
        })
    };
    let max_iters = match pattern {
        Pattern::IncLtReg { bound, .. } => count_up(entry.reg(bound).max).ok_or(err)?,
        Pattern::IncLtImm { bound_val, .. } => count_up(bound_val).ok_or(err)?,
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

/// Successors of one instruction with the state that flows along each edge. An edge is left
/// out if some register has no possible value there, because no run can take it.
#[cfg(any(feature = "std", test))]
fn flow(
    st: &AbsState,
    pc: u64,
    inst: Instruction,
    succs: [Option<usize>; 2],
    layout: &RegionLayout,
) -> [Option<(usize, AbsState)>; 2] {
    let edges = match inst {
        Instruction::BCond { cond: Cond::Al | Cond::Nv, .. } => [succs[0].zip(Some(*st)), None],
        Instruction::BCond { cond, .. } => {
            let (taken, fall) = refine_bcond(st, cond);
            [succs[0].zip(taken), succs[1].zip(fall)]
        }
        Instruction::Cbz { rt, .. } => {
            let (eq, ne) = refine_eq_const(st, rt, 0);
            [succs[0].zip(eq), succs[1].zip(ne)]
        }
        Instruction::Cbnz { rt, .. } => {
            let (eq, ne) = refine_eq_const(st, rt, 0);
            [succs[0].zip(ne), succs[1].zip(eq)]
        }
        // `succs` is empty for RET, BR, SVC, HVC and HLT: they leave the payload.
        _ => [succs[0].map(|dst| (dst, step_abstract(st, pc, inst, layout))), None],
    };
    let possible = |s: &AbsState| s.regs.iter().all(|v| v.min <= v.max.min(!v.known_zero));
    edges.map(|edge| edge.filter(|(_, next)| possible(next)))
}

#[cfg(any(feature = "std", test))]
fn run_abstract_fixpoint(
    insns: &[Instruction],
    succs: &[[Option<usize>; 2]],
    entry_idx: usize,
    config: &VerifyConfig,
    layout: &RegionLayout,
    states: &mut [Option<AbsState>],
) -> Result<(), VerifyError> {
    let n = insns.len();
    let mut visits = std::vec![0u32; n];
    let mut in_queue = std::vec![false; n];
    let mut queue = VecDeque::new();

    states[entry_idx] = Some(AbsState::entry(config.allow_entry_return));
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
        let pc = config.code_base + (u as u64) * 4;

        for (dst, next_st) in flow(&st, pc, insns[u], succs[u], layout).into_iter().flatten() {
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
        return AbsVal::const_u64(res, prov);
    }
    match v.max.checked_add(k) {
        Some(hi) => AbsVal::range(v.min + k, hi, v.prov),
        None => AbsVal::top(),
    }
}

#[cfg(any(feature = "std", test))]
fn sub_u64_abs(v: AbsVal, k: u64, layout: &RegionLayout) -> AbsVal {
    if let Some(c) = v.is_const() {
        let res = c.wrapping_sub(k);
        let prov = if v.prov == Provenance::Scalar {
            layout.tag_const_prov(res)
        } else {
            v.prov
        };
        return AbsVal::const_u64(res, prov);
    }
    if v.min >= k {
        AbsVal::range(v.min - k, v.max - k, v.prov)
    } else {
        AbsVal::top()
    }
}

/// `op` of two constants, otherwise any value.
#[cfg(any(feature = "std", test))]
fn fold_const(a: AbsVal, b: AbsVal, op: impl Fn(u64, u64) -> u64) -> AbsVal {
    match (a.is_const(), b.is_const()) {
        (Some(a), Some(b)) => AbsVal::const_u64(op(a, b), Provenance::Scalar),
        _ => AbsVal::top(),
    }
}

#[cfg(any(feature = "std", test))]
fn step_abstract(st: &AbsState, pc: u64, inst: Instruction, layout: &RegionLayout) -> AbsState {
    let mut next = *st;
    match inst {
        Instruction::Movz { rd, imm16, hw } => {
            let v = (imm16 as u64) << ((hw as u64) * 16);
            next.set_reg(rd, AbsVal::const_u64(v, layout.tag_const_prov(v)));
        }
        Instruction::Movn { rd, imm16, hw } => {
            let v = !((imm16 as u64) << ((hw as u64) * 16));
            next.set_reg(rd, AbsVal::const_u64(v, layout.tag_const_prov(v)));
        }
        Instruction::Movk { rd, imm16, hw } => {
            let shift = (hw as u64) * 16;
            let mask = !(0xFFFFu64 << shift);
            let cur = st.reg(rd);
            if let Some(c) = cur.is_const() {
                let v = (c & mask) | ((imm16 as u64) << shift);
                next.set_reg(rd, AbsVal::const_u64(v, layout.tag_const_prov(v)));
            } else {
                next.set_reg(rd, AbsVal::top());
            }
        }
        Instruction::Adr { rd, imm } => {
            let v = pc.wrapping_add((imm as i64) as u64);
            next.set_reg(rd, AbsVal::const_u64(v, layout.tag_const_prov(v)));
        }
        Instruction::Adrp { rd, imm } => {
            let v = (pc & !0xFFF).wrapping_add(imm as u64);
            next.set_reg(rd, AbsVal::const_u64(v, layout.tag_const_prov(v)));
        }
        Instruction::Bl { .. } => {
            // No longer the entry LR: a RET through it would run unchecked code after the BL.
            next.set_reg(reg::LR, AbsVal::const_u64(pc.wrapping_add(4), Provenance::Code));
        }
        Instruction::AddImm { rd, rn, imm12, shift12 } => {
            let imm = if shift12 { (imm12 as u64) << 12 } else { imm12 as u64 };
            next.set_reg_sp(rd, add_u64_abs(st.reg_sp(rn), imm, layout));
        }
        Instruction::SubImm { rd, rn, imm12, shift12 } => {
            let imm = if shift12 { (imm12 as u64) << 12 } else { imm12 as u64 };
            next.set_reg_sp(rd, sub_u64_abs(st.reg_sp(rn), imm, layout));
        }
        Instruction::SubsImm { rd, rn, imm12, shift12 } => {
            let imm = if shift12 { (imm12 as u64) << 12 } else { imm12 as u64 };
            next.set_reg(rd, sub_u64_abs(st.reg_sp(rn), imm, layout));
            next.last_cmp = if rd != reg::XZR {
                CmpTrack::Diff { reg: rd }
            } else if rn != reg::SP {
                CmpTrack::RegImm { lhs: rn, imm }
            } else {
                CmpTrack::None
            };
        }
        Instruction::AndImm { rd, rn, imm } => {
            let v = st.reg(rn);
            let res = if let Some(c) = v.is_const() {
                let r = c & imm;
                AbsVal::const_u64(r, layout.tag_const_prov(r))
            } else {
                let kz = v.known_zero | !imm;
                let ko = v.known_one & imm;
                let hi = v.max.min(imm).min(!kz);
                AbsVal {
                    min: ko.min(hi),
                    max: hi,
                    known_zero: kz,
                    known_one: ko,
                    prov: Provenance::Scalar,
                }
            };
            next.set_reg_sp(rd, res);
        }
        Instruction::OrrImm { rd, rn, imm } => {
            let v = st.reg(rn);
            let res = if let Some(c) = v.is_const() {
                let r = c | imm;
                AbsVal::const_u64(r, layout.tag_const_prov(r))
            } else {
                let ko = v.known_one | imm;
                let kz = v.known_zero & !imm;
                let lo = v.min.max(imm).max(ko);
                let hi = v.max.saturating_add(imm).min(!kz).max(lo);
                AbsVal {
                    min: lo,
                    max: hi,
                    known_zero: kz,
                    known_one: ko,
                    prov: Provenance::Scalar,
                }
            };
            next.set_reg_sp(rd, res);
        }
        Instruction::LslImm { rd, rn, shift } => {
            let v = st.reg(rn);
            let s = (shift & 63) as u32;
            let res = if s == 0 {
                v
            } else if let Some(c) = v.is_const() {
                let r = c << s;
                AbsVal::const_u64(r, layout.tag_const_prov(r))
            } else {
                let low_zeros = (1u64 << s) - 1;
                let kz = (v.known_zero << s) | low_zeros;
                let ko = v.known_one << s;
                if v.max <= (u64::MAX >> s) {
                    AbsVal {
                        min: (v.min << s).max(ko),
                        max: (v.max << s).min(!kz),
                        known_zero: kz,
                        known_one: ko,
                        prov: Provenance::Scalar,
                    }
                } else {
                    AbsVal {
                        min: ko,
                        max: !kz,
                        known_zero: kz,
                        known_one: ko,
                        prov: Provenance::Scalar,
                    }
                }
            };
            next.set_reg(rd, res);
        }
        Instruction::LsrImm { rd, rn, shift } => {
            let v = st.reg(rn);
            let s = (shift & 63) as u32;
            let res = if s == 0 {
                v
            } else if let Some(c) = v.is_const() {
                AbsVal::const_u64(c >> s, Provenance::Scalar)
            } else {
                let hi_zeros = !0u64 << (64 - s);
                AbsVal {
                    min: v.min >> s,
                    max: v.max >> s,
                    known_zero: (v.known_zero >> s) | hi_zeros,
                    known_one: v.known_one >> s,
                    prov: Provenance::Scalar,
                }
            };
            next.set_reg(rd, res);
        }
        Instruction::AddReg { rd, rn, rm } => {
            let a = st.reg(rn);
            let b = st.reg(rm);
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                let r = ca.wrapping_add(cb);
                let prov = a.prov.combine_add(b.prov);
                let fp = if prov == Provenance::Scalar {
                    layout.tag_const_prov(r)
                } else {
                    prov
                };
                AbsVal::const_u64(r, fp)
            } else {
                match a.max.checked_add(b.max) {
                    Some(hi) => AbsVal::range(a.min + b.min, hi, a.prov.combine_add(b.prov)),
                    None => AbsVal::top(),
                }
            };
            next.set_reg(rd, res);
        }
        Instruction::SubReg { rd, rn, rm } => {
            let a = st.reg(rn);
            let b = st.reg(rm);
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                AbsVal::const_u64(ca.wrapping_sub(cb), Provenance::Scalar)
            } else if a.min >= b.max {
                let prov = if b.prov == Provenance::Scalar { a.prov } else { Provenance::Scalar };
                AbsVal::range(a.min - b.max, a.max - b.min, prov)
            } else {
                AbsVal::top()
            };
            next.set_reg(rd, res);
        }
        Instruction::SubsReg { rd, rn, rm } => {
            let a = st.reg(rn);
            let b = st.reg(rm);
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                AbsVal::const_u64(ca.wrapping_sub(cb), Provenance::Scalar)
            } else if a.min >= b.max {
                AbsVal::range(a.min - b.max, a.max - b.min, Provenance::Scalar)
            } else {
                AbsVal::top()
            };
            next.set_reg(rd, res);
            next.last_cmp = if rd == reg::XZR {
                CmpTrack::RegReg { lhs: rn, rhs: rm }
            } else {
                CmpTrack::Diff { reg: rd }
            };
        }
        Instruction::AndReg { rd, rn, rm } => {
            let a = st.reg(rn);
            let b = st.reg(rm);
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                AbsVal::const_u64(ca & cb, Provenance::Scalar)
            } else {
                let kz = a.known_zero | b.known_zero;
                let ko = a.known_one & b.known_one;
                let hi = a.max.min(b.max).min(!kz);
                AbsVal {
                    min: ko.min(hi),
                    max: hi,
                    known_zero: kz,
                    known_one: ko,
                    prov: Provenance::Scalar,
                }
            };
            next.set_reg(rd, res);
        }
        Instruction::OrrReg { rd, rn, rm } => {
            next.set_reg(rd, fold_const(st.reg(rn), st.reg(rm), |a, b| a | b));
        }
        Instruction::EorReg { rd, rn, rm } => {
            next.set_reg(rd, fold_const(st.reg(rn), st.reg(rm), |a, b| a ^ b));
        }
        Instruction::LslReg { rd, rn, rm } => {
            next.set_reg(rd, fold_const(st.reg(rn), st.reg(rm), |a, b| a << (b & 63)));
        }
        Instruction::LsrReg { rd, rn, rm } => {
            let a = st.reg(rn);
            let b = st.reg(rm);
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                AbsVal::const_u64(ca >> (cb & 63), Provenance::Scalar)
            } else {
                AbsVal::range(0, a.max, Provenance::Scalar)
            };
            next.set_reg(rd, res);
        }
        Instruction::Mul { rd, rn, rm } => {
            let a = st.reg(rn);
            let b = st.reg(rm);
            let res = if let (Some(ca), Some(cb)) = (a.is_const(), b.is_const()) {
                AbsVal::const_u64(ca.wrapping_mul(cb), Provenance::Scalar)
            } else {
                match a.max.checked_mul(b.max) {
                    Some(hi) => AbsVal::range(a.min * b.min, hi, Provenance::Scalar),
                    None => AbsVal::top(),
                }
            };
            next.set_reg(rd, res);
        }
        Instruction::Csel { rd, rn, rm, cond } => {
            let (t_st, f_st) = refine_bcond(st, cond);
            let res = match (t_st, f_st) {
                (Some(ts), Some(fs)) => ts.reg(rn).join(fs.reg(rm)),
                (Some(ts), None) => ts.reg(rn),
                (None, Some(fs)) => fs.reg(rm),
                (None, None) => st.reg(rn).join(st.reg(rm)),
            };
            next.set_reg(rd, res);
        }
        Instruction::Ldrb { rt, .. } => {
            next.set_reg(rt, AbsVal::range(0, 0xFF, Provenance::Scalar));
        }
        Instruction::Ldrh { rt, .. } => {
            next.set_reg(rt, AbsVal::range(0, 0xFFFF, Provenance::Scalar));
        }
        Instruction::Ldrw { rt, .. } => {
            next.set_reg(rt, AbsVal::range(0, 0xFFFF_FFFF, Provenance::Scalar));
        }
        Instruction::Ldrx { rt, .. } => {
            next.set_reg(rt, AbsVal::top());
        }
        _ => {}
    }
    next
}

#[cfg(any(feature = "std", test))]
fn refine_lt_u_reg(st: &AbsState, r1: u8, r2: u8) -> (Option<AbsState>, Option<AbsState>) {
    let a = st.reg(r1);
    let b = st.reg(r2);

    let taken = if a.min >= b.max {
        None
    } else {
        let mut t = *st;
        if r1 != reg::XZR {
            let mut na = a;
            na.max = a.max.min(b.max.saturating_sub(1));
            t.regs[r1 as usize] = na.normalize();
        }
        if r2 != reg::XZR {
            let mut nb = b;
            nb.min = b.min.max(a.min.saturating_add(1));
            t.regs[r2 as usize] = nb.normalize();
        }
        Some(t)
    };

    let fall = if a.max < b.min {
        None
    } else {
        let mut f = *st;
        if r1 != reg::XZR {
            let mut na = a;
            na.min = a.min.max(b.min);
            f.regs[r1 as usize] = na.normalize();
        }
        if r2 != reg::XZR {
            let mut nb = b;
            nb.max = b.max.min(a.max);
            f.regs[r2 as usize] = nb.normalize();
        }
        Some(f)
    };

    (taken, fall)
}

#[cfg(any(feature = "std", test))]
fn refine_lt_u_imm(st: &AbsState, r1: u8, imm: u64) -> (Option<AbsState>, Option<AbsState>) {
    let a = st.reg(r1);

    // Taken: a <u imm
    let taken = if a.min >= imm {
        None
    } else {
        let mut t = *st;
        if r1 != reg::XZR {
            let mut na = a;
            na.max = a.max.min(imm.saturating_sub(1));
            t.regs[r1 as usize] = na.normalize();
        }
        Some(t)
    };

    // Fallthrough: a >=u imm
    let fall = if a.max < imm {
        None
    } else {
        let mut f = *st;
        if r1 != reg::XZR {
            let mut na = a;
            na.min = a.min.max(imm);
            f.regs[r1 as usize] = na.normalize();
        }
        Some(f)
    };

    (taken, fall)
}

#[cfg(any(feature = "std", test))]
fn refine_eq_const(st: &AbsState, r1: u8, c: u64) -> (Option<AbsState>, Option<AbsState>) {
    let a = st.reg(r1);
    let taken = if c < a.min || c > a.max {
        None
    } else {
        let mut t = *st;
        if r1 != reg::XZR {
            t.regs[r1 as usize] = AbsVal::const_u64(c, a.prov);
        }
        Some(t)
    };
    let fall = if a.is_const() == Some(c) {
        None
    } else {
        let mut f = *st;
        if r1 != reg::XZR && a.min == c && a.min < a.max {
            let mut na = a;
            na.min += 1;
            f.regs[r1 as usize] = na.normalize();
        } else if r1 != reg::XZR && a.max == c && a.min < a.max {
            let mut na = a;
            na.max -= 1;
            f.regs[r1 as usize] = na.normalize();
        }
        Some(f)
    };
    (taken, fall)
}

#[cfg(any(feature = "std", test))]
fn refine_bcond(st: &AbsState, cond: Cond) -> (Option<AbsState>, Option<AbsState>) {
    match st.last_cmp {
        CmpTrack::RegImm { lhs, imm } => match cond {
            Cond::Cc => refine_lt_u_imm(st, lhs, imm),
            Cond::Cs => {
                let (lt, ge) = refine_lt_u_imm(st, lhs, imm);
                (ge, lt)
            }
            Cond::Ls => match imm.checked_add(1) {
                Some(hi) => refine_lt_u_imm(st, lhs, hi),
                None => (Some(*st), None),
            },
            Cond::Hi => match imm.checked_add(1) {
                Some(hi) => {
                    let (le, gt) = refine_lt_u_imm(st, lhs, hi);
                    (gt, le)
                }
                None => (None, Some(*st)),
            },
            Cond::Eq => refine_eq_const(st, lhs, imm),
            Cond::Ne => {
                let (eq, ne) = refine_eq_const(st, lhs, imm);
                (ne, eq)
            }
            _ => (Some(*st), Some(*st)),
        },
        CmpTrack::RegReg { lhs, rhs } => match cond {
            Cond::Cc => refine_lt_u_reg(st, lhs, rhs),
            Cond::Cs => {
                let (lt, ge) = refine_lt_u_reg(st, lhs, rhs);
                (ge, lt)
            }
            Cond::Eq => {
                if let Some(c) = st.reg(rhs).is_const() {
                    refine_eq_const(st, lhs, c)
                } else {
                    (Some(*st), Some(*st))
                }
            }
            Cond::Ne => {
                if let Some(c) = st.reg(rhs).is_const() {
                    let (eq, ne) = refine_eq_const(st, lhs, c);
                    (ne, eq)
                } else {
                    (Some(*st), Some(*st))
                }
            }
            _ => (Some(*st), Some(*st)),
        },
        CmpTrack::Diff { reg } => match cond {
            Cond::Eq => refine_eq_const(st, reg, 0),
            Cond::Ne => {
                let (eq, ne) = refine_eq_const(st, reg, 0);
                (ne, eq)
            }
            _ => (Some(*st), Some(*st)),
        },
        CmpTrack::None => (Some(*st), Some(*st)),
    }
}

#[cfg(any(feature = "std", test))]
fn verify_mem_op(
    pc: u64,
    st: &AbsState,
    rn: u8,
    offset: u16,
    width: u8,
    kind: MemAccessKind,
    layout: &RegionLayout,
) -> Result<MemoryObligation, VerifyError> {
    let base = st.reg_sp(rn);
    let ea = add_u64_abs(base, offset as u64, layout);
    let region = layout.check_access(pc, ea.min, ea.max, width, kind)?;
    Ok(MemoryObligation {
        pc,
        kind,
        width_bytes: width,
        addr_min: ea.min,
        addr_max: ea.max,
        provenance: ea.prov,
        region,
    })
}

#[cfg(any(feature = "std", test))]
fn compute_wcet(
    succs: &[[Option<usize>; 2]],
    proved_loops: &[ProvedLoop],
    entry_idx: usize,
    states: &[Option<AbsState>],
) -> u64 {
    let n = succs.len();
    let mut cost = std::vec![1u64; n];
    let mut best = std::vec![0u64; n];
    // Most expensive forward path from `first` that stays within `first..=last`.
    let mut longest = |cost: &[u64], first: usize, last: usize| {
        for u in (first..=last).rev() {
            let next = succs[u]
                .into_iter()
                .flatten()
                .filter(|&v| v > u && v <= last && states[v].is_some())
                .map(|v| best[v])
                .max()
                .unwrap_or(0);
            best[u] = cost[u].saturating_add(next);
        }
        best[first]
    };

    let mut loops: Vec<&ProvedLoop> = proved_loops.iter().collect();
    loops.sort_by_key(|lp| lp.tail - lp.header);
    for lp in loops {
        let repeats = (lp.max_iters - 1).saturating_mul(longest(&cost, lp.header, lp.tail));
        cost[lp.header] = cost[lp.header].saturating_add(repeats);
    }
    longest(&cost, entry_idx, n - 1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::encode;
    use crate::kernel::{UART0_PL011_BASE, verified_aarch64_uart_kernel_spec};
    use vm_pcbm_format::{CAP_WX_STRICT, PcbmSpec, encode_pcbm};

    const EXIT: [Instruction; 2] = [
        Instruction::Movz { rd: reg::X8, imm16: PCBM_SVC_EXIT_SYSCALL as u16, hw: 0 },
        Instruction::Svc { imm16: 0 },
    ];

    fn movz(rd: u8, imm16: u16) -> Instruction {
        Instruction::Movz { rd, imm16, hw: 0 }
    }

    /// Store to the unauthorized window at 0x0901_0000.
    fn rogue_store() -> [Instruction; 2] {
        [
            Instruction::Movz { rd: reg::X9, imm16: 0x0901, hw: 1 },
            Instruction::Strb { rt: reg::X10, rn: reg::X9, offset: 0 },
        ]
    }

    fn sub(rd: u8, imm12: u16) -> Instruction {
        Instruction::SubImm { rd, rn: rd, imm12, shift12: false }
    }

    fn with_bundle<R>(spec: PcbmSpec, parts: &[&[Instruction]], f: impl Fn(&PcbmBundle<'_>) -> R) -> R {
        let text: Vec<u8> =
            parts.iter().flat_map(|p| p.iter()).flat_map(|&i| encode(i).unwrap().to_le_bytes()).collect();
        let blob = encode_pcbm(&spec, &text, &[]).unwrap();
        f(&PcbmBundle::parse(&blob).unwrap())
    }

    fn verify(parts: &[&[Instruction]], config: VerifyConfig) -> Result<VerificationReport, VerifyError> {
        let mut spec = verified_aarch64_uart_kernel_spec();
        spec.wcet_cycles = 1_000_000;
        with_bundle(spec, parts, |b| verify_bundle(b, &config))
    }

    #[test]
    fn sp_is_not_the_zero_register() {
        let base = Instruction::Movz { rd: reg::X9, imm16: 0x4003, hw: 1 };
        let copy_sp = Instruction::AddImm { rd: reg::X10, rn: reg::SP, imm12: 0, shift12: false };
        let sum = Instruction::AddReg { rd: reg::X9, rn: reg::X9, rm: reg::X10 };
        let store = Instruction::Strb { rt: reg::X1, rn: reg::X9, offset: 0 };
        assert!(verify(&[&[base, copy_sp, sum, store], &EXIT], VerifyConfig::default()).is_err());
        // A known SP is a usable base.
        let set_sp = Instruction::AddImm { rd: reg::SP, rn: reg::X9, imm12: 16, shift12: false };
        let push = Instruction::Strx { rt: reg::XZR, rn: reg::SP, offset: 8 };
        let ok = verify(&[&[base, set_sp, push], &EXIT], VerifyConfig::default()).unwrap();
        assert_eq!(ok.memory_obligations[0].addr_min, 0x4003_0018);
    }

    #[test]
    fn mmio_window_needs_its_capability_and_stays_clear_of_the_monitor() {
        let load = [
            Instruction::Movz { rd: reg::X9, imm16: 0x0900, hw: 1 },
            Instruction::Ldrb { rt: reg::X1, rn: reg::X9, offset: 0 },
        ];
        let run = |spec| with_bundle(spec, &[&load, &EXIT], |b| verify_bundle(b, &VerifyConfig::default()));
        let spec = verified_aarch64_uart_kernel_spec();
        assert_eq!(spec.mmio_base, UART0_PL011_BASE);
        assert!(run(spec).is_ok());
        assert!(matches!(
            run(PcbmSpec { cap_flags: CAP_WX_STRICT, ..spec }),
            Err(VerifyError::UnauthorizedMmio { .. })
        ));
        assert_eq!(
            run(PcbmSpec { mmio_base: 0x3FFF_F000, mmio_size: 0x2000, ..spec }),
            Err(VerifyError::CodeRegionOverlap)
        );
    }

    #[test]
    fn subs_result_says_nothing_about_the_carry() {
        // x0 may be 3: then the branch to the rogue store is taken.
        let head = [
            Instruction::SubsImm { rd: reg::X2, rn: reg::X0, imm12: 5, shift12: false },
            Instruction::BCond { cond: Cond::Cc, imm19: 12 },
        ];
        assert!(matches!(
            verify(&[&head, &EXIT, &rogue_store(), &EXIT], VerifyConfig::default()),
            Err(VerifyError::UnauthorizedMmio { .. })
        ));
        let head = [
            Instruction::SubsReg { rd: reg::X2, rn: reg::X0, rm: reg::X1 },
            Instruction::BCond { cond: Cond::Cc, imm19: 12 },
        ];
        assert!(matches!(
            verify(&[&head, &EXIT, &rogue_store(), &EXIT], VerifyConfig::default()),
            Err(VerifyError::UnauthorizedMmio { .. })
        ));
        // The zero flag does describe the result: `subs x3, x3, #1; b.ne` still counts down.
        let count = [
            movz(reg::X3, 4),
            Instruction::SubsImm { rd: reg::X3, rn: reg::X3, imm12: 1, shift12: false },
            Instruction::BCond { cond: Cond::Ne, imm19: -4 },
        ];
        let rep = verify(&[&count, &EXIT], VerifyConfig::default()).unwrap();
        assert_eq!(rep.loop_obligations[0].max_iterations, 4);
    }

    #[test]
    fn ret_after_bl_is_rejected() {
        let config = VerifyConfig { allow_entry_return: true, ..VerifyConfig::default() };
        let ret = Instruction::Ret { rn: reg::LR };
        let call = [Instruction::Bl { imm26: 12 }];
        assert!(matches!(
            verify(&[&call, &rogue_store(), &[ret]], config),
            Err(VerifyError::UnprovedIndirectJump { .. })
        ));
        assert!(verify(&[&[Instruction::Nop, ret]], config).is_ok());
    }

    #[test]
    fn counter_updated_in_an_inner_loop_is_rejected() {
        // Outer counter x3 = 2 drops by 1 or 3 in each round and can step over zero.
        let nest = [
            movz(reg::X3, 2),
            Instruction::AndImm { rd: reg::X4, rn: reg::X0, imm: 3 },
            Instruction::OrrImm { rd: reg::X4, rn: reg::X4, imm: 1 },
            sub(reg::X3, 1),
            sub(reg::X4, 1),
            Instruction::Cbnz { rt: reg::X4, imm19: -8 },
            Instruction::Cbnz { rt: reg::X3, imm19: -20 },
        ];
        assert!(matches!(
            verify(&[&nest, &EXIT], VerifyConfig::default()),
            Err(VerifyError::UnboundedLoop { .. })
        ));
    }

    #[test]
    fn inner_loop_entry_state_covers_later_outer_rounds() {
        // x4 is 1 in the first round of the outer loop and 9 in all later ones.
        let nest = [
            movz(reg::X3, 2),
            movz(reg::X4, 1),
            sub(reg::X4, 1),
            Instruction::Cbnz { rt: reg::X4, imm19: -4 },
            movz(reg::X4, 9),
            sub(reg::X3, 1),
            Instruction::Cbnz { rt: reg::X3, imm19: -16 },
        ];
        let rep = verify(&[&nest, &EXIT], VerifyConfig::default()).unwrap();
        assert_eq!(rep.loop_obligations[0].max_iterations, 9);
        assert_eq!(rep.loop_obligations[1].max_iterations, 2);
    }

    #[test]
    fn first_increment_may_wrap() {
        // x3 starts at u64::MAX, wraps to 0 and then counts to 10: 11 rounds.
        let count = [
            Instruction::Movn { rd: reg::X3, imm16: 0, hw: 0 },
            Instruction::AddImm { rd: reg::X3, rn: reg::X3, imm12: 1, shift12: false },
            Instruction::SubsImm { rd: reg::XZR, rn: reg::X3, imm12: 10, shift12: false },
            Instruction::BCond { cond: Cond::Cc, imm19: -8 },
        ];
        let rep = verify(&[&count, &EXIT], VerifyConfig::default()).unwrap();
        assert_eq!(rep.loop_obligations[0].max_iterations, 11);
    }

    #[test]
    fn hlt_exit_needs_the_exit_id() {
        let config = VerifyConfig { allow_hlt_exit: true, ..VerifyConfig::default() };
        let hlt = Instruction::Hlt { imm16: 0 };
        assert!(matches!(
            verify(&[&[Instruction::Nop, hlt]], config),
            Err(VerifyError::UnauthorizedExit { .. })
        ));
        assert!(verify(&[&[EXIT[0], hlt]], config).is_ok());
        assert!(verify(&[&[EXIT[0], hlt]], VerifyConfig { exit_svc_id: None, ..config }).is_err());
    }

    #[test]
    fn no_std_path_obeys_the_config() {
        let run = |parts: &[&[Instruction]], config: VerifyConfig| {
            with_bundle(verified_aarch64_uart_kernel_spec(), parts, |b| verify_bundle_no_std(b, &config))
        };
        let default = VerifyConfig::default();
        assert!(run(&[&EXIT], default).is_ok());
        let no_exit = VerifyConfig { exit_svc_id: None, ..default };
        assert!(matches!(run(&[&EXIT], no_exit), Err(Stage0VcgError::UnauthorizedExit { .. })));

        let hlt = [EXIT[0], Instruction::Hlt { imm16: 0 }];
        assert!(matches!(run(&[&hlt], default), Err(Stage0VcgError::UnauthorizedExit { .. })));
        assert!(run(&[&hlt], VerifyConfig { allow_hlt_exit: true, ..default }).is_ok());

        let count = [
            movz(reg::X3, 0),
            Instruction::AddImm { rd: reg::X3, rn: reg::X3, imm12: 1, shift12: false },
            Instruction::SubsImm { rd: reg::XZR, rn: reg::X3, imm12: 10, shift12: false },
            Instruction::BCond { cond: Cond::Cc, imm19: -8 },
        ];
        assert!(run(&[&count, &EXIT], default).is_ok());
        assert!(matches!(
            run(&[&count, &EXIT], VerifyConfig { forbid_backward_branches: true, ..default }),
            Err(Stage0VcgError::UnboundedBackwardBranch { .. })
        ));
    }

    #[test]
    fn long_straight_line_payload_does_not_overflow_the_stack() {
        let nops = std::vec![Instruction::Nop; 16_000];
        let rep = verify(&[&nops, &EXIT], VerifyConfig::default()).unwrap();
        assert_eq!(rep.proved_wcet_cycles, 16_002);
    }
}
