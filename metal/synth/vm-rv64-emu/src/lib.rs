#![forbid(unsafe_code)]

//! `vm-rv64-emu` — Host `std` RV64IM encoder, cycle-accurate locked-PMP emulator,
//! demo kernel fixture assembler, and static abstract SMT verifier.
//!
//! Separated outside `metal/tcb/` so the compiled Stage-0 `#![no_std]` TCB verifier
//! core (`vm-pcbm-format`, `vm-pcbm-auth`, `stage0-lrat-check`, `vm-isa-rv64`, `vm-stage0`)
//! stays strictly `< 2,500` SLOC.

pub mod decode {
    pub use vm_isa_rv64::decode::*;
    pub use crate::encode::{EncodeError, encode, encode_const};
}
pub mod encode;
pub mod exec;
pub mod kernel;
pub mod pmp {
    pub use vm_isa_rv64::pmp::*;
}
pub mod stage0_vcg {
    pub use vm_isa_rv64::stage0_vcg::*;
}
pub mod verify;
