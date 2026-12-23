#![no_std]
#![forbid(unsafe_code)]

//! `vm-isa-rv64` — Strict `#![no_std]` `#![forbid(unsafe_code)]` RV64IM decoder,
//! hardware NAPOT PMP helpers, canonical Stage-0 memory-map constants, and
//! zero-allocation Stage-0 Verification Condition Gate (`PR-0b`).
//!
//! Host `std` emulation, encoding, and abstract SMT lifting live outside `metal/tcb/`
//! in `metal/synth/vm-rv64-emu/`.

pub mod decode;
pub mod pmp;
pub mod stage0_vcg;
