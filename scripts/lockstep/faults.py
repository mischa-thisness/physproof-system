"""Faults for `lockstep.py faults`: each replaces one piece of text in a copy of a Rust model.

A fault that is not found means that the programs of the CI run are too weak. If the text has changed
because the model has changed, adapt the fault.
"""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Fault:
    name: str
    model: str
    file: str
    old: str
    new: str


def soc(name: str, old: str, new: str) -> Fault:
    return Fault(name, "soc-wasm", "silicon/crates/soc-wasm/src/lib.rs", old, new)


def vm(name: str, old: str, new: str) -> Fault:
    return Fault(name, "vm-rv64-emu", "metal/synth/vm-rv64-emu/src/exec.rs", old, new)


FAULTS = [
    soc("lw does not extend the sign", "if signed { sext(u as u64, 32) } else { u as u64 }", "u as u64"),
    soc("sltu compares signed numbers", "(3, 0x00) => Some(if a < b { 1 } else { 0 })", "(3, 0x00) => Some(if (a as i64) < (b as i64) { 1 } else { 0 })"),
    soc(
        "mulhu is one too large",
        "Some((((a as u128).wrapping_mul(b as u128)) >> 64) as u64)",
        "Some(((((a as u128).wrapping_mul(b as u128)) >> 64) as u64).wrapping_add(1))",
    ),
    soc("a TOR entry includes its upper bound", "paddr < (pmpaddr << 2)", "paddr <= (pmpaddr << 2)"),
    soc("a locked pmpcfg byte can be written", "let res_b = if (old_b & PMP_L) != 0 { old_b } else { new_b };", "let res_b = new_b;"),
    soc("a locked TOR entry does not lock the address below", "(cfg(idx) & PMP_L) != 0 || (cfg(idx + 1) & 0x98) == 0x88", "(cfg(idx) & PMP_L) != 0"),
    soc("a split doubleword is allowed", "!(width == 8 && self.pmp_splits_dword(base))", "true"),
    soc("a page fault of a store has the cause of a load", "next.trap(CAUSE_STORE_PAGE_FAULT, va)", "next.trap(CAUSE_LOAD_PAGE_FAULT, va)"),
    soc("U-mode ignores the U bit of a page", "let priv_ok = if priv_mode == PRIV_U {\n        is_u", "let priv_ok = if priv_mode == PRIV_U {\n        true"),
    soc("mret to S-mode enters U-mode", "next.priv_mode = mpp;", "next.priv_mode = if mpp == PRIV_S { PRIV_U } else { mpp };"),
    soc("the last byte of an access may be on the next page", "(va & 0xFFF) + width > 4096", "(va & 0xFFF) + width > 4097"),
    soc("a table of the last level is read without PMP", "arch.pmp_allow_range_priv(PRIV_S, pte_addr0, 8, PMP_R) && ", ""),
    soc("a table of the middle level is read without PMP", "arch.pmp_allow_range_priv(PRIV_S, pte_addr1, 8, PMP_R) && ", ""),
    soc("a gigapage need not be aligned", "if (ppn & 0x3_FFFF) != 0 || ", "if "),
    soc("an address that is not canonical is translated", "} else if !is_canonical_sv39(va) {", "} else if false {"),
    soc("S-mode reads pages of U-mode without SUM", "MemAccess::Read | MemAccess::Write => mstatus_sum || !is_u,", "MemAccess::Read | MemAccess::Write => true,"),
    soc("sret always enters U-mode", "if ((next.mstatus >> 8) & 1) != 0 { PRIV_S } else { PRIV_U }", "PRIV_U"),
    soc("sret keeps SPP", "next.mstatus &= !0x100;\n", ""),
    soc("the smallest number divided by -1 is 0", "&& b == u64::MAX {\n                                    a\n", "&& b == u64::MAX {\n                                    0\n"),
    vm("a load byte does not extend the sign", "(v as u8 as i8 as i64) as u64", "v & 0xFF"),
    vm("csrrc sets the bits", "old & !mask", "old | mask"),
    vm("a NAPOT entry covers half of its region", "1u64 << (trailing + 3)", "1u64 << (trailing + 2)"),
    vm(
        "a locked entry does not restrict M-mode",
        "if self.priv_mode == PrivMode::Machine && (cfg & PMP_L) == 0 {",
        "if self.priv_mode == PrivMode::Machine {",
    ),
    vm("ecall in U-mode has the cause of M-mode", "PrivMode::User => TrapCause::EnvCallFromUmode,", "PrivMode::User => TrapCause::EnvCallFromMmode,"),
    vm("mret always enters U-mode", "self.priv_mode = if mpp == 3 {", "self.priv_mode = if mpp == 4 {"),
    vm("mret clears MIE", "self.mstatus |= (mpie << 3) | (1 << 7);", "self.mstatus |= 1 << 7;"),
    vm("a trap keeps MIE", "|= (old_mie << 7) |", "|= (old_mie << 7) | (old_mie << 3) |"),
    # Differences that the lockstep test found in the emulator when it was added.
    vm("PMP is checked byte by byte", "if width == 8 && addr & 7 == 0 && self", "if width == 0 && self"),
    vm("pmpaddr has 64 bits", "= val & PMPADDR_BITS;", "= val;"),
    vm("a read-only CSR can be written", "!(write && read_only)", "true"),
    vm("a misaligned jump traps at its target", "if (next_pc & 3) != 0 {", "if (next_pc & 3) == 4 {"),
    vm("mepc keeps its low bits", "self.mepc = val & !0b11", "self.mepc = val"),
    vm("a store at the end of RAM writes a part of its bytes", "if !(0..width).all(|i| self.is_mapped(addr + i)) {", "if false {"),
]
