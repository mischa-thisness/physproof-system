"""Faults for `lockstep.py faults`: each replaces one piece of text in a copy of a Rust model.

A fault that is not found means that the programs of the CI run are too weak, or that a rule in
`compare.py` accepts too much. If the text has changed because the model has changed, adapt the fault.

The Lean models are not changed here. `core` and `stage3` stand for an error in one of them: the changed
`soc-wasm` takes its place, so the test has to find the error without the pair of `SocCore` and `soc-wasm`.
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
    pair: tuple[str, str]
    place: str  # the machine of the pair that the changed model takes the place of


SOC_WASM = "silicon/crates/soc-wasm/src/lib.rs"


def soc(name: str, old: str, new: str) -> Fault:
    return Fault(name, "soc-wasm", SOC_WASM, old, new, ("lean-soc", "soc-wasm"), "soc-wasm")


def core(name: str, old: str, new: str) -> Fault:
    return Fault(name, "soc-wasm", SOC_WASM, old, new, ("lean-isa", "lean-soc"), "lean-soc")


def stage3(name: str, old: str, new: str) -> Fault:
    return Fault(name, "soc-wasm", SOC_WASM, old, new, ("lean-isa", "vm-rv64-emu"), "lean-isa")


def vm(name: str, old: str, new: str) -> Fault:
    return Fault(name, "vm-rv64-emu", "metal/synth/vm-rv64-emu/src/exec.rs", old, new, ("lean-isa", "vm-rv64-emu"), "vm-rv64-emu")


READ_OR_SET = "if next.priv_mode < min_priv || (rs1 != 0 && ro) || !csr_exists(csr) {"
WRITE = "if next.priv_mode < min_priv || ro || !csr_exists(csr) {"
MMIO_PMP = "arch.pmp_allow_range_priv(arch.priv_mode, pa, width, acc.pmp_mask())"
CSR_WRITE = "next.write_csr(csr, nv);"
OVERFLOW = "let _end = addr.checked_add(width - 1).ok_or(fault)?;"
UART_PAGE = "(UART0_MMIO_BASE..UART0_MMIO_BASE + UART0_MMIO_SIZE).contains(&addr)"


FAULTS = [
    soc("lw does not extend the sign", "if signed { sext(u as u64, 32) } else { u as u64 }", "u as u64"),
    soc("sltu compares signed numbers", "(3, 0x00) => Some(if a < b { 1 } else { 0 })", "(3, 0x00) => Some(if (a as i64) < (b as i64) { 1 } else { 0 })"),
    soc(
        "mulhu is one too large",
        "Some((((a as u128).wrapping_mul(b as u128)) >> 64) as u64)",
        "Some(((((a as u128).wrapping_mul(b as u128)) >> 64) as u64).wrapping_add(1))",
    ),
    soc("a TOR entry includes its upper bound", "paddr < (pmpaddr << 2)", "paddr <= (pmpaddr << 2)"),
    soc("a locked pmpcfg byte can be written", "let res_b = if (old_b & PMP_L) != 0 { old_b } else { legal_pmpcfg(new_b) };", "let res_b = legal_pmpcfg(new_b);"),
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
    soc("sret keeps SPP", "(next.mstatus & !0x2_0122)", "(next.mstatus & !0x2_0022)"),
    # Differences between the specification and all models that are fixed now.
    soc("the reserved combination of a pmpcfg byte is stored", "if b & (PMP_R | PMP_W) == PMP_W { b & 0x98 } else { b & 0x9F }", "b & 0x9F"),
    soc("the reserved bits of a pmpcfg byte are stored", "{ b & 0x98 } else { b & 0x9F }", "{ b & 0x98 } else { b }"),
    soc("the bits 54 to 63 of a page-table entry are ignored", "        || pte >> 54 != 0\n", ""),
    soc("U, A and D in an entry that points to a table are ignored", "pte & (PTE_D | PTE_A | PTE_U) != 0", "pte & (PTE_D | PTE_A | PTE_U) == 0xFF"),
    soc("a misaligned jump traps at its target", "if target & 3 != 0 {", "if target & 3 == 4 {"),
    soc("a fence with a reserved funct3 is a fence", "0b0001111 if f3 <= 1 => {", "0b0001111 => {"),
    soc("a trap keeps MIE", "(self.mstatus & !0x1888) | ((self.priv_mode", "(self.mstatus & !0x1880) | ((self.priv_mode"),
    soc("a trap does not save MIE", " | ((self.mstatus & 8) << 4);", ";"),
    soc("mret does not restore MIE", "| 0x80 | ((next.mstatus & 0x80) >> 4);", "| 0x80;"),
    soc("sret does not restore SIE", "| 0x20 | ((next.mstatus & 0x20) >> 4);", "| 0x20;"),
    soc("mret keeps MPRV", "next.mstatus &= !0x2_0000;", ""),
    soc("sret keeps MPRV", "(next.mstatus & !0x2_0122)", "(next.mstatus & !0x0122)"),
    soc("a CSR that does not exist reads 0", READ_OR_SET, "if next.priv_mode < min_priv || (rs1 != 0 && ro) {"),
    soc("one CSR too many exists", "0x3B0..=0x3BF", "0x3B0..=0x3C0"),
    soc("MPP can hold 2", "if (m >> 11) & 3 == 2 { m & !0x1800 } else { m }", "m"),
    soc("mstatus has a field too many", "0x7E_19AA", "0x7E_39AA"),
    soc("mtvec can have a reserved mode", "if v & 2 != 0 { (v & !3) | (old & 3) } else { v }", "{ let _ = old; v }"),
    soc("satp can have an unsupported mode", "if matches!(v >> 60, SATP_MODE_BARE | SATP_MODE_SV39) { v } else { old }", "{ let _ = old; v }"),
    soc("mepc keeps its low bits", "self.mepc = legal_epc(v)", "self.mepc = v"),
    soc("sepc keeps its low bits", "self.sepc = legal_epc(v)", "self.sepc = v"),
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
    vm("a CSR that does not exist reads 0", "csr_exists(addr) && ", ""),
    vm("MPP can hold 2", "if (new >> 11) & 0b11 == 2 { new & !(0b11 << 11) } else { new }", "new"),
    vm("mret keeps MPRV", "self.mstatus &= !(1 << 17); // MPRV", ""),
    vm("mtvec can have a reserved mode", "if val & 0b10 != 0 { (val & !0b11) | (old & 0b11) } else { val }", "{ let _ = old; val }"),
    vm("satp can have an unsupported mode", "if matches!(val >> 60, 0 | 8) { val } else { old }", "{ let _ = old; val }"),
    vm("a store at the end of RAM writes a part of its bytes", "if !(0..width).all(|i| self.is_mapped(addr + i)) {", "if false {"),
    # Errors that the rules in compare.py or the programs once missed.
    *(
        soc(f"{name} accepts a CSR that does not exist", text, text.replace("!csr_exists(csr)", f"(f3 != {funct3} && !csr_exists(csr))"))
        for name, funct3, text in [("csrrw", 1, WRITE), ("csrrwi", 5, WRITE), ("csrrs", 2, READ_OR_SET), ("csrrc", 3, READ_OR_SET), ("csrrsi", 6, READ_OR_SET), ("csrrci", 7, READ_OR_SET)]
    ),
    soc("csrrsi and csrrci can write a read-only CSR", READ_OR_SET, READ_OR_SET.replace("&& ro", "&& ro && f3 < 6")),
    soc("the log of the UART holds 256 bytes", "UART_BUF_CAP: usize = 0x1_0000;", "UART_BUF_CAP: usize = 256;"),
    soc("a trap without a handler does not stop the machine", "self.trapped = true;", ""),
    soc("PMP does not protect the devices from M-mode", MMIO_PMP, f"(arch.priv_mode == PRIV_M && pa >> 12 == 0x10001) || {MMIO_PMP}"),
    core("PMP does not protect the devices from M-mode", MMIO_PMP, f"(arch.priv_mode == PRIV_M && pa >> 12 == 0x10001) || {MMIO_PMP}"),
    core("sepc keeps its low bits", "self.sepc = legal_epc(v)", "self.sepc = v"),
    core("stvec can have a reserved mode", "self.stvec = legal_tvec(self.stvec, v)", "self.stvec = v"),
    core("sstatus can set every bit", "self.mstatus = legal_mstatus(self.mstatus, merged);", "self.mstatus = merged;"),
    core("sscratch loses a bit", "self.sscratch = v,", "self.sscratch = v & !1,"),
    core("sret keeps MPRV", "(next.mstatus & !0x2_0122)", "(next.mstatus & !0x0122)"),
    core("a store to the zeroizer writes 1", f"{' ' * 52}pwrite = Some((slot, 8, 0));", "pwrite = Some((slot, 8, 1));"),
    stage3("csrrsi accepts a CSR that does not exist", READ_OR_SET, READ_OR_SET.replace("!csr_exists(csr)", "(f3 != 6 && !csr_exists(csr))")),
    stage3("csrrci accepts a CSR that does not exist", READ_OR_SET, READ_OR_SET.replace("!csr_exists(csr)", "(f3 != 7 && !csr_exists(csr))")),
    stage3("csrrsi stores every value in pmpcfg0", CSR_WRITE, f"if f3 == 6 && csr == CSR_PMPCFG0 {{ next.pmpcfg0 = nv }} else {{ {CSR_WRITE} }}"),
    stage3("csrrsi stores every value in mtvec", CSR_WRITE, f"if f3 == 6 && csr == CSR_MTVEC {{ next.mtvec = nv }} else {{ {CSR_WRITE} }}"),
    vm("PMP does not protect the UART", OVERFLOW, f"{OVERFLOW} if {UART_PAGE} {{ return Ok(()); }}"),
    vm("the UART sends another byte", "self.uart_tx.push(byte);", "self.uart_tx.push(byte ^ 1);"),
    vm("the UART loses the byte", "self.uart_tx.push(byte);", ""),
    vm("the UART is never ready", "5 => 0x60,", "5 => 0,"),
    vm("a register of the UART reads back wrongly", "0..=7 => self.uart_regs[reg_off],", "0..=7 => self.uart_regs[reg_off] ^ 1,"),
    vm("mret to S-mode keeps MPRV", "self.mstatus &= !(1 << 17); // MPRV", "if mpp != 1 { self.mstatus &= !(1 << 17); }"),
    vm("mret to S-mode clears MIE", "self.mstatus |= (mpie << 3) | (1 << 7);", "self.mstatus |= (if mpp == 1 { 0 } else { mpie } << 3) | (1 << 7);"),
    vm("mret to S-mode goes to 0", "next_pc = self.mepc & !0b11;", "next_pc = if mpp == 1 { 0 } else { self.mepc & !0b11 };"),
    vm(
        "add is wrong in U-mode if satp has a mode",
        "self.set_reg(rd, self.reg(rs1).wrapping_add(self.reg(rs2)));",
        "self.set_reg(rd, if self.priv_mode == PrivMode::User && self.satp >> 60 != 0 { 1 } else { self.reg(rs1).wrapping_add(self.reg(rs2)) });",
    ),
    vm("mscratch stores another value", "self.mscratch = val", "self.mscratch = val ^ 0xFF00"),
    vm("mie stores every bit", "self.mie = val & 0x888", "self.mie = val"),
    vm("mip can be written", "csr::MIP => {}", "csr::MIP => self.mip = val,"),
    vm(
        "the trap of subw changes mstatus",
        "Err(_) => return self.raise_trap(TrapCause::IllegalInstruction, word as u64),",
        "Err(_) => { if word & 0xFE00_707F == 0x4000_003B { self.mstatus ^= 8; } return self.raise_trap(TrapCause::IllegalInstruction, word as u64); }",
    ),
    vm("a trap without a handler does not write mcause", "self.mcause = cause as u64;", "if self.mtvec != 0 { self.mcause = cause as u64; }"),
    vm("a trap without a handler does not stop the machine", "if self.stopped.is_some() {", "if self.stopped == Some(HaltReason::MmodeWfi) {"),
    vm("a stopped machine still changes a register", "return self.stopped;\n        }\n        let pc", "self.regs[5] ^= 1;\n            return self.stopped;\n        }\n        let pc"),
]
