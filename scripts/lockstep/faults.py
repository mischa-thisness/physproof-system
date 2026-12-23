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
EMULATOR, DECODER = "metal/synth/vm-rv64-emu/src/exec.rs", "metal/tcb/vm-isa-rv64/src/decode.rs"


def soc(name: str, old: str, new: str) -> Fault:
    return Fault(name, "soc-wasm", SOC_WASM, old, new, ("lean-soc", "soc-wasm"), "soc-wasm")


def core(name: str, old: str, new: str) -> Fault:
    return Fault(name, "soc-wasm", SOC_WASM, old, new, ("lean-isa", "lean-soc"), "lean-soc")


def stage3(name: str, old: str, new: str) -> Fault:
    return Fault(name, "soc-wasm", SOC_WASM, old, new, ("lean-isa", "vm-rv64-emu"), "lean-isa")


def vm(name: str, old: str, new: str, file: str = EMULATOR) -> Fault:
    return Fault(name, "vm-rv64-emu", file, old, new, ("lean-isa", "vm-rv64-emu"), "vm-rv64-emu")


def decoder(name: str, old: str, new: str) -> Fault:
    return vm(name, old, new, DECODER)


READ_OR_SET = "if next.priv_mode < min_priv || (rs1 != 0 && ro) || !csr_exists(csr) {"
WRITE = "if next.priv_mode < min_priv || ro || !csr_exists(csr) {"
MMIO_PMP = "arch.pmp_allow_range_priv(arch.priv_mode, pa, width, acc.pmp_mask())"
CSR_WRITE = "next.write_csr(csr, nv);"
OVERFLOW = "let _end = addr.checked_add(width - 1).ok_or(fault)?;"
UART_PAGE = "(UART0_MMIO_BASE..UART0_MMIO_BASE + UART0_MMIO_SIZE).contains(&addr)"
EFFECTIVE = "if priv_mode == PRIV_M && mstatus & MSTATUS_MPRV != 0 { ((mstatus >> 11) & 3) as u8 } else { priv_mode }"
VIEW = "Self { priv_mode: effective_priv(self.priv_mode, self.mstatus), ..self.clone() }"
LOAD_VIEW = f"let view = next.data_view();\n{' ' * 36}match self.translate_stage3(&view, va, width, MemAccess::Read) {{"
STORE_VIEW = LOAD_VIEW.replace("Read", "Write")
LOAD_FAULT = "next.trap(CAUSE_LOAD_FAULT, self.access_fault_addr(&view, va, width, MemAccess::Read))"
STORE_FAULT = "next.trap(CAUSE_STORE_FAULT, self.access_fault_addr(&view, va, width, MemAccess::Write))"
LOAD_DEVICE = f"_ => {{ // 8-byte ld\n{' ' * 48}if view.priv_mode == PRIV_M"
LOAD_VAULT = f"vce = hw_vault_ce(next.priv_mode, pa, true);\n{' ' * 52}let raw = self.mem_u64(pa);"
MXR_READ = "(pte & PTE_R) != 0 || (mstatus & MSTATUS_MXR != 0 && (pte & PTE_X) != 0)"
S_WITH = "(priv_mode == PRIV_S && mstatus & MSTATUS_{} != 0)"  # `wfi`, `sfence.vma` and `sret` in S-mode
TABLE = "arch.pmp_allow_range_priv(PRIV_S, pte_addr{}, 8, PMP_R)"
LEAF = "!pte_allows_hw(arch.priv_mode, arch.mstatus, pte{}, acc)"
SPP_MODE = "if ((next.mstatus >> 8) & 1) != 0 { PRIV_S } else { PRIV_U }"
SFENCE = "if sfence_illegal(next.priv_mode, next.mstatus) {"
ZEROIZE = f"if next.priv_mode != PRIV_M {{\n{' ' * 36}next.trap(CAUSE_ILLEGAL_INSN, w as u64);\n{' ' * 32}}} else {{\n{' ' * 36}let slot"
SEND = f"self.uart_buf[self.uart_len] = self.pending_uart_byte;\n{' ' * 20}self.uart_len += 1;"
SOC_SATP, VM_SATP = "self.satp = legal_satp(self.satp, v)", "self.satp = legal_satp(self.satp, val)"
ASID = "0x0FFF_F000_0000_0000"
CSR_PRIV = "if csr == CSR_SATP && mstatus & MSTATUS_TVM != 0 {"
VM_CSR_PRIV = "(self.priv_mode == PrivMode::Machine || min_priv == 0)"
LOCKED_NEXT, VM_LOCKED_NEXT = "(cfg(idx + 1) & 0x98) == 0x88", "(next_cfg & (0b11 << 3)) == PMP_A_TOR"
OP, OP_32 = (f"let res = match (f3, f7) {{\n{' ' * 32}(0, 0x00) => Some({a}" for a in ("a.wrapping_add(b)", "(a32.wrapping_add(b32) as"))
IN_RAM = "8, PMP_R) && in_dram_range(pte_addr{}, 8)) {{"
RESERVED = "(pte{0} & PTE_V) == 0 || pte_reserved(pte{0})"
CHECK_ENTRY = "return pmp_check_cfg(priv_mode, cfg, access_mask);"
ENTRY_MATCHES, VM_ENTRY_MATCHES = "if pmp_entry_match(cfg, prev_addr, cur_addr, paddr) {", "PMP_A_TOR => {"
ENTRY_LOCKED, VM_ENTRY_LOCKED = "(cfg(idx) & PMP_L) != 0 ||", "if (cfg & PMP_L) != 0 {\n                    return;"
NO_RAM = "if !in_dram_range(pc_pa, 4) {"
NO_HANDLER = "        if self.mtvec == 0 {\n            self.trapped = true;"
# The results of the M extension, with the lines around them.
SIGNED = "(a as i64 as i128).wrapping_mul(b as i64 as i128)"
MIXED = "(a as i64 as i128).wrapping_mul(b as u128 as i128)"
RESULT = "\n" + " " * 36
DIVW = f"(a32 as i32) / (b32 as i32){RESULT}}};{RESULT}Some((r32 as i64) as u64)"
DIVUW = "let r32: u32 = if b32 == 0 { u32::MAX } else { a32 / b32 };"
REMUW = "let r32: u32 = if b32 == 0 { a32 } else { a32 % b32 };"
EXTEND = f"{RESULT}Some((r32 as i32 as i64) as u64)"
ROUND_DOWN = "if r != 0 && (r < 0) != ((b as i64) < 0)"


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
    soc("S-mode reads pages of U-mode without SUM", "MemAccess::Read | MemAccess::Write => mstatus & MSTATUS_SUM != 0 || !is_u,", "MemAccess::Read | MemAccess::Write => true,"),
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
    soc("mret keeps MPRV", "next.mstatus &= !MSTATUS_MPRV;", ""),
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
        "if priv_mode == PrivMode::Machine && (cfg & PMP_L) == 0 {",
        "if priv_mode == PrivMode::Machine {",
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
    vm("mret keeps MPRV", "self.mstatus &= !MSTATUS_MPRV;", ""),
    vm("mtvec can have a reserved mode", "if val & 0b10 != 0 { (val & !0b11) | (old & 0b11) } else { val }", "{ let _ = old; val }"),
    vm("satp can have an unsupported mode", "if matches!(val >> 60, 0 | 8) { val } else { old }", "{ let _ = old; val }"),
    vm("a store at the end of RAM writes a part of its bytes", "if !(0..width).all(|i| self.is_mapped(addr + i)) {", "if false {"),
    # MPRV: loads and stores in M-mode have the rights of the mode in MPP.
    soc("MPRV has no effect", EFFECTIVE, "{ let _ = mstatus; priv_mode }"),
    core("MPRV has no effect", EFFECTIVE, "{ let _ = mstatus; priv_mode }"),
    soc("MPRV gives the rights of U-mode for MPP = 1", EFFECTIVE, EFFECTIVE.replace("((mstatus >> 11) & 3) as u8", "if (mstatus >> 11) & 3 == 3 { PRIV_M } else { PRIV_U }")),
    soc("MPRV has an effect on a fetch", "translate_stage3(&self.arch, self.arch.pc, 4, MemAccess::Exec)", "translate_stage3(&self.arch.data_view(), self.arch.pc, 4, MemAccess::Exec)"),
    soc("MPRV has no effect on a load", LOAD_VIEW, LOAD_VIEW.replace("data_view", "clone")),
    soc("MPRV has no effect on a store", STORE_VIEW, STORE_VIEW.replace("data_view", "clone")),
    soc("MPRV does not translate", VIEW, VIEW.replace("..", "satp: if self.priv_mode == PRIV_M { 0 } else { self.satp }, ..")),
    soc(
        "MPRV does not change PMP",
        VIEW,
        "{ let mut view = Self { priv_mode: effective_priv(self.priv_mode, self.mstatus), ..self.clone() }; "
        "if self.mstatus & MSTATUS_MPRV != 0 { view.pmpcfg0 = 0x0F; view.pmpaddr[0] = 1 << 53; } view }",
    ),
    soc("a page-table walk is not counted under MPRV", "if effective_priv(self.priv_mode, self.mstatus) != PRIV_M", "if self.priv_mode != PRIV_M"),
    soc("an access across a page is not refused under MPRV", "if arch.crosses_page_sv39(va, width) {", "if arch.mstatus & MSTATUS_MPRV == 0 && arch.crosses_page_sv39(va, width) {"),
    *(
        fault(f"{name} at the mode of the machine under MPRV", old, old.replace("view.", "next."))
        for fault in (soc, core)
        for name, old in [
            ("a load from a device looks", LOAD_DEVICE), ("a store to a device looks", "} else if view.priv_mode == PRIV_M && in_soc_mmio(pa)"),
            ("the zeroizer looks", "view.priv_mode == PRIV_M && pa == VAULT_ZEROIZE_ADDR"),
        ]
    ),
    soc("the vault looks at the mode in MPP", LOAD_VAULT, LOAD_VAULT.replace("next.", "view.")),
    core("the vault looks at the mode in MPP", LOAD_VAULT, LOAD_VAULT.replace("next.", "view.")),
    # MXR: a load may read a page that can only be executed.
    soc("MXR has no effect", MXR_READ, "(pte & PTE_R) != 0"),
    core("MXR has no effect", MXR_READ, "(pte & PTE_R) != 0"),
    soc("a load reads every executable page", MXR_READ, "(pte & (PTE_R | PTE_X)) != 0"),
    soc("MXR allows stores", "(pte & PTE_R) != 0 && (pte & PTE_W) != 0,", "(pte & PTE_W) != 0 || (mstatus & MSTATUS_MXR != 0 && (pte & PTE_X) != 0),"),
    soc("MXR allows fetches from a readable page", "MemAccess::Exec => (pte & PTE_X) != 0,", f"MemAccess::Exec => (pte & PTE_X) != 0 || {MXR_READ},"),
    # TVM, TW and TSR refuse instructions in S-mode.
    soc("TVM does not protect satp", "if csr == CSR_SATP && mstatus & MSTATUS_TVM != 0 {", "if csr == CSR_SATP && mstatus & MSTATUS_TVM == 1 {"),
    soc("TVM protects every CSR of S-mode", "if csr == CSR_SATP && mstatus & MSTATUS_TVM != 0 {", "if mstatus & MSTATUS_TVM != 0 {"),
    soc("TVM protects satp from M-mode", "mstatus & MSTATUS_TVM != 0 { PRIV_M }", "mstatus & MSTATUS_TVM != 0 { PRIV_M + 1 }"),
    *(
        soc(f"{bit} {effect}", f"priv_mode == PRIV_U || {S_WITH.format(bit)}", new)
        for bit, name in (("TVM", "sfence.vma"), ("TW", "wfi"), ("TSR", "sret"))
        for effect, new in (
            (f"does not refuse {name}", "{ let _ = mstatus; priv_mode == PRIV_U }"),
            (f"refuses {name} in M-mode", f"priv_mode == PRIV_U || mstatus & MSTATUS_{bit} != 0"),
        )
    ),
    # CSRs that hold a value, and CSRs that are constant 0.
    soc("mscratch loses a bit", "CSR_MSCRATCH => self.mscratch = v,", "CSR_MSCRATCH => self.mscratch = v & !1,"),
    soc("menvcfg stores every bit", "self.menvcfg = v & ENVCFG_MASK", "self.menvcfg = v"),
    stage3("menvcfg stores every bit", "self.menvcfg = v & ENVCFG_MASK", "self.menvcfg = v"),
    soc("a write to senvcfg changes menvcfg", "self.senvcfg = v & ENVCFG_MASK", "self.menvcfg = v & ENVCFG_MASK"),
    soc("a write to mie changes mscratch", "CSR_MSCRATCH => self.mscratch = v,", "CSR_MSCRATCH | 0x304 => self.mscratch = v,"),
    soc("medeleg reads mscratch", "CSR_MSCRATCH => self.mscratch,", "CSR_MSCRATCH | 0x302 => self.mscratch,"),
    soc("misa does not report M", "0x8000_0000_0014_1100", "0x8000_0000_0014_0100"),
    stage3("misa does not report M", "0x8000_0000_0014_1100", "0x8000_0000_0014_0100"),
    stage3("sepc keeps its low bits", "self.sepc = legal_epc(v)", "self.sepc = v"),
    stage3("sstatus shows every bit", "CSR_SSTATUS => self.mstatus & SSTATUS_MASK,", "CSR_SSTATUS => self.mstatus,"),
    stage3("sret keeps MPRV", "(next.mstatus & !0x2_0122)", "(next.mstatus & !0x0122)"),
    vm("misa reads I", "csr::MEPC => self.mepc,", "csr::MEPC => self.mepc,\n            0x301 => 1 << 8,"),
    vm("sstatus shows mstatus", "csr::MSTATUS => self.mstatus,", "csr::MSTATUS | 0x100 => self.mstatus,"),
    vm("a write to sepc changes mepc", "csr::MEPC => self.mepc = val & !0b11,", "csr::MEPC | 0x141 => self.mepc = val & !0b11,"),
    vm("a write to mie changes mscratch", "csr::MSCRATCH => self.mscratch = val,", "csr::MSCRATCH | 0x304 => self.mscratch = val,"),
    vm("mideleg reads mscratch", "csr::MSCRATCH => self.mscratch,", "csr::MSCRATCH | 0x303 => self.mscratch,"),
    # The counters. A trace does not have them, so they show only when a program reads them.
    soc("minstret counts a step that traps", "self.instret_off = self.instret_off.wrapping_sub(1);", ""),
    soc("a write to minstret counts itself", "v.wrapping_sub(self.mcycle).wrapping_sub(1)", "v.wrapping_sub(self.mcycle)"),
    soc("a write to mcycle does not count itself", "self.cycle_off = v.wrapping_sub(self.mcycle),", "self.cycle_off = v.wrapping_sub(self.mcycle).wrapping_sub(1),"),
    soc("a write to mcycle has no effect", "self.cycle_off = v.wrapping_sub(self.mcycle),", "{}"),
    soc("a write to minstret changes mcycle", "CSR_MINSTRET => self.instret_off = ", "CSR_MINSTRET => self.cycle_off = "),
    stage3("a write to minstret has no effect", "self.instret_off = v.wrapping_sub(self.mcycle).wrapping_sub(1),", "{}"),
    vm("minstret counts a step that traps", "self.instret_off = self.instret_off.wrapping_sub(1);", ""),
    vm("a write to minstret counts itself", "val.wrapping_sub(self.cycles).wrapping_sub(1)", "val.wrapping_sub(self.cycles)"),
    vm("a write to mcycle does not count itself", "self.cycle_off = val.wrapping_sub(self.cycles),", "self.cycle_off = val.wrapping_sub(self.cycles).wrapping_sub(1),"),
    # A trap with `mtvec` = 0. Only the emulator stops.
    soc("a trap without a handler stops the machine", "stopped`.\n        if self.arch.halted {", "stopped`.\n        if self.arch.halted || self.arch.trapped {"),
    soc("a trap without a handler does not set the flag", "self.trapped = true;", ""),
    soc("a trap without a handler keeps the mode", "self.priv_mode = PRIV_M;\n", "if self.mtvec != 0 { self.priv_mode = PRIV_M; }\n"),
    soc("a trap without a handler keeps MIE", NO_HANDLER, f"{NO_HANDLER}\n            self.mstatus |= (self.mstatus & 0x80) >> 4;"),
    stage3("a trap without a handler keeps MIE", NO_HANDLER, f"{NO_HANDLER}\n            self.mstatus |= (self.mstatus & 0x80) >> 4;"),
    stage3("a trap without a handler goes to the reset address", NO_HANDLER, f"{NO_HANDLER}\n            self.pc = RESET_PC;"),
    # `mtval` of an access of which PMP refuses a part.
    soc("mtval of a load is the address of the access", LOAD_FAULT, "next.trap(CAUSE_LOAD_FAULT, va)"),
    core("mtval of a load is the address of the access", LOAD_FAULT, "next.trap(CAUSE_LOAD_FAULT, va)"),
    soc("mtval of a store is the address of the access", STORE_FAULT, "next.trap(CAUSE_STORE_FAULT, va)"),
    soc("mtval of an aligned access is the address of a part", "if va & (width - 1) == 0 {", "if false {"),
    soc("mtval is a physical address", "va.wrapping_add((0..width).find(refused)", "pa.wrapping_add((0..width).find(refused)"),
    soc("mtval of an access over the end of RAM is the address of a part", "TransResult::Ok(pa) if in_dram_range(pa, width) => {", "TransResult::Ok(pa) => {"),
    soc("mtval looks at the permission to read", "pa.wrapping_add(*i), acc.pmp_mask())", "pa.wrapping_add(*i), PMP_R)"),
    soc("mtval looks at the mode of the machine", "!arch.pmp_allow_priv(arch.priv_mode, pa.wrapping_add(*i)", "!arch.pmp_allow_priv(self.arch.priv_mode, pa.wrapping_add(*i)"),
    vm("mtval is the address of the access", "bytes.find(|&a| !self.check_pmp_byte(a, kind)).unwrap_or(addr)", "{ let _ = (&mut bytes, kind); addr }"),
    vm("mtval of an aligned access is the address of a part", "if addr % width == 0 || ", "if "),
    vm("mtval of an access over the end of RAM is the address of a part", "|| !bytes.clone().all(|a| self.peek_ram(a).is_some())", ""),
    vm("MPRV has no effect", "let mprv = kind != AccessKind::Exec && ", "let mprv = false && "),
    vm("MPRV has an effect on a fetch", "let mprv = kind != AccessKind::Exec && ", "let _ = kind;\n        let mprv = "),
    vm("MPRV gives the rights of U-mode for MPP = 3", "mprv && (self.mstatus >> 11) & 0b11 != 3 {", "mprv {"),
    # The M extension. Each of these gives the right result for most operands.
    soc("mulh takes rs2 as unsigned", f"(1, 0x01) => Some((({SIGNED})", f"(1, 0x01) => Some((({MIXED})"),
    soc("mulhsu takes rs2 as signed", f"(2, 0x01) => Some((({MIXED})", f"(2, 0x01) => Some((({SIGNED})"),
    soc("mulhsu takes rs1 as unsigned", MIXED, "(a as i128).wrapping_mul(b as i128)"),
    soc("mulhsu exchanges its operands", MIXED, "(b as i64 as i128).wrapping_mul(a as u128 as i128)"),
    soc("mulw does not extend the sign", "Some((a32.wrapping_mul(b32) as i32 as i64) as u64)", "Some(a32.wrapping_mul(b32) as u64)"),
    soc("div rounds down", "((a as i64) / (b as i64)) as u64", f"{{ let (q, r) = ((a as i64) / (b as i64), (a as i64) % (b as i64)); ({ROUND_DOWN} {{ q - 1 }} else {{ q }}) as u64 }}"),
    soc("rem has the sign of the divisor", "((a as i64) % (b as i64)) as u64", f"{{ let r = (a as i64) % (b as i64); ({ROUND_DOWN} {{ r + b as i64 }} else {{ r }}) as u64 }}"),
    soc("the remainder of the smallest number by -1 is the number", f"&& b == u64::MAX {{{RESULT}0\n", f"&& b == u64::MAX {{{RESULT}a\n"),
    soc("divw does not extend the sign", DIVW, DIVW.replace("r32 as i64", "r32 as u32")),
    soc("divw divides 64 bits", "(a32 as i32) / (b32 as i32)", "(next.r(rs1) as i64).wrapping_div(next.r(rs2) as i64) as i32"),
    soc("divw of the smallest number by -1 is 0", f"a32 as i32{RESULT}}} else {{{RESULT}    (a32 as i32) /", f"0{RESULT}}} else {{{RESULT}    (a32 as i32) /"),
    soc("remw by 0 is 0", f"a32 as i32{RESULT}}} else if", f"0{RESULT}}} else if"),
    soc(
        "remw has the sign of the divisor",
        "(a32 as i32) % (b32 as i32)",
        f"{{ let (r, b) = ((a32 as i32) % (b32 as i32), b32 as i32 as i64); {ROUND_DOWN} {{ r + b32 as i32 }} else {{ r }} }}",
    ),
    soc("divuw does not extend the sign", DIVUW + EXTEND, f"{DIVUW}{RESULT}Some(r32 as u64)"),
    soc("divuw extends the sign only for a division by 0", DIVUW + EXTEND, f"{DIVUW}{RESULT}Some(if b32 == 0 {{ u64::MAX }} else {{ r32 as u64 }})"),
    soc("divuw does not extend the sign for a division by 0", DIVUW + EXTEND, f"{DIVUW}{RESULT}Some(if b32 == 0 {{ r32 as u64 }} else {{ (r32 as i32 as i64) as u64 }})"),
    soc("divuw divides 64 bits", DIVUW, DIVUW.replace("a32 / b32", "(next.r(rs1) / next.r(rs2)) as u32")),
    soc("divuw looks at 64 bits for 0", DIVUW, "let r32: u32 = if next.r(rs2) == 0 { u32::MAX } else { a32.checked_div(b32).unwrap_or(0) };"),
    soc("remuw does not extend the sign", REMUW + EXTEND, f"{REMUW}{RESULT}Some(r32 as u64)"),
    soc("remuw extends the sign only for a division by 0", REMUW + EXTEND, f"{REMUW}{RESULT}Some(if b32 == 0 {{ (r32 as i32 as i64) as u64 }} else {{ r32 as u64 }})"),
    soc("remuw divides 64 bits", REMUW, REMUW.replace("a32 % b32", "(next.r(rs1) % next.r(rs2)) as u32")),
    # Errors that the rules in compare.py or the programs once missed.
    *(
        soc(f"{name} accepts a CSR that does not exist", text, text.replace("!csr_exists(csr)", f"(f3 != {funct3} && !csr_exists(csr))"))
        for name, funct3, text in [("csrrw", 1, WRITE), ("csrrwi", 5, WRITE), ("csrrs", 2, READ_OR_SET), ("csrrc", 3, READ_OR_SET), ("csrrsi", 6, READ_OR_SET), ("csrrci", 7, READ_OR_SET)]
    ),
    soc("csrrsi and csrrci can write a read-only CSR", READ_OR_SET, READ_OR_SET.replace("&& ro", "&& ro && f3 < 6")),
    soc("the log of the UART holds 256 bytes", "UART_BUF_CAP: usize = 0x1_0000;", "UART_BUF_CAP: usize = 256;"),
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
    vm("mret to S-mode keeps MPRV", "self.mstatus &= !MSTATUS_MPRV;", "if mpp != 1 { self.mstatus &= !MSTATUS_MPRV; }"),
    vm("mret to S-mode clears MIE", "self.mstatus |= (mpie << 3) | (1 << 7);", "self.mstatus |= (if mpp == 1 { 0 } else { mpie } << 3) | (1 << 7);"),
    vm("mret to S-mode goes to 0", "next_pc = self.mepc & !0b11;", "next_pc = if mpp == 1 { 0 } else { self.mepc & !0b11 };"),
    vm(
        "add is wrong in U-mode if satp has a mode",
        "self.set_reg(rd, self.reg(rs1).wrapping_add(self.reg(rs2)));",
        "self.set_reg(rd, if self.priv_mode == PrivMode::User && self.satp >> 60 != 0 { 1 } else { self.reg(rs1).wrapping_add(self.reg(rs2)) });",
    ),
    vm("mscratch stores another value", "self.mscratch = val", "self.mscratch = val ^ 0xFF00"),
    vm(
        "the trap of subw changes mstatus",
        "Err(_) => return self.raise_trap(TrapCause::IllegalInstruction, word as u64),",
        "Err(_) => { if word & 0xFE00_707F == 0x4000_003B { self.mstatus ^= 8; } return self.raise_trap(TrapCause::IllegalInstruction, word as u64); }",
    ),
    vm("a trap without a handler does not write mcause", "self.mcause = cause as u64;", "if self.mtvec != 0 { self.mcause = cause as u64; }"),
    vm("a trap without a handler does not stop the machine", "if self.stopped.is_some() {", "if self.stopped == Some(HaltReason::MmodeWfi) {"),
    *(
        fault(f"the UART sends {what}", SEND, f"for b in [{first}, self.pending_uart_byte] {{ self.uart_buf[self.uart_len] = b; self.uart_len += 1; }}")
        for fault in (soc, core)
        for what, first in (("each byte twice", "self.pending_uart_byte"), ("0 before each byte", "0"))
    ),
    vm("the UART sends each byte twice", "self.uart_tx.push(byte);", "self.uart_tx.push(byte); self.uart_tx.push(byte);"),
    # `sret` in S-mode with SPP = 1, and SPP after an `mret`.
    soc("sret from S-mode enters U-mode", SPP_MODE, SPP_MODE.replace("!= 0 {", "!= 0 && next.priv_mode == PRIV_M {")),
    soc("TSR has no effect if SPP = 1", S_WITH.format("TSR"), "(priv_mode == PRIV_S && mstatus & (MSTATUS_TSR | 0x100) == MSTATUS_TSR)"),
    soc("mret to S-mode clears SPP", "next.priv_mode = mpp;", "if mpp == PRIV_S { next.mstatus &= !0x100; } next.priv_mode = mpp;"),
    # The rights of a page are checked at each level.
    *(
        fault(f"{bit} has no effect on a page of {size}", LEAF.format(level), LEAF.format(level).replace("arch.mstatus", f"arch.mstatus & !MSTATUS_{bit}"))
        for fault in (soc, core)
        for bit in ("MXR", "SUM")
        for level, size in ((2, "1 GiB"), (1, "2 MiB"))
    ),
    # `sfence.vma` with rs2.
    soc("sfence.vma with rs2 is illegal", SFENCE, "if sfence_illegal(next.priv_mode, next.mstatus) || rs2 != 0 {"),
    soc("sfence.vma with rs2 ignores TVM", SFENCE, "if sfence_illegal(next.priv_mode, if rs2 == 0 { next.mstatus } else { 0 }) {"),
    # M-mode with MPRV.
    *(
        soc(f"the table of level {level} is read with the rights of M-mode under MPRV", TABLE.format(level), TABLE.format(level).replace("PRIV_S", "self.arch.priv_mode.max(PRIV_S)"))
        for level in range(3)
    ),
    soc("sfence.vma has the rights of the mode in MPP", SFENCE, "if sfence_illegal(effective_priv(next.priv_mode, next.mstatus), next.mstatus) {"),
    soc("pp.zeroize has the rights of the mode in MPP", ZEROIZE, ZEROIZE.replace("next.priv_mode", "effective_priv(next.priv_mode, next.mstatus)")),
    soc("csrrsi and csrrci write with the immediate 0", "if rs1 != 0 {", "if rs1 != 0 || f3 >= 6 {"),
    # The ASID in `satp`.
    soc("satp has no ASID", SOC_SATP, f"{SOC_SATP} & !{ASID}"),
    core("satp has no ASID", SOC_SATP, f"{SOC_SATP} & !{ASID}"),
    vm("satp has no ASID", VM_SATP, f"{VM_SATP} & !{ASID}"),
    soc("the ASID is a part of the address of the root table", "(arch.satp & 0x0FFF_FFFF_FFFF) << 12", "(arch.satp & 0x0FFF_FFFF_FFFF_FFFF) << 12"),
    vm("a stopped machine still changes a register", "return self.stopped;\n        }\n        let pc", "self.regs[5] ^= 1;\n            return self.stopped;\n        }\n        let pc"),
    # The fields of `mstatus` that a trap, `mret` and `sret` move, and the registers for traps to S-mode.
    soc("sret does not clear SIE", "(next.mstatus & !0x2_0122)", "(next.mstatus & !0x2_0120)"),
    soc("mret does not clear MIE", "(next.mstatus & !0x1888) | 0x80 | ((next", "(next.mstatus & !0x1880) | 0x80 | ((next"),
    vm("mret does not clear MIE", "MPP = U(0)\n                self.mstatus &= !((1 << 3) | ", "MPP = U(0)\n                self.mstatus &= !("),
    vm("mret clears SIE", "MPP = U(0)\n                self.mstatus &= !(", "MPP = U(0)\n                self.mstatus &= !((1 << 1) | "),
    soc("a trap from U-mode goes to stvec", "self.pc = self.mtvec & !3;", "self.pc = if self.stvec != 0 && (self.mstatus >> 11) & 3 == 0 { self.stvec } else { self.mtvec } & !3;"),
    # The rights that a CSR needs.
    *(
        soc(f"{who} may use the CSR {csr:#x}", CSR_PRIV, f"if csr == {csr:#x} {{ {mode} }} else {CSR_PRIV}")
        for who, mode, csrs in (("S-mode", "PRIV_S", (0x303, 0x305, 0x306, 0x344, 0xF14)), ("U-mode", "PRIV_U", (0x104, 0x144)))
        for csr in csrs
    ),
    *(vm(f"U-mode may use the CSR {csr:#x}", VM_CSR_PRIV, f"{VM_CSR_PRIV[:-1]} || addr == {csr:#x})") for csr in (0x100, 0x144, 0x305, 0x33F, 0xF14)),
    # Words that are no instruction.
    soc("a branch with funct3 2 is beq", "0 => Some(a == b),", "0 | 2 => Some(a == b),"),
    soc("a load with funct3 7 is ld", "3 => Some((8, false)),", "3 | 7 => Some((8, false)),"),
    soc("a store with funct3 6 is sd", "3 => Some(8),", "3 | 6 => Some(8),"),
    soc("addiw also has funct3 2", "0 => Some((a32.wrapping_add(imm_i as u32)", "0 | 2 => Some((a32.wrapping_add(imm_i as u32)"),
    soc("slliw ignores bit 25", "1 if f7 == 0x00 => Some(((a32 << sh5) as i32", "1 if f7 & 0x7E == 0x00 => Some(((a32 << sh5) as i32"),
    soc("slli ignores bit 30", "1 if hi6 == 0 => Some(a << sh)", "1 if hi6 & 0x2F == 0 => Some(a << sh)"),
    soc("srai ignores bit 31", "5 if hi6 == 0x10", "5 if hi6 & 0x1F == 0x10"),
    *(
        soc(f"{name} instructions ignore {what}", text, f"let f7 = f7 & {mask:#x};\n{' ' * 28}{text}")
        for name, text in (("OP", OP), ("OP-32", OP_32))
        for what, mask in (("bit 31", 0x3F), ("the bits 27 to 29", 0x63))
    ),
    soc("sinval.vma is sfence.vma", "f7 == 0b0001001 && rd == 0", "f7 & 0x7D == 0b0001001 && rd == 0"),
    soc("wrs.nto is wfi", "w == 0x1050_0073 {", "w == 0x1050_0073 || w == 0x00D0_0073 {"),
    soc("uret is sret", "w == 0x1020_0073 {", "w == 0x1020_0073 || w == 0x0020_0073 {"),
    soc("mnret is mret", "w == 0x3020_0073 {", "w == 0x3020_0073 || w == 0x7020_0073 {"),
    decoder("jalr also has funct3 1", "OP_JALR if funct3 == 0 =>", "OP_JALR if funct3 <= 1 =>"),
    decoder("a branch with funct3 3 is bne", "0b001 => Ok(Instruction::Bne {", "0b001 | 0b011 => Ok(Instruction::Bne {"),
    decoder("a load with funct3 7 is ld", "0b011 => Ok(Instruction::Ld {", "0b011 | 0b111 => Ok(Instruction::Ld {"),
    decoder("a store with funct3 4 is sd", "0b011 => Ok(Instruction::Sd {", "0b011 | 0b100 => Ok(Instruction::Sd {"),
    decoder("slli ignores bit 26", "0b001 if funct6 == 0b00_0000", "0b001 if funct6 & 0x3E == 0b00_0000"),
    decoder("srai ignores bit 31", "0b101 if funct6 == 0b01_0000", "0b101 if funct6 & 0x1F == 0b01_0000"),
    decoder("OP instructions ignore bit 29", "OP_OP => match (funct7, funct3) {", "OP_OP => match (funct7 & 0x6F, funct3) {"),
    decoder("addw ignores bit 31", "OP_OP_32 if funct7 == 0b000_0000 &&", "OP_OP_32 if funct7 & 0x3F == 0b000_0000 &&"),
    decoder("addiw also has funct3 6", "OP_IMM_32 if funct3 == 0b000", "OP_IMM_32 if funct3 & 1 == 0"),
    decoder("a SYSTEM instruction with funct3 4 is csrrs", "0b010 => Ok(Instruction::Csrrs {", "0b010 | 0b100 => Ok(Instruction::Csrrs {"),
    decoder("uret is mret", "0x3020_0073 =>", "0x3020_0073 | 0x0020_0073 =>"),
    decoder("wrs.nto is wfi", "0x1050_0073 =>", "0x1050_0073 | 0x00D0_0073 =>"),
    decoder("the atomic instructions do nothing", "OP_OP_32 => Err(", "0x2F => Ok(Instruction::Fence),\n        OP_OP_32 => Err("),
    # Page tables in unusual places, and entries that end a walk.
    *(
        fault
        for level in range(3)
        for fault in (
            soc(f"a table of level {level} outside RAM is a page fault", IN_RAM.format(level), f"8, PMP_R)) {{ TransResult::AccessFault }} else if !in_dram_range(pte_addr{level}, 8) {{ TransResult::PageFault }} else if false {{"),
            soc(f"each byte of an entry of level {level} has its own PMP check", TABLE.format(level), f"(0..8).all(|i| arch.pmp_allow_priv(PRIV_S, pte_addr{level} + i, PMP_R))"),
            soc(f"a table of level {level} in the vault reads 0", f"= self.mem_u64(pte_addr{level});", f"= if in_vault(pte_addr{level}) {{ 0 }} else {{ self.mem_u64(pte_addr{level}) }};"),
        )
    ),
    soc("a fetch does not need A in a page of 4 KiB", LEAF.format(0), LEAF.format(0).replace("pte0", "pte0 | if acc == MemAccess::Exec { PTE_A } else { 0 }")),
    soc("a megapage need not be aligned for a fetch", "if (ppn & 0x1FF) != 0 ||", "if (acc != MemAccess::Exec && (ppn & 0x1FF) != 0) ||"),
    soc("only the low 9 bits of the address of a gigapage are checked", "if (ppn & 0x3_FFFF) != 0 ||", "if (ppn & 0x1FF) != 0 ||"),
    soc("a fetch from an address that is not canonical is an access fault", "} else if !is_canonical_sv39(va) {", "} else if !is_canonical_sv39(va) && acc == MemAccess::Exec {\n TransResult::AccessFault\n } else if !is_canonical_sv39(va) {"),
    soc("a fetch ignores the reserved bits of an entry of level 1", RESERVED.format(1), "(pte1 & PTE_V) == 0 || (acc != MemAccess::Exec && pte_reserved(pte1))"),
    soc("U-mode ignores V in an entry of level 1 for a fetch", RESERVED.format(1), "((pte1 & PTE_V) == 0 && (arch.priv_mode != PRIV_U || acc != MemAccess::Exec)) || pte_reserved(pte1)"),
    *(soc(f"PMP does not protect a table of level {level} from a fetch in S-mode", TABLE.format(level), f"({TABLE.format(level)} || (arch.priv_mode == PRIV_S && acc == MemAccess::Exec))") for level in (0, 1)),
    soc("U-mode executes a page of 4 KiB without X", LEAF.format(0), LEAF.format(0).replace("pte0", "pte0 | if arch.priv_mode == PRIV_U && acc == MemAccess::Exec { PTE_X } else { 0 }")),
    soc("S-mode executes a page of 2 MiB without A", LEAF.format(1), LEAF.format(1).replace("pte1", "pte1 | if arch.priv_mode == PRIV_S && acc == MemAccess::Exec { PTE_A } else { 0 }")),
    # Physical addresses above 16 GiB.
    soc("the address of the root table has 34 bits", "(arch.satp & 0x0FFF_FFFF_FFFF) << 12", "(arch.satp & 0x003F_FFFF) << 12"),
    soc("the address of a table of level 0 has 34 bits", "((pte1 >> 10) & 0x0FFF_FFFF_FFFF) << 12", "((pte1 >> 10) & 0x003F_FFFF) << 12"),
    soc("the address of a megapage has 34 bits", "((ppn << 12) & !0x1F_FFFF)", "((ppn << 12) & 0x3_FFE0_0000)"),
    soc("the address of a gigapage has 34 bits", "((ppn << 12) & !0x3FFF_FFFF)", "((ppn << 12) & 0x3_C000_0000)"),
    soc("mtval of a refused access is found with the mode of the machine", "match self.translate_stage3(arch, va, 1, acc) {", "match self.translate_stage3(&self.arch, va, 1, acc) {"),
    soc("a crossing looks at PMP in the mode of the machine", "if arch.pmp_allow_priv(arch.priv_mode, pa, acc.pmp_mask()) {", "if arch.pmp_allow_priv(self.arch.priv_mode, pa, acc.pmp_mask()) {"),
    # Locked PMP entries of each kind.
    soc("the last PMP entry is not locked", ENTRY_LOCKED, "(idx < 7 && cfg(idx) & PMP_L != 0) ||"),
    soc("a locked NA4 entry locks the address below", LOCKED_NEXT, f"{LOCKED_NEXT} || (cfg(idx + 1) & 0x98) == 0x90"),
    soc("a locked pmpcfg byte can be written if the entry is off", "let res_b = if (old_b & PMP_L) != 0 {", "let res_b = if (old_b & PMP_L) != 0 && old_b & 0x18 != 0 {"),
    vm("the last PMP entry is not locked", VM_ENTRY_LOCKED, "if idx < 7 && (cfg & PMP_L) != 0 {\n                    return;"),
    vm("a locked NA4 entry locks the address below", VM_LOCKED_NEXT, "matches!(next_cfg & (0b11 << 3), PMP_A_TOR | PMP_A_NA4)"),
    vm("a locked pmpcfg byte can be written if the entry is off", "if (old_cfg & PMP_L) != 0 {", "if (old_cfg & PMP_L) != 0 && old_cfg & 0x18 != 0 {"),
    # Every kind of PMP entry in every mode and at every place.
    *(
        soc(f"{what} is ignored in {mode} for a fetch", CHECK_ENTRY, f"if priv_mode == PRIV_{mode[0]} && access_mask == PMP_X && cfg & 0x98 == {cfg:#x} {{ return true; }} {CHECK_ENTRY}")
        for what, cfg, mode in (("an NA4 entry", 0x10, "U-mode"), ("a NAPOT entry", 0x18, "S-mode"), ("a locked NA4 entry", 0x90, "S-mode"), ("a locked NAPOT entry", 0x98, "M-mode"))
    ),
    *(soc(f"the last entry has no effect as {name}", ENTRY_MATCHES, f"if !(i == 7 && cfg & 0x18 == {kind}) && {ENTRY_MATCHES[3:]}") for name, kind in (("TOR", 8), ("NA4", 16))),
    vm("the last entry has no effect as TOR", VM_ENTRY_MATCHES, "PMP_A_TOR if idx == 7 => false,\n            PMP_A_TOR => {"),
    *(
        fault
        for i, name, kind in ((3, "TOR", 8), (4, "NA4", 16), (6, "NAPOT", 24))
        for fault in (
            soc(f"entry {i} does not lock its address as {name}", ENTRY_LOCKED, f"((cfg(idx) & PMP_L) != 0 && !(idx == {i} && cfg(idx) & 0x18 == {kind})) ||"),
            soc(f"entry {i} does not lock its rights as {name}", "let res_b = if (old_b & PMP_L) != 0 {", f"let res_b = if (old_b & PMP_L) != 0 && !(i == {i} && old_b & 0x18 == {kind}) {{"),
            vm(f"entry {i} does not lock its address as {name}", VM_ENTRY_LOCKED, f"if (cfg & PMP_L) != 0 && !(idx == {i} && cfg & 0x18 == {kind}) {{\n                    return;"),
        )
    ),
    *(soc(f"a locked TOR entry {i} does not lock the address below", LOCKED_NEXT, f"(idx != {i - 1} && {LOCKED_NEXT})") for i in (3, 6)),
    # Every CSR instruction with every register.
    *(soc(f"{name} does not change {csr}", "next.write_csr(csr, nw);", f"if !(csr == {number:#x} && f3 == 5) {{ next.write_csr(csr, nw); }}") for name, csr, number in (("csrrwi", "mstatus", 0x300), ("csrrwi", "pmpaddr3", 0x3B3))),
    *(
        soc(f"{name} does not change {csr}", CSR_WRITE, f"if !(csr == {number:#x} && f3 == {f3}) {{ {CSR_WRITE} }}")
        for name, f3, csr, number in (("csrrs", 2, "satp", 0x180), ("csrrs", 2, "stvec", 0x105), ("csrrc", 3, "mtvec", 0x305), ("csrrsi", 6, "pmpcfg0", 0x3A0), ("csrrci", 7, "mstatus", 0x300), ("csrrci", 7, "pmpaddr6", 0x3B6))
    ),
    # Registers that a write does not change.
    soc("a write to pmpaddr8 changes pmpaddr0", "CSR_PMPADDR0..=CSR_PMPADDR7 => {\n                let idx = (csr - CSR_PMPADDR0) as usize;", "CSR_PMPADDR0..=0x3B8 => {\n                let idx = ((csr - CSR_PMPADDR0) & 7) as usize;"),
    soc("a write to pmpcfg2 changes pmpcfg0", "CSR_PMPCFG0 => {\n                let mut merged", "CSR_PMPCFG0 | 0x3A2 => {\n                let mut merged"),
    *(
        fault
        for csr in (0xF11, 0xF12, 0xF13, 0xF15)
        for fault in (
            soc(f"csrrw to the read-only register {csr:#x} does not trap", WRITE, WRITE.replace("|| ro ||", f"|| (ro && csr != {csr:#x}) ||")),
            soc(f"csrrs to the read-only register {csr:#x} does not trap", READ_OR_SET, READ_OR_SET.replace("&& ro)", f"&& ro && csr != {csr:#x})")),
        )
    ),
    *(soc(f"csrrw to the register {csr:#x} traps", WRITE, WRITE.replace("|| ro ||", f"|| ro || csr == {csr:#x} ||")) for csr in (0x330, 0x3A2, 0x3B8, 0x3BF, 0xB04, 0xBC0, 0xBC1)),
    *(soc(f"an entry of level {level} with W and without R points to a table", RESERVED.format(level), f"(pte{level} & PTE_V) == 0 || (pte{level} & 0xF != PTE_V | PTE_W && pte_reserved(pte{level}))") for level in (1, 2)),
    # The bits of a page-table entry that are for software.
    *(soc(f"bit {bit} of an entry of level {level} is reserved", RESERVED.format(level), f"pte{level} >> {bit} & 1 != 0 || {RESERVED.format(level)}") for level in range(3) for bit in (8, 9)),
    # Fetches from places without RAM, and from the last word of RAM.
    *(
        soc(f"a fetch from the {name} reads 0", NO_RAM, f"if {where} {{\n (0u32, FETCH_OK, false)\n }} else {NO_RAM}")
        for name, where in (("UART", "pc_pa >> 3 == UART0_BASE >> 3"), ("MAC unit", "pc_pa >> 12 == 0x10001"))
    ),
    *(soc(f"{mode}-mode fetches 0 from the vault", "(self.mem_u32(pc_pa), FETCH_OK, ce)", f"(if in_vault(pc_pa) && self.arch.priv_mode == PRIV_{mode} {{ 0 }} else {{ self.mem_u32(pc_pa) }}, FETCH_OK, ce)") for mode in "US"),
    vm("a fetch from the UART reads 0", "self.check_pmp_range(pc, 4, AccessKind::Exec)?;", "self.check_pmp_range(pc, 4, AccessKind::Exec)?;\n        if pc >> 3 == UART0_MMIO_BASE >> 3 { return Ok(0); }"),
    vm("a fetch from the last word of RAM is refused", "if off + 4 > self.ram.len() {", "if off + 4 >= self.ram.len() {"),
    vm("a fetch uses 39 bits of the address", "let off = pc\n", "let off = (pc & 0x7F_FFFF_FFFF)\n"),
    # The registers of the devices, and the counters.
    *(soc(f"a store to the register {offset} of the UART sends a byte", "if pa == UART0_BASE {", f"if pa == UART0_BASE || pa == UART0_BASE + {offset} {{") for offset in (1, 4, 6)),
    soc("the zeroizer has 256 slots", "VAULT_BASE.wrapping_add(v & 0xFF8)", "VAULT_BASE.wrapping_add(v & 0x7F8)"),
    soc("the zeroizer keeps the low bits of the slot", "VAULT_BASE.wrapping_add(v & 0xFF8)", "VAULT_BASE.wrapping_add(v & 0xFFF)"),
    soc("a write to the tag of the MAC unit changes the message", "MAC61_MSG_ADDR => pmac[2] = v,", "MAC61_MSG_ADDR | MAC61_TAG_ADDR => pmac[2] = v,"),
    soc("satp has no ASID in S-mode", SOC_SATP, f"{SOC_SATP} & !(if self.priv_mode == PRIV_S {{ {ASID} }} else {{ 0 }})"),
    soc("csrrs of a register that holds 0 writes nothing", "if rs1 != 0 {\n                                                let nv", "if rs1 != 0 && mask != 0 {\n                                                let nv"),
    vm("csrrs of a register that holds 0 writes nothing", "if rs1 != 0 {\n                    self.write_csr_mmode(addr, old | mask);", "if mask != 0 {\n                    self.write_csr_mmode(addr, old | mask);"),
]
