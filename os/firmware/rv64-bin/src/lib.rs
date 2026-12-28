#![no_std]

//! Bare-metal `riscv64gc-unknown-none-elf` staticlib exporting C-ABI wrappers
//! directly over the real `lean_os_firmware` functions (zero re-implementation).
//!
//! Compiled with `RUSTFLAGS="-C target-feature=-c,-zca"` so every emitted instruction
//! is an uncompressed 32-bit RV64GC word verified in `PhysProofOS/RustcValidation.lean`
//! and `PhysProofOS/RustcCryptoValidation.lean`.

#[cfg(not(test))]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[no_mangle]
pub extern "C" fn rv64_encode_pmp_cfg(
    r: bool,
    w: bool,
    x: bool,
    napot: bool,
    lock: bool,
) -> u8 {
    lean_os_firmware::encode_pmp_cfg(r, w, x, napot, lock)
}

#[no_mangle]
pub extern "C" fn rv64_encode_pmp_napot_4k(base_addr: u64) -> u64 {
    lean_os_firmware::encode_pmp_napot_4k(base_addr)
}

#[no_mangle]
pub extern "C" fn rv64_is_wx_safe(cfg: u8) -> bool {
    lean_os_firmware::is_wx_safe(cfg)
}

#[no_mangle]
pub extern "C" fn rv64_stage1_pmpcfg0() -> u64 {
    lean_os_firmware::stage1_pmpcfg0()
}

#[no_mangle]
pub extern "C" fn rv64_stage1_pmpcfg0_is_wx_locked(pmpcfg0: u64) -> bool {
    lean_os_firmware::stage1_pmpcfg0_is_wx_locked(pmpcfg0)
}

#[no_mangle]
pub extern "C" fn rv64_cap_allows(caps: u8, required: u8) -> bool {
    lean_os_firmware::cap_allows(caps, required)
}

#[no_mangle]
pub extern "C" fn rv64_syscall_required_cap(syscall_id: u64) -> u8 {
    lean_os_firmware::syscall_required_cap(syscall_id)
}

#[no_mangle]
pub extern "C" fn rv64_syscall_authorized(caps: u8, syscall_id: u64) -> bool {
    lean_os_firmware::syscall_authorized(caps, syscall_id)
}

#[no_mangle]
pub extern "C" fn rv64_sv39_pte_is_valid_leaf(pte: u64) -> bool {
    lean_os_firmware::sv39_pte_is_valid_leaf(pte)
}

#[no_mangle]
pub extern "C" fn rv64_sv39_pte_is_wx_safe(pte: u64) -> bool {
    lean_os_firmware::sv39_pte_is_wx_safe(pte)
}

/// C-ABI wrapper over unmodified `lean_os_firmware::vault_otp_seal_byte`.
/// Packs `(sealed_byte, zeroized_key_slot)` into `u16` (`sealed` in bits `[7:0]`,
/// `zeroized_key = 0` in bits `[15:8]`). Caller is responsible for scrubbing the
/// live `a1` (`x11`) key register and backing Vault slot after return.
#[no_mangle]
pub extern "C" fn rv64_vault_otp_seal_byte(msg_byte: u8, key_byte: u8) -> u16 {
    let (sealed, zeroized_key) = lean_os_firmware::vault_otp_seal_byte(msg_byte, key_byte);
    (sealed as u16) | ((zeroized_key as u16) << 8)
}

/// C-ABI wrapper over unmodified `lean_os_firmware::wc_mac_block` (single-block
/// Wegman-Carter MAC over `F_{2^61 - 1}` via Granlund-Montgomery constant-divisor
/// reduction; compiles to 48 branchless RV64I+M ALU words with 0 relocations).
#[no_mangle]
pub extern "C" fn rv64_wc_mac_block(k1: u64, k2: u64, msg: u64) -> u64 {
    lean_os_firmware::wc_mac_block(k1, k2, msg)
}

/// Real `#![no_std]` Stage-1 M-mode trap handler compiled directly by `rustc`
/// (`riscv64gc-unknown-none-elf`, `-C target-feature=-c,-zca`) and spliced byte-for-byte
/// into `PhysProofOS.Stage1RustcRom.bootIsolationRustcRom` (Roadmap step 3).
///
/// Reads `mcause`, checks `lean_os_firmware::stage1_trap_is_load_fault(mcause)`, emits
/// `"PMP_OK\n"` to NS16550A UART0 (`0x1000_0000`) on a PMP load fault, and halts in `wfi`.
#[no_mangle]
pub unsafe extern "C" fn rv64_stage1_trap_handler() -> ! {
    let mcause: u64;
    core::arch::asm!("csrr {}, mcause", out(reg) mcause, options(nomem, nostack));
    if lean_os_firmware::stage1_trap_is_load_fault(mcause) {
        let uart = lean_os_firmware::UART0_BASE as *mut u8;
        core::ptr::write_volatile(uart, b'P');
        core::ptr::write_volatile(uart, b'M');
        core::ptr::write_volatile(uart, b'P');
        core::ptr::write_volatile(uart, b'_');
        core::ptr::write_volatile(uart, b'O');
        core::ptr::write_volatile(uart, b'K');
        core::ptr::write_volatile(uart, b'\n');
    }
    loop {
        core::arch::asm!("wfi", options(nomem, nostack));
    }
}
