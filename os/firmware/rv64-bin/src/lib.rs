#![no_std]

//! Bare-metal `riscv64gc-unknown-none-elf` staticlib exporting C-ABI wrappers
//! directly over the real `lean_os_firmware` functions (zero re-implementation).
//!
//! Compiled with `RUSTFLAGS="-C target-feature=-c"` so every emitted instruction
//! is an uncompressed 32-bit RV64GC word verified in `LeanOS/RustcValidation.lean`.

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
