//! Bare-metal RV64 NAPOT PMP constants, address encoder, and canonical Stage-0 memory map.

/// PMP configuration bit: Read permission.
pub const PMP_R: u8 = 1 << 0;
/// PMP configuration bit: Write permission.
pub const PMP_W: u8 = 1 << 1;
/// PMP configuration bit: Execute permission.
pub const PMP_X: u8 = 1 << 2;
/// PMP address-matching mode: disabled (`OFF`).
pub const PMP_A_OFF: u8 = 0b00 << 3;
/// PMP address-matching mode: Top-of-Range (`TOR`).
pub const PMP_A_TOR: u8 = 0b01 << 3;
/// PMP address-matching mode: Naturally aligned 4-byte (`NA4`).
pub const PMP_A_NA4: u8 = 0b10 << 3;
/// PMP address-matching mode: Naturally aligned power-of-two (`NAPOT`, >= 8 bytes).
pub const PMP_A_NAPOT: u8 = 0b11 << 3;
/// PMP lock bit: locks entry immutable until reset and enforces `R`/`W`/`X` in M-mode.
pub const PMP_L: u8 = 1 << 7;
/// Catch-all 56-bit physical address space NAPOT mask.
pub const PMP_NAPOT_ALL: u64 = 0x003F_FFFF_FFFF_FFFF;

/// Stage-0 Monitor RAM physical base address (QEMU `virt` DRAM reset address).
pub const STAGE0_MONITOR_BASE: u64 = 0x8000_0000;
/// Stage-0 Monitor RAM window size (64 KiB, M-mode exclusive).
pub const STAGE0_MONITOR_SIZE: u64 = 0x0001_0000;
/// Isolated U-mode code window physical base (`R|X`, W^X locked).
pub const UMODE_CODE_BASE: u64 = 0x8002_0000;
/// Isolated U-mode code window size (64 KiB).
pub const UMODE_CODE_SIZE: u64 = 0x0001_0000;
/// Isolated U-mode static Arena physical base (`R|W`, W^X locked).
pub const UMODE_ARENA_BASE: u64 = 0x8003_0000;
/// Isolated U-mode static Arena size (64 KiB).
pub const UMODE_ARENA_SIZE: u64 = 0x0001_0000;
/// Authorized NS16550A UART0 MMIO base address (`R|W`, locked).
pub const UART0_MMIO_BASE: u64 = 0x1000_0000;
/// Authorized NS16550A UART0 MMIO window size (4 KiB).
pub const UART0_MMIO_SIZE: u64 = 0x0000_1000;
/// Canonical U-mode exit `ECALL` ABI identifier loaded into `a7` (`x17`).
pub const PCBM_ECALL_EXIT: u64 = 93;
/// Total encoded byte size of the embedded VCG+LRAT `.pcbm` v1 bundle (`72 + 132 + 66 = 270` B).
pub const KERNEL_VMP_PCBM_SIZE: usize = 270;

/// Encode a naturally aligned power-of-two region `[base, base + size)` into a RISC-V NAPOT `pmpaddr`.
pub const fn pmp_napot_addr(base: u64, size: u64) -> u64 {
    assert!(size >= 8, "NAPOT PMP region size must be >= 8 bytes");
    assert!(size.is_power_of_two(), "NAPOT PMP region size must be a power of two");
    assert!((base & (size - 1)) == 0, "NAPOT PMP base must be aligned to size");
    (base >> 2) | ((size >> 3) - 1)
}
