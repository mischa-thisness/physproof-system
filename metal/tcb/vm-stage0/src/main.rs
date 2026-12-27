#![no_std]
#![no_main]

//! `vm-stage0` — Bare-metal RV64GC Stage-0 Resident Firmware Monitor (`< 300` SLOC, zero heap).
//!
//! Boot sequence at QEMU `virt` DRAM reset (`0x8000_0000`):
//! 1. Checks the embedded `.pcbm` v1 envelope against its Wegman-Carter $F_{P_{61}}$ MAC (`vm-pcbm-auth`). The tag is
//!    computed at build time from the same file, with a key that is public in this source. So this finds a damaged
//!    image, but says nothing about where the bundle comes from: any well-formed bundle built in here passes this step.
//! 2. Verifies RV64IM VCG safety + `VMP1` binary `LRAT` proof (`vm-isa-rv64` + `stage0-lrat-check`).
//! 3. Copies `.text` to isolated U-mode code (`0x8002_0000`), zeros Arena (`0x8003_0000`), locks NAPOT PMP (`L=1, W^X`).
//! 4. Drops to U-mode (`mret`) and traps U-mode `ECALL` (`PCBM_HALT_OK`).

use core::arch::{asm, global_asm};
use core::panic::PanicInfo;
use core::ptr::{read_volatile, write_volatile};

use stage0_lrat_check::{LratScratch, verify_vmp_container_against_vcg_cnf_with_scratch};
use vm_isa_rv64::pmp::{
    KERNEL_VMP_PCBM_SIZE, PCBM_ECALL_EXIT, PMP_A_NAPOT, PMP_L, PMP_NAPOT_ALL, PMP_R, PMP_W, PMP_X,
    STAGE0_MONITOR_BASE, STAGE0_MONITOR_SIZE, UART0_MMIO_BASE, UART0_MMIO_SIZE, UMODE_ARENA_BASE,
    UMODE_ARENA_SIZE, UMODE_CODE_BASE, UMODE_CODE_SIZE, pmp_napot_addr,
};
use vm_isa_rv64::stage0_vcg::{STAGE0_VCG_PACKED_CNF_LEN, emit_rv64_stage0_vcg_packed_cnf};
use vm_pcbm_auth::{AUTH_FLAG_WC_P61, PCA1_BASE_LEN, WcP61Key, build_wc61_trailer, verify_wc61_pcbm};
use vm_pcbm_format::{CAP_UART_MMIO, CAP_WX_STRICT, ISA_RV64GC, PCBM_HEADER_CRC_LEN, crc32_ieee};

/// Public constant, not a secret: a match shows an undamaged image, not the origin of the bundle.
const BOOT_WC_KEY: WcP61Key = WcP61Key {
    key_id: 0x5043_424d_3030_3031,
    k1_a: 0x1337_cafe_babe_1234,
    k2_a: 0x0fed_cba9_8765_4321,
    k1_b: 0x1a2b_3c4d_5e6f_7789,
    k2_b: 0x0555_aaaa_3333_cccc,
};

const EMBEDDED_PCBM_RAW: &[u8; KERNEL_VMP_PCBM_SIZE] =
    include_bytes!("../fixtures/uart_kernel_vmp.pcbm");

const fn build_embedded_auth_pcbm() -> [u8; KERNEL_VMP_PCBM_SIZE + PCA1_BASE_LEN] {
    let trailer = build_wc61_trailer(EMBEDDED_PCBM_RAW, AUTH_FLAG_WC_P61, &BOOT_WC_KEY);
    let mut out = [0u8; KERNEL_VMP_PCBM_SIZE + PCA1_BASE_LEN];
    let mut i = 0;
    while i < KERNEL_VMP_PCBM_SIZE {
        out[i] = EMBEDDED_PCBM_RAW[i];
        i += 1;
    }
    let mut j = 0;
    while j < PCA1_BASE_LEN {
        out[KERNEL_VMP_PCBM_SIZE + j] = trailer[j];
        j += 1;
    }
    out
}

static EMBEDDED_AUTH_PCBM: [u8; KERNEL_VMP_PCBM_SIZE + PCA1_BASE_LEN] = build_embedded_auth_pcbm();
static mut VCG_PACKED_CNF: [u8; STAGE0_VCG_PACKED_CNF_LEN] = [0; STAGE0_VCG_PACKED_CNF_LEN];
static mut LRAT_MARKS: [u16; 64] = [0; 64];
static mut LRAT_DIR: [u32; 64] = [0; 64];

const MCAUSE_ECALL_UMODE: u64 = 8;

global_asm!(
    r#"
    .section .text.entry, "ax"
    .option push
    .option norvc
    .globl _start
_start:
    csrw mie, zero
    csrw mip, zero
    lui  sp, 0x40008
    addi sp, sp, -2048
    slli sp, sp, 1
    lla  t0, __bss_start
    lla  t1, __bss_end
1:
    bgeu t0, t1, 2f
    sd   zero, 0(t0)
    addi t0, t0, 8
    j    1b
2:
    lla  t0, _trap_vector
    csrw mtvec, t0
    call stage0_main
3:
    wfi
    j    3b
    .align 2
    .globl _trap_vector
_trap_vector:
    lui  sp, 0x40008
    addi sp, sp, -2048
    slli sp, sp, 1
    mv   a3, a7
    csrr a0, mcause
    csrr a1, mepc
    csrr a2, mtval
    call trap_handler
4:
    wfi
    j    4b
    .option pop
"#
);

fn uart_init() {
    let base = UART0_MMIO_BASE as *mut u8;
    unsafe {
        write_volatile(base.add(1), 0x00);
        write_volatile(base.add(3), 0x03);
        write_volatile(base.add(2), 0x07);
    }
}

fn uart_puts(msg: &[u8]) {
    let base = UART0_MMIO_BASE as *mut u8;
    for &b in msg {
        unsafe {
            let mut spins = 0u32;
            while (read_volatile(base.add(5)) & (1 << 5)) == 0 && spins < 65_536 {
                spins += 1;
            }
            write_volatile(base, b);
        }
    }
}

fn halt_forever() -> ! {
    loop {
        unsafe { asm!("wfi", options(nomem, nostack)); }
    }
}

unsafe fn program_locked_napot_pmp() {
    let cfg0: u64 = (PMP_A_NAPOT as u64)
        | (((PMP_L | PMP_A_NAPOT | PMP_R | PMP_X) as u64) << 8)
        | (((PMP_L | PMP_A_NAPOT | PMP_R | PMP_W) as u64) << 16)
        | (((PMP_L | PMP_A_NAPOT | PMP_R | PMP_W) as u64) << 24)
        | ((PMP_A_NAPOT as u64) << 32);
    unsafe {
        asm!(
            "csrw satp, zero",
            "csrw pmpaddr0, {a0}",
            "csrw pmpaddr1, {a1}",
            "csrw pmpaddr2, {a2}",
            "csrw pmpaddr3, {a3}",
            "csrw pmpaddr4, {a4}",
            "csrw pmpcfg0, {cfg}",
            "sfence.vma zero, zero",
            a0 = in(reg) pmp_napot_addr(STAGE0_MONITOR_BASE, STAGE0_MONITOR_SIZE),
            a1 = in(reg) pmp_napot_addr(UMODE_CODE_BASE, UMODE_CODE_SIZE),
            a2 = in(reg) pmp_napot_addr(UMODE_ARENA_BASE, UMODE_ARENA_SIZE),
            a3 = in(reg) pmp_napot_addr(UART0_MMIO_BASE, UART0_MMIO_SIZE),
            a4 = in(reg) PMP_NAPOT_ALL,
            cfg = in(reg) cfg0,
            options(nostack),
        );
    }
}

unsafe fn enter_umode(entry_pc: u64, arg0: u64, arg1: u64) -> ! {
    const MSTATUS_CLEAR_MASK: u64 = (0b11 << 11) | (1 << 7) | (1 << 3);
    unsafe {
        asm!(
            "csrw mepc, a2",
            "csrr t0, mstatus",
            "and  t0, t0, a3",
            "csrw mstatus, t0",
            "li ra, 0; li sp, 0; li gp, 0; li tp, 0",
            "li t0, 0; li t1, 0; li t2, 0; li t3, 0; li t4, 0; li t5, 0; li t6, 0",
            "li s0, 0; li s1, 0; li s2, 0; li s3, 0; li s4, 0; li s5, 0",
            "li s6, 0; li s7, 0; li s8, 0; li s9, 0; li s10, 0; li s11, 0",
            "li a2, 0; li a3, 0; li a4, 0; li a5, 0; li a6, 0; li a7, 0",
            "mret",
            in("a0") arg0,
            in("a1") arg1,
            in("a2") entry_pc,
            in("a3") !MSTATUS_CLEAR_MASK,
            options(noreturn),
        );
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn stage0_main() -> ! {
    uart_init();

    // 1. Check that the embedded `.pcbm` v1 envelope still matches the MAC computed at build time.
    let auth = match verify_wc61_pcbm(core::hint::black_box(&EMBEDDED_AUTH_PCBM), &BOOT_WC_KEY) {
        Ok(a) => a,
        Err(_) => {
            uart_puts(b"STAGE0_VERIFY_FAIL\n");
            halt_forever();
        }
    };
    uart_puts(b"STAGE0_AUTH_OK\n");

    let bundle = auth.bundle;
    let hdr = &bundle.header;
    let caps_ok = hdr.isa_id == ISA_RV64GC
        && (hdr.text_size as u64) <= UMODE_CODE_SIZE
        && hdr.arena_base == UMODE_ARENA_BASE
        && hdr.arena_size <= UMODE_ARENA_SIZE
        && hdr.mmio_base == UART0_MMIO_BASE
        && hdr.mmio_size <= UART0_MMIO_SIZE
        && hdr.cap_flags == (CAP_WX_STRICT | CAP_UART_MMIO);
    if !caps_ok {
        uart_puts(b"STAGE0_CAP_DENY\n");
        halt_forever();
    }

    // 2. Zero-trust M-mode VCG -> CNF + VMP1 LRAT proof admission.
    let text_crc = crc32_ieee(bundle.text);
    let hdr_crc = crc32_ieee(&auth.raw_pcbm[..PCBM_HEADER_CRC_LEN]);
    let lrat_ok = unsafe {
        let vcg_buf = &mut *core::ptr::addr_of_mut!(VCG_PACKED_CNF);
        match emit_rv64_stage0_vcg_packed_cnf(
            hdr, bundle.text, UMODE_CODE_BASE, STAGE0_MONITOR_BASE, STAGE0_MONITOR_SIZE, vcg_buf,
        ) {
            Ok((num_vars, _, cnf_len)) => {
                uart_puts(b"STAGE0_VCG_OK\n");
                let mut scratch = LratScratch::new(
                    &mut *core::ptr::addr_of_mut!(LRAT_MARKS),
                    &mut *core::ptr::addr_of_mut!(LRAT_DIR),
                );
                verify_vmp_container_against_vcg_cnf_with_scratch(
                    bundle.proof, text_crc, hdr_crc, num_vars, &vcg_buf[..cnf_len], &mut scratch,
                )
                .is_ok()
            }
            Err(_) => {
                uart_puts(b"STAGE0_VCG_FAIL\n");
                false
            }
        }
    };
    if !lrat_ok {
        uart_puts(b"STAGE0_LRAT_FAIL\n");
        halt_forever();
    }
    uart_puts(b"STAGE0_LRAT_OK\n");

    // 3. Copy `.text`, UNIMP-fill tail, zero Arena, fence, and lock NAPOT PMP.
    let code_dst = UMODE_CODE_BASE as *mut u8;
    for (i, &byte) in bundle.text.iter().enumerate() {
        unsafe { write_volatile(code_dst.add(i), byte); }
    }
    for i in bundle.text.len()..(UMODE_CODE_SIZE as usize) {
        unsafe { write_volatile(code_dst.add(i), 0); }
    }
    let arena_dst = UMODE_ARENA_BASE as *mut u64;
    for i in 0..((UMODE_ARENA_SIZE / 8) as usize) {
        unsafe { write_volatile(arena_dst.add(i), 0); }
    }
    unsafe {
        asm!("fence rw, rw", "fence.i", options(nostack));
        program_locked_napot_pmp();
    }
    uart_puts(b"STAGE0_VERIFIED_BOOT\n");

    let Some(entry_pc) = bundle.entry_pc(UMODE_CODE_BASE) else { halt_forever(); };
    unsafe { enter_umode(entry_pc, 42, 16); }
}

#[unsafe(no_mangle)]
pub extern "C" fn trap_handler(mcause: u64, _mepc: u64, _mtval: u64, syscall_id: u64) -> ! {
    if mcause == MCAUSE_ECALL_UMODE && syscall_id == PCBM_ECALL_EXIT {
        uart_puts(b"PCBM_HALT_OK\n");
    } else {
        uart_puts(b"STAGE0_TRAP_FAULT\n");
    }
    halt_forever();
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    uart_puts(b"STAGE0_PANIC\n");
    halt_forever();
}
