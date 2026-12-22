#![no_std]
#![no_main]

//! `noetheron-rv64-self-verify` — Bare-metal RV64GC (`riscv64gc-unknown-none-elf`)
//! M-mode self-verification firmware booting directly on QEMU `virt` (`-bios none`).
//!
//! Runs zero-heap `#![no_std]` `#![forbid(unsafe_code)]` `noetheron-core-bdag` and
//! `noetheron-ext-edag` on RV64GC. `.bdag` files are checked for structure and hashes, not
//! type-checked:
//! 1. Accepts the canonical `.bdag` v0.1 (`Dual-P61` RegVM + `stage0-lrat-check` LRAT).
//! 2. Rejects `#94` single-component `«Quot.sound»` spoof `.bdag` mutant fail-closed.
//! 3. Verifies canonical `CLASS A (0x0007)` `ProspectivePreCommitted` Rb-Cs `.edag` v0.1 witness.
//! 4. Rejects `CalAncestorOverlap` `.edag` mutant fail-closed.
//! 5. Emits `NOETHERON_RV64GC_SELF_VERIFY_PASS\n` on UART0 and cleanly halts QEMU `virt`.

use core::arch::global_asm;
use core::panic::PanicInfo;
use core::ptr::{read_volatile, write_volatile};

use noetheron_core_bdag::conv_cert::ExprMeta;
use noetheron_core_bdag::wire::BdagError;
use noetheron_core_bdag::{BdagScratch, VerifyPolicy, verify_bdag_with_scratch};
use noetheron_ext_edag::{CLASS_A_GREEN, EdagError, verify_edag_slice};

static VALID_BDAG: &[u8] = include_bytes!("../../fixtures/cic0_dual_p61_lrat.bdag");
static SPOOF94_BDAG: &[u8] = include_bytes!("../../fixtures/spoof94_mutant.bdag");
static VALID_EDAG: &[u8] = include_bytes!("../../fixtures/rb_cs_class_a.edag");
static OVERLAP_EDAG: &[u8] = include_bytes!("../../fixtures/cal_overlap_mutant.edag");

/// Table entries per section. The fixtures have at most two, and `.bss` shares 64 KiB of
/// RAM with the image and the stack.
const TABLE: usize = 8;
static mut NAME_HASH: [[u8; 32]; TABLE] = [[0u8; 32]; TABLE];
static mut LEVEL_HASH: [[u8; 32]; TABLE] = [[0u8; 32]; TABLE];
static mut EXPR_HASH: [[u8; 32]; TABLE] = [[0u8; 32]; TABLE];
static mut EXPR_META: [ExprMeta; TABLE] = [ExprMeta { tag: 0, a: 0, b: 0 }; TABLE];
static mut NAME_PARENT: [u32; TABLE] = [0u32; TABLE];
static mut NAME_KIND: [u8; TABLE] = [0u8; TABLE];
static mut NAME_DOTTED: [u8; TABLE] = [0u8; TABLE];
static mut STRUCT_FIELDS: [u16; TABLE] = [0u16; TABLE];
static mut STRUCT_NAMES: [u32; TABLE] = [0u32; TABLE];
static mut LRAT_MARKS: [u16; 64] = [0u16; 64];
static mut LRAT_DIR: [u32; 64] = [0u32; 64];

const UART0_BASE: usize = 0x1000_0000;
const UART_IER: usize = 1;
const UART_FCR: usize = 2;
const UART_LCR: usize = 3;
const UART_LSR: usize = 5;
const UART_LSR_THRE: u8 = 1 << 5;

const SIFIVE_TEST_FINISHER: usize = 0x0010_0000;
const FINISHER_PASS: u32 = 0x5555;
const FINISHER_FAIL: u32 = 0x3333;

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
    call noetheron_rv64_main
3:
    wfi
    j    3b
    .option pop
"#
);

fn uart_init() {
    let base = UART0_BASE as *mut u8;
    unsafe {
        write_volatile(base.add(UART_IER), 0x00);
        write_volatile(base.add(UART_LCR), 0x03);
        write_volatile(base.add(UART_FCR), 0x07);
    }
}

fn uart_putc(b: u8) {
    let base = UART0_BASE as *mut u8;
    unsafe {
        while (read_volatile(base.add(UART_LSR)) & UART_LSR_THRE) == 0 {}
        write_volatile(base, b);
    }
}

fn uart_puts(s: &str) {
    for b in s.bytes() {
        uart_putc(b);
    }
}

fn uart_hex_prefix(digest: &[u8; 32]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &b in &digest[..8] {
        uart_putc(HEX[(b >> 4) as usize]);
        uart_putc(HEX[(b & 0x0f) as usize]);
    }
}

fn finish(pass: bool) -> ! {
    unsafe {
        write_volatile(
            SIFIVE_TEST_FINISHER as *mut u32,
            if pass { FINISHER_PASS } else { FINISHER_FAIL },
        );
    }
    loop {}
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    uart_puts("NOETHERON_RV64GC_PANIC\n");
    finish(false)
}

#[unsafe(no_mangle)]
pub extern "C" fn noetheron_rv64_main() -> ! {
    uart_init();
    uart_puts("NOETHERON_RV64GC_BOOT\n");

    let mut scratch = unsafe {
        BdagScratch {
            name_hash: &mut *core::ptr::addr_of_mut!(NAME_HASH),
            level_hash: &mut *core::ptr::addr_of_mut!(LEVEL_HASH),
            expr_hash: &mut *core::ptr::addr_of_mut!(EXPR_HASH),
            expr_meta: &mut *core::ptr::addr_of_mut!(EXPR_META),
            name_parent: &mut *core::ptr::addr_of_mut!(NAME_PARENT),
            name_kind: &mut *core::ptr::addr_of_mut!(NAME_KIND),
            name_is_dotted_root: &mut *core::ptr::addr_of_mut!(NAME_DOTTED),
            struct_ctor0_fields: &mut *core::ptr::addr_of_mut!(STRUCT_FIELDS),
            struct_name_idx: &mut *core::ptr::addr_of_mut!(STRUCT_NAMES),
            lrat_marks: &mut *core::ptr::addr_of_mut!(LRAT_MARKS),
            lrat_dir: &mut *core::ptr::addr_of_mut!(LRAT_DIR),
        }
    };

    // 1. Verify pure-CIC_0 .bdag (Dual-P61 RegVM + stage0-lrat-check LRAT)
    match verify_bdag_with_scratch(VALID_BDAG, VerifyPolicy::default(), &mut scratch) {
        Ok(rec) if rec.is_pure_cic0() && rec.lrat_checked => {
            uart_puts("NOETHERON_BDAG_OK H_SIG=");
            uart_hex_prefix(&rec.h_sig);
            uart_puts("\n");
        }
        _ => {
            uart_puts("NOETHERON_BDAG_FAIL\n");
            finish(false);
        }
    }

    // 2. Reject #94 single-component dotted axiom spoof
    match verify_bdag_with_scratch(SPOOF94_BDAG, VerifyPolicy::default(), &mut scratch) {
        Err(BdagError::SpoofedSingleComponentAxiom { .. }) => {
            uart_puts("NOETHERON_SPOOF94_REJECTED\n");
        }
        _ => {
            uart_puts("NOETHERON_SPOOF94_FAIL\n");
            finish(false);
        }
    }

    // 3. Verify CLASS A (0x0007) Rb-Cs ProspectivePreCommitted .edag
    match verify_edag_slice(VALID_EDAG) {
        Ok(rec) if rec.epistemic_class == CLASS_A_GREEN && rec.branch_quarantined => {
            uart_puts("NOETHERON_EDAG_CLASS_A_OK DIGEST=");
            uart_hex_prefix(&rec.content_digest);
            uart_puts("\n");
        }
        _ => {
            uart_puts("NOETHERON_EDAG_FAIL\n");
            finish(false);
        }
    }

    // 4. Reject Stoch_QBS CalAncestorOverlap mutant
    match verify_edag_slice(OVERLAP_EDAG) {
        Err(EdagError::CalAncestorOverlap { ch_a: 0, ch_b: 1 }) => {
            uart_puts("NOETHERON_EDAG_MUTANT_REJECTED\n");
        }
        _ => {
            uart_puts("NOETHERON_EDAG_MUTANT_FAIL\n");
            finish(false);
        }
    }

    uart_puts("NOETHERON_RV64GC_SELF_VERIFY_PASS\n");
    finish(true)
}
