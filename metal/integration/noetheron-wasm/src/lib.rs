#![no_std]

//! Lazy-loaded `#![no_std]` WebAssembly32 wrapper exporting the 3-function
//! Noetheron C ABI over `noetheron-core-bdag` and `noetheron-ext-edag`.
//! `.bdag` files are checked for structure and hashes, not type-checked.
//! All scratch arrays reside in `.bss` (`0` bytes in the compiled `.wasm` binary).

use core::arch::wasm32::unreachable;
use core::panic::PanicInfo;

use noetheron_core_bdag::conv_cert::ExprMeta;
use noetheron_core_bdag::{BdagScratch, VerifyPolicy, verify_bdag_with_scratch};
use noetheron_ext_edag::verify_edag_slice;

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    unreachable()
}

pub const INPUT_CAP: usize = 2 * 1024 * 1024; // 2 MiB linear-memory BSS buffer
const MAX_WASM_EXPRS: usize = 65_536;
const MAX_WASM_NAMES: usize = 32_768;
const MAX_WASM_LEVELS: usize = 4_096;
const MAX_WASM_STRUCTS: usize = 2_048;

static mut INPUT_BUF: [u8; INPUT_CAP] = [0u8; INPUT_CAP];
static mut NAME_HASH: [[u8; 32]; MAX_WASM_NAMES] = [[0u8; 32]; MAX_WASM_NAMES];
static mut LEVEL_HASH: [[u8; 32]; MAX_WASM_LEVELS] = [[0u8; 32]; MAX_WASM_LEVELS];
static mut EXPR_HASH: [[u8; 32]; MAX_WASM_EXPRS] = [[0u8; 32]; MAX_WASM_EXPRS];
static mut EXPR_META: [ExprMeta; MAX_WASM_EXPRS] = [ExprMeta { tag: 0, a: 0, b: 0 }; MAX_WASM_EXPRS];
static mut NAME_PARENT: [u32; MAX_WASM_NAMES] = [0u32; MAX_WASM_NAMES];
static mut NAME_KIND: [u8; MAX_WASM_NAMES] = [0u8; MAX_WASM_NAMES];
static mut NAME_DOTTED: [u8; MAX_WASM_NAMES] = [0u8; MAX_WASM_NAMES];
static mut STRUCT_FIELDS: [u16; MAX_WASM_STRUCTS] = [0u16; MAX_WASM_STRUCTS];
static mut STRUCT_NAMES: [u32; MAX_WASM_STRUCTS] = [0u32; MAX_WASM_STRUCTS];
static mut LRAT_MARKS: [u16; 2048] = [0u16; 2048];
static mut LRAT_DIR: [u32; 2048] = [0u32; 2048];
static mut LAST_DIGEST: [u8; 32] = [0u8; 32];
static mut LAST_FLAGS: u32 = 0;

/// Return pointer to the static input buffer for host writes.
#[unsafe(no_mangle)]
pub extern "C" fn noetheron_input_ptr() -> *mut u8 {
    core::ptr::addr_of_mut!(INPUT_BUF) as *mut u8
}

/// Return maximum accepted payload size in bytes.
#[unsafe(no_mangle)]
pub extern "C" fn noetheron_input_cap() -> u32 {
    INPUT_CAP as u32
}

/// Return pointer to the 32-byte BLAKE3 digest (`H_sig` for `.bdag`, content digest for `.edag`).
#[unsafe(no_mangle)]
pub extern "C" fn noetheron_digest_ptr() -> *const u8 {
    core::ptr::addr_of!(LAST_DIGEST) as *const u8
}

/// Return the computed transitive flags (`FLAG_LEAN_COMPAT`, etc.) from the last call.
#[unsafe(no_mangle)]
pub extern "C" fn noetheron_last_flags() -> u32 {
    unsafe { core::ptr::read_volatile(core::ptr::addr_of!(LAST_FLAGS)) }
}

/// Validate structure and hashes (no type check) of a `.bdag` v0.1 payload of length `len` written at `noetheron_input_ptr()`.
/// Returns `0` on accept, non-zero error code on reject.
#[unsafe(no_mangle)]
pub extern "C" fn noetheron_verify_bdag(len: u32, permit_custom_axioms: u32) -> u32 {
    let n = len as usize;
    if n == 0 || n > INPUT_CAP {
        return 1;
    }
    unsafe {
        let slice = core::slice::from_raw_parts(core::ptr::addr_of!(INPUT_BUF) as *const u8, n);
        let mut scratch = BdagScratch {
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
        };
        let policy = VerifyPolicy {
            permit_custom_axioms: permit_custom_axioms != 0,
            require_header_flag_exact_match: false,
        };
        match verify_bdag_with_scratch(slice, policy, &mut scratch) {
            Ok(rec) => {
                *core::ptr::addr_of_mut!(LAST_DIGEST) = rec.h_sig;
                *core::ptr::addr_of_mut!(LAST_FLAGS) = rec.computed_flags;
                0
            }
            Err(_) => {
                *core::ptr::addr_of_mut!(LAST_DIGEST) = [0u8; 32];
                *core::ptr::addr_of_mut!(LAST_FLAGS) = 0;
                2
            }
        }
    }
}

/// Verify a `.edag` v0.1 empirical certificate of length `len` written at `noetheron_input_ptr()`.
/// Returns `0` on verified accept, non-zero error code on fail-closed reject.
#[unsafe(no_mangle)]
pub extern "C" fn noetheron_verify_edag(len: u32) -> u32 {
    let n = len as usize;
    if n == 0 || n > INPUT_CAP {
        return 1;
    }
    unsafe {
        let slice = core::slice::from_raw_parts(core::ptr::addr_of!(INPUT_BUF) as *const u8, n);
        match verify_edag_slice(slice) {
            Ok(rec) => {
                *core::ptr::addr_of_mut!(LAST_DIGEST) = rec.content_digest;
                *core::ptr::addr_of_mut!(LAST_FLAGS) = rec.epistemic_class as u32;
                0
            }
            Err(_) => {
                *core::ptr::addr_of_mut!(LAST_DIGEST) = [0u8; 32];
                *core::ptr::addr_of_mut!(LAST_FLAGS) = 0;
                2
            }
        }
    }
}
