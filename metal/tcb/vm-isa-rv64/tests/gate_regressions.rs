//! Unsafe or non-terminating programs that a gate has admitted in the past, or would admit
//! if one of its loop rules were dropped.
//!
//! Most cases first run on the emulator to show that the program really is bad, and then
//! check that the gate rejects it. The positive controls keep the gates from getting
//! stricter than needed.

use vm_isa_rv64::decode::{Instruction as I, encode_const, reg::*};
use vm_isa_rv64::exec::{HaltReason, Rv64Emulator, TrapCause};
use vm_isa_rv64::kernel::*;
use vm_isa_rv64::stage0_vcg::{
    STAGE0_VCG_PACKED_CNF_LEN, Stage0VcgError, emit_rv64_stage0_vcg_packed_cnf,
};
use vm_isa_rv64::verify::{VerificationReport, VerifyConfig, VerifyError, verify_bundle};
use vm_pcbm_format::{PcbmBundle, PcbmSpec, encode_pcbm};

fn text(program: &[I]) -> Vec<u8> {
    program.iter().flat_map(|&i| encode_const(i).to_le_bytes()).collect()
}

fn spec(wcet_cycles: u32) -> PcbmSpec {
    PcbmSpec { wcet_cycles, ..verified_uart_packet_kernel_spec() }
}

fn stage0(program: &[I], spec: PcbmSpec) -> Result<(), Stage0VcgError> {
    let blob = encode_pcbm(&spec, &text(program), &[]).unwrap();
    let bundle = PcbmBundle::parse(&blob).unwrap();
    let mut cnf = [0u8; STAGE0_VCG_PACKED_CNF_LEN];
    emit_rv64_stage0_vcg_packed_cnf(
        &bundle.header,
        bundle.text,
        UMODE_CODE_BASE,
        STAGE0_MONITOR_BASE,
        STAGE0_MONITOR_SIZE,
        &mut cnf,
    )
    .map(|_| ())
}

fn host(program: &[I], spec: PcbmSpec) -> Result<VerificationReport, VerifyError> {
    let blob = encode_pcbm(&spec, &text(program), &[]).unwrap();
    verify_bundle(&PcbmBundle::parse(&blob).unwrap(), &VerifyConfig::default())
}

fn run(program: &[I], entry: u32, max_cycles: u64) -> (HaltReason, u64) {
    let out = Rv64Emulator::new().run_umode_payload(&text(program), entry, 42, 16, max_cycles);
    (out.halt, out.cycles)
}

fn assert_never_ends(program: &[I]) {
    assert_eq!(run(program, 0, 3_000_000).0, HaltReason::CycleBudgetExceeded);
}

fn assert_bad_store(program: &[I], entry: u32, address: u64) {
    let (halt, _) = run(program, entry, 3_000_000);
    assert!(
        matches!(halt, HaltReason::Trap { cause: TrapCause::StoreAccessFault, tval, .. } if tval == address),
        "expected a store fault at {address:#x}, got {halt:x?}"
    );
}

fn assert_exits(program: &[I], entry: u32) -> u64 {
    let (halt, cycles) = run(program, entry, 3_000_000);
    assert!(matches!(halt, HaltReason::UmodeEcall { syscall_id: PCBM_ECALL_EXIT, .. }), "{halt:x?}");
    cycles
}

const fn li(rd: u8, imm: i32) -> I {
    I::Addi { rd, rs1: ZERO, imm }
}
const fn addi(rd: u8, rs1: u8, imm: i32) -> I {
    I::Addi { rd, rs1, imm }
}
const fn sb(rs1: u8) -> I {
    I::Sb { rs1, rs2: ZERO, imm: 0 }
}
const EXIT: [I; 2] = [li(A7, 93), I::Ecall];
/// `s0` = first Arena byte.
const ARENA: [I; 2] = [I::Lui { rd: S0, imm: 0x4001_8000 }, I::Slli { rd: S0, rs1: S0, shamt: 1 }];
/// `s0` = 64 bytes before the end of the Arena.
const ARENA_TAIL: [I; 3] = [
    I::Lui { rd: S0, imm: 0x4002_0000 },
    I::Slli { rd: S0, rs1: S0, shamt: 1 },
    addi(S0, S0, -64),
];
/// `s1` = first byte of Monitor RAM.
const MONITOR: [I; 2] = [I::Lui { rd: S1, imm: 0x4000_0000 }, I::Slli { rd: S1, rs1: S1, shamt: 1 }];

macro_rules! program {
    ($($part:expr),* $(,)?) => { [$(&$part[..]),*].concat() };
}

// ----------------------------------------------------------------------------
// On-target gate (`stage0_vcg`)
// ----------------------------------------------------------------------------

#[test]
fn stage0_rejects_branch_to_itself() {
    let p = program!([I::Beq { rs1: ZERO, rs2: ZERO, imm: 0 }], EXIT);
    assert_never_ends(&p);
    assert!(matches!(stage0(&p, spec(4096)), Err(Stage0VcgError::UnboundedBackwardBranch { .. })));
}

#[test]
fn stage0_rejects_loop_whose_increment_is_skipped() {
    // A branch and a jump over the only `addi t0, t0, 1`.
    for skip in [I::Beq { rs1: ZERO, rs2: ZERO, imm: 8 }, I::Jal { rd: ZERO, imm: 8 }] {
        let p = program!(
            [li(T0, 0), li(T1, 8), skip, addi(T0, T0, 1), I::Bltu { rs1: T0, rs2: T1, imm: -8 }],
            EXIT,
        );
        assert_never_ends(&p);
        assert!(matches!(stage0(&p, spec(4096)), Err(Stage0VcgError::UnboundedBackwardBranch { .. })));
    }
}

#[test]
fn stage0_rejects_store_through_pointer_changed_in_an_earlier_iteration() {
    // t2 is a good pointer in iteration 1. Later iterations skip the reset of t2 and store
    // through the Monitor address left there at the end of the previous iteration.
    let p = program!(
        ARENA,
        MONITOR,
        [
            addi(T2, S0, 0),
            li(T0, 0),
            li(T1, 4),
            I::Bne { rs1: T0, rs2: ZERO, imm: 8 },
            addi(T2, S0, 0),
            sb(T2),
            addi(T2, S1, 0),
            addi(T0, T0, 1),
            I::Bltu { rs1: T0, rs2: T1, imm: -20 },
        ],
        EXIT,
    );
    assert_bad_store(&p, 0, STAGE0_MONITOR_BASE);
    assert!(matches!(stage0(&p, spec(4096)), Err(Stage0VcgError::MonitorVaultOverlap { .. }
        | Stage0VcgError::UnauthorizedMemoryWindow { .. })));
}

#[test]
fn stage0_rejects_induction_value_past_the_limit() {
    // With step 2047 and limit 8 the counter is 2047, not 8, after the increment.
    let p = program!(
        ARENA_TAIL,
        [
            li(T0, 0),
            li(T1, 8),
            addi(T0, T0, 2047),
            I::Bltu { rs1: T0, rs2: T1, imm: -4 },
            I::Add { rd: T2, rs1: S0, rs2: T0 },
            sb(T2),
        ],
        EXIT,
    );
    assert_bad_store(&p, 0, UMODE_ARENA_BASE + UMODE_ARENA_SIZE - 64 + 2047);
    assert!(matches!(stage0(&p, spec(4096)), Err(Stage0VcgError::UnauthorizedMemoryWindow { .. })));
}

#[test]
fn stage0_rejects_induction_value_that_starts_past_the_limit() {
    // The body runs once with the start value, however large it is.
    let p = program!(
        ARENA_TAIL,
        [
            li(T0, 100),
            li(T1, 8),
            I::Add { rd: T2, rs1: S0, rs2: T0 },
            sb(T2),
            addi(T0, T0, 1),
            I::Bltu { rs1: T0, rs2: T1, imm: -12 },
        ],
        EXIT,
    );
    assert_bad_store(&p, 0, UMODE_ARENA_BASE + UMODE_ARENA_SIZE - 64 + 100);
    assert!(matches!(stage0(&p, spec(4096)), Err(Stage0VcgError::UnauthorizedMemoryWindow { .. })));
}

#[test]
fn stage0_rejects_entry_offset_that_skips_the_setup() {
    let p = program!(ARENA, [sb(S0)], EXIT);
    assert_exits(&p, 0);
    assert_eq!(stage0(&p, spec(4096)), Ok(()));
    assert_bad_store(&p, 8, 0);
    let skip = PcbmSpec { entry_offset: 8, ..spec(4096) };
    assert!(matches!(stage0(&p, skip), Err(Stage0VcgError::UnauthorizedMemoryWindow { .. })));
}

#[test]
fn stage0_rejects_loop_exit_with_the_state_of_a_later_iteration() {
    // The exit is taken in iteration 2, when t2 already points into Monitor RAM.
    let p = program!(
        ARENA,
        MONITOR,
        [
            addi(T2, S0, 0),
            li(T0, 0),
            li(T1, 4),
            I::Bne { rs1: T0, rs2: ZERO, imm: 20 },
            addi(T2, S1, 0),
            addi(T0, T0, 1),
            I::Bltu { rs1: T0, rs2: T1, imm: -12 },
            addi(T2, S0, 0),
            sb(T2),
        ],
        EXIT,
    );
    assert_bad_store(&p, 0, STAGE0_MONITOR_BASE);
    assert!(matches!(stage0(&p, spec(4096)), Err(Stage0VcgError::MonitorVaultOverlap { .. }
        | Stage0VcgError::UnauthorizedMemoryWindow { .. })));
}

#[test]
fn stage0_rejects_jump_that_skips_the_bound_setup() {
    // Both jumps skip `li t1, 8`, so the loop runs with t1 = 2^64 - 1. The first lands on
    // the loop head, the second strictly inside the body.
    for imm in [8, 12] {
        let p = program!(
            [
                li(T0, 0),
                li(T1, -1),
                I::Bne { rs1: A0, rs2: ZERO, imm },
                li(T1, 8),
                addi(T2, T2, 0),
                addi(T0, T0, 1),
                I::Bltu { rs1: T0, rs2: T1, imm: -8 },
            ],
            EXIT,
        );
        assert_never_ends(&p);
        assert!(matches!(stage0(&p, spec(4096)), Err(Stage0VcgError::UnboundedBackwardBranch { .. })));
    }
}

#[test]
fn stage0_rejects_bound_written_in_the_loop() {
    let p = program!(
        [
            li(T0, 0),
            li(T1, 8),
            addi(T1, T1, 1),
            addi(T0, T0, 1),
            I::Bltu { rs1: T0, rs2: T1, imm: -8 },
        ],
        EXIT,
    );
    assert_never_ends(&p);
    assert!(matches!(stage0(&p, spec(4096)), Err(Stage0VcgError::UnboundedBackwardBranch { .. })));
}

#[test]
fn stage0_rejects_nested_loops_and_a_decreasing_second_write() {
    let nested = program!(
        [
            li(T0, 0),
            li(T1, 4),
            li(T2, 0),
            addi(T2, T2, 1),
            I::Bltu { rs1: T2, rs2: T1, imm: -4 },
            addi(T0, T0, 1),
            I::Bltu { rs1: T0, rs2: T1, imm: -16 },
        ],
        EXIT,
    );
    assert!(matches!(stage0(&nested, spec(4096)), Err(Stage0VcgError::UnboundedBackwardBranch { .. })));
    let down = program!(
        [
            li(T0, 0),
            li(T1, 4),
            addi(T0, T0, 1),
            addi(T0, T0, -1),
            I::Bltu { rs1: T0, rs2: T1, imm: -8 },
        ],
        EXIT,
    );
    assert_never_ends(&down);
    assert!(matches!(stage0(&down, spec(4096)), Err(Stage0VcgError::UnboundedBackwardBranch { .. })));
}

#[test]
fn stage0_rejects_store_into_code_even_if_the_header_calls_it_arena() {
    let p = program!([I::Auipc { rd: S0, imm: 0 }, I::Sw { rs1: S0, rs2: ZERO, imm: 0 }], EXIT);
    let mut s = spec(4096);
    s.arena_base = UMODE_CODE_BASE;
    assert!(matches!(stage0(&p, s), Err(Stage0VcgError::UnauthorizedMemoryWindow { .. })));
}

#[test]
fn stage0_rejects_index_one_past_a_bound_check() {
    // `bgeu` lets t0 = bound - 1 through, so with bound 65 the store can hit byte 64.
    let guarded = |bound| {
        program!(
            ARENA_TAIL,
            [
                addi(T0, A1, 48),
                li(T1, bound),
                I::Bgeu { rs1: T0, rs2: T1, imm: 12 },
                I::Add { rd: T2, rs1: S0, rs2: T0 },
                sb(T2),
            ],
            EXIT,
        )
    };
    assert_bad_store(&guarded(65), 0, UMODE_ARENA_BASE + UMODE_ARENA_SIZE);
    assert!(matches!(
        stage0(&guarded(65), spec(4096)),
        Err(Stage0VcgError::UnauthorizedMemoryWindow { .. })
    ));
    assert_exits(&guarded(64), 0);
    assert_eq!(stage0(&guarded(64), spec(4096)), Ok(()));
}

#[test]
fn stage0_rejects_pointer_that_wraps_before_its_bound_check() {
    // t2 is -1 or an Arena address. After `addi t2, t2, 8` it may be 7, which passes the
    // check against the Arena end.
    let p = program!(
        ARENA,
        [
            li(T2, -1),
            I::Bne { rs1: A0, rs2: ZERO, imm: 8 },
            addi(T2, S0, 0),
            addi(T2, T2, 8),
            I::Lui { rd: T3, imm: 0x4002_0000 },
            I::Slli { rd: T3, rs1: T3, shamt: 1 },
            I::Bgeu { rs1: T2, rs2: T3, imm: 8 },
            sb(T2),
        ],
        EXIT,
    );
    assert_bad_store(&p, 0, 7);
    // The widened range starts at 0, so it also covers Monitor RAM.
    assert_eq!(
        stage0(&p, spec(4096)),
        Err(Stage0VcgError::MonitorVaultOverlap {
            pc: UMODE_CODE_BASE + 36,
            lo: 0,
            hi: UMODE_ARENA_BASE + UMODE_ARENA_SIZE,
        })
    );
}

#[test]
fn stage0_rejects_mmio_without_capability() {
    let p = program!([I::Lui { rd: S1, imm: UART0_MMIO_BASE as i32 }, sb(S1)], EXIT);
    assert_eq!(stage0(&p, spec(256)), Ok(()));
    assert!(matches!(
        stage0(&p, PcbmSpec { cap_flags: 0, ..spec(256) }),
        Err(Stage0VcgError::UnauthorizedMemoryWindow { .. })
    ));
}

#[test]
fn stage0_admits_branches_breaks_and_repeated_registers_in_loops() {
    let p = program!(
        ARENA,
        [
            // for t0 in 0..8 { if (a0 != 0) t3 = 1; arena[t0] = 0; if (a1 == 0) break; }
            li(T0, 0),
            li(T1, 8),
            I::Beq { rs1: A0, rs2: ZERO, imm: 8 },
            li(T3, 1),
            I::Add { rd: T2, rs1: S0, rs2: T0 },
            sb(T2),
            I::Beq { rs1: A1, rs2: ZERO, imm: 12 },
            addi(T0, T0, 1),
            I::Bltu { rs1: T0, rs2: T1, imm: -24 },
            // for t0 in 0..16 { arena[t0 * 2] = 0 } on the same registers
            li(T0, 0),
            li(T1, 31),
            I::Add { rd: T2, rs1: S0, rs2: T0 },
            sb(T2),
            addi(T0, T0, 2),
            I::Bltu { rs1: T0, rs2: T1, imm: -12 },
        ],
        EXIT,
    );
    let cycles = assert_exits(&p, 0);
    assert_eq!(stage0(&p, spec(4096)), Ok(()));
    assert!(matches!(
        stage0(&p, spec(cycles as u32 - 1)),
        Err(Stage0VcgError::WcetBudgetExceeded { .. })
    ));
}

#[test]
fn stage0_admits_entry_behind_other_code() {
    let p = program!(EXIT, ARENA, [sb(S0)], EXIT);
    assert_exits(&p, 8);
    assert_eq!(stage0(&p, PcbmSpec { entry_offset: 8, ..spec(64) }), Ok(()));
}

// ----------------------------------------------------------------------------
// Host verifier (`verify`)
// ----------------------------------------------------------------------------

#[test]
fn host_rejects_return_from_an_internal_call() {
    // The code behind the call is reached only through `ret`, which has no CFG edge.
    let p = program!(
        [I::Jal { rd: RA, imm: 24 }],
        MONITOR,
        [sb(S1)],
        EXIT,
        [I::Jalr { rd: ZERO, rs1: RA, imm: 0 }],
    );
    assert_bad_store(&p, 0, STAGE0_MONITOR_BASE);
    assert!(matches!(host(&p, spec(256)), Err(VerifyError::UnprovedIndirectJump { .. })));
}

#[test]
fn host_counts_iterations_after_a_wrap_on_the_first_step() {
    let p = program!(
        [li(T0, -1), I::Lui { rd: T1, imm: 0x4_0000 }, addi(T0, T0, 1), I::Bltu { rs1: T0, rs2: T1, imm: -4 }],
        EXIT,
    );
    let cycles = assert_exits(&p, 0);
    assert!(cycles > 500_000);
    assert!(matches!(host(&p, spec(256)), Err(VerifyError::WcetExceeded { .. })));
    assert!(host(&p, spec(1_000_000)).unwrap().proved_wcet_cycles >= cycles);
}

#[test]
fn host_rejects_bne_loop_that_starts_at_its_bound() {
    let p = program!(
        [li(T0, 5), li(T1, 5), addi(T0, T0, 1), I::Bne { rs1: T0, rs2: T1, imm: -4 }],
        EXIT,
    );
    assert_never_ends(&p);
    assert!(matches!(host(&p, spec(256)), Err(VerifyError::UnboundedLoop { .. })));
}

#[test]
fn host_rejects_countdown_that_steps_over_zero() {
    let countdown = |start| {
        program!([li(T0, start), addi(T0, T0, -3), I::Bltu { rs1: ZERO, rs2: T0, imm: -4 }], EXIT)
    };
    assert_never_ends(&countdown(5));
    assert!(matches!(host(&countdown(5), spec(256)), Err(VerifyError::UnboundedLoop { .. })));
    let cycles = assert_exits(&countdown(6), 0);
    assert_eq!(host(&countdown(6), spec(256)).unwrap().proved_wcet_cycles, cycles);
}

#[test]
fn host_checks_inner_loops_against_every_outer_iteration() {
    let nested = |inner_start: I, after_inner: I| {
        program!(
            [
                li(S0, 0),
                li(S1, 2),
                li(T0, 0),
                li(T1, 4),
                inner_start,
                addi(T0, T0, 1),
                I::Bltu { rs1: T0, rs2: T1, imm: -4 },
                after_inner,
                addi(S0, S0, 1),
                I::Bltu { rs1: S0, rs2: S1, imm: -20 },
            ],
            EXIT,
        )
    };
    let nop = addi(ZERO, ZERO, 0);
    // The outer body raises the inner bound after the first inner run.
    let p = nested(nop, I::Lui { rd: T1, imm: 0x4000_0000 });
    assert_never_ends(&p);
    assert!(host(&p, spec(256)).is_err());
    // An inner loop that is reset in each outer iteration is fine, and its bound is exact.
    let p = nested(li(T0, 0), nop);
    let cycles = assert_exits(&p, 0);
    assert_eq!(host(&p, spec(256)).unwrap().proved_wcet_cycles, cycles);
}

#[test]
fn host_rejects_outer_counter_advanced_in_the_inner_loop() {
    // s0 advances by 4 per outer iteration and never equals 5.
    let p = program!(
        [
            li(S0, 0),
            li(S1, 5),
            li(T0, 0),
            li(T1, 4),
            addi(S0, S0, 1),
            addi(T0, T0, 1),
            I::Bltu { rs1: T0, rs2: T1, imm: -8 },
            I::Bne { rs1: S0, rs2: S1, imm: -20 },
        ],
        EXIT,
    );
    assert_never_ends(&p);
    assert!(matches!(host(&p, spec(256)), Err(VerifyError::UnboundedLoop { .. })));
}

#[test]
fn host_enters_the_second_loop_with_the_registers_of_the_first() {
    let two_loops = |reset: I| {
        program!(
            [
                li(T0, 0),
                I::Andi { rd: T1, rs1: A0, imm: 15 },
                addi(T0, T0, 1),
                I::Bltu { rs1: T0, rs2: T1, imm: -4 },
                reset,
                li(T1, 4),
                addi(T0, T0, 1),
                I::Bne { rs1: T0, rs2: T1, imm: -4 },
            ],
            EXIT,
        )
    };
    // a0 = 42 leaves t0 = 10, so the second loop counts 11, 12, ... and never meets 4.
    let p = two_loops(addi(ZERO, ZERO, 0));
    assert_never_ends(&p);
    assert!(matches!(host(&p, spec(256)), Err(VerifyError::UnboundedLoop { .. })));
    let p = two_loops(li(T0, 0));
    let cycles = assert_exits(&p, 0);
    assert!(host(&p, spec(256)).unwrap().proved_wcet_cycles >= cycles);
}

#[test]
fn host_wcet_covers_a_late_break_into_a_long_tail() {
    // Seven full iterations, then `beq` leaves at the head of the eighth and runs a tail
    // that the normal exit does not have. No single pass over the code shows both costs.
    const BODY: usize = 20;
    const TAIL: usize = 60;
    let to_tail = 4 * (BODY as i32 + 5);
    let mut p = vec![li(T0, 0), li(T1, 8), li(T2, 7), I::Beq { rs1: T0, rs2: T2, imm: to_tail }];
    p.extend([addi(T3, T3, 1); BODY]);
    p.extend([addi(T0, T0, 1), I::Bltu { rs1: T0, rs2: T1, imm: -4 * (BODY as i32 + 2) }]);
    p.extend(EXIT);
    p.extend([addi(T3, T3, 1); TAIL]);
    p.extend(EXIT);
    let cycles = assert_exits(&p, 0);
    assert!(host(&p, spec(4096)).unwrap().proved_wcet_cycles >= cycles);
}

#[test]
fn host_rejects_mmio_window_over_monitor_ram_and_mmio_without_capability() {
    let mut s = spec(256);
    s.mmio_base = STAGE0_MONITOR_BASE - 0x1_0000;
    s.mmio_size = 0x3_0000;
    let p = program!(MONITOR, [sb(S1)], EXIT);
    assert_bad_store(&p, 0, STAGE0_MONITOR_BASE);
    assert!(matches!(host(&p, s), Err(VerifyError::CodeRegionOverlap)));

    let p = program!([I::Lui { rd: S1, imm: UART0_MMIO_BASE as i32 }, sb(S1)], EXIT);
    assert!(host(&p, spec(256)).is_ok());
    assert!(matches!(
        host(&p, PcbmSpec { cap_flags: 0, ..spec(256) }),
        Err(VerifyError::UnauthorizedMmio { .. })
    ));
}

#[test]
fn host_skips_paths_that_no_value_can_take() {
    // t0 is 0 or 8, so it is never in 1..8 and the code behind both branches is dead. Its
    // empty interval used to underflow in `addi t3, t3, -1` when built with overflow checks.
    let p = program!(
        [
            I::Andi { rd: T0, rs1: A0, imm: 8 },
            li(T1, 1),
            li(T2, 8),
            I::Bltu { rs1: T0, rs2: T1, imm: 16 },
            I::Bgeu { rs1: T0, rs2: T2, imm: 12 },
            I::Slli { rd: T3, rs1: T0, shamt: 0 },
            addi(T3, T3, -1),
        ],
        EXIT,
    );
    assert_exits(&p, 0);
    assert!(host(&p, spec(256)).is_ok());
}

#[test]
fn host_verifies_the_largest_text_without_recursion() {
    let n = vm_pcbm_format::MAX_TEXT_SIZE as usize / 4;
    let mut p = vec![addi(ZERO, ZERO, 0); n - 2];
    p.extend(EXIT);
    let mut s = spec(1_000_000);
    s.arena_base = 0x9000_0000;
    assert_eq!(host(&p, s).unwrap().proved_wcet_cycles, n as u64);
}
