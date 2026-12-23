//! Cases in which `Rv64Emulator` did not do what the Privileged Architecture (version 1.12) says.
//! `scripts/lockstep/` compares the emulator with the Lean model on many programs.

use vm_rv64_emu::decode::{Instruction as I, csr, encode_const, reg::*};
use vm_rv64_emu::exec::*;

const RAM: u64 = 0x8000_0000;
const CODE: u64 = RAM + 0x100;
const DATA: u64 = RAM + 0x1000;
const HANDLER: u64 = RAM + 0x800;

/// A machine in M-mode at `CODE`, which holds `program`, with a trap handler set.
fn machine(program: &[I]) -> Rv64Emulator {
    let mut m = Rv64Emulator::with_ram_size(0x2000);
    let text: Vec<u8> = program.iter().flat_map(|&i| encode_const(i).to_le_bytes()).collect();
    m.load_ram(CODE, &text).unwrap();
    m.pc = CODE;
    m.mtvec = HANDLER;
    m.regs[S0 as usize] = DATA;
    m.regs[T0 as usize] = 0x1122_3344_5566_7788;
    m
}

/// The cause and `mtval` of the trap that the last step took, None if it took none.
fn trap(m: &Rv64Emulator, pc: u64) -> Option<(u64, u64)> {
    (m.pc == HANDLER && m.mepc == pc).then_some((m.mcause, m.mtval))
}

/// Section 3.7.1: the lowest-numbered entry that matches any byte of an access has to match all of them.
#[test]
fn an_aligned_doubleword_split_between_two_pmp_entries_is_refused() {
    let rw = PMP_R | PMP_W;
    let ld = I::Ld { rd: T1, rs1: S0, imm: 0 };
    let sd = I::Sd { rs1: S0, rs2: T0, imm: 0 };
    let all = pmp_napot_addr(RAM, 0x2000);
    // The pmpcfg0 bytes and pmpaddr values of the entries, and whether the access is allowed.
    let cases: [(&str, [(u8, u64); 3], bool); 6] = [
        ("NA4 on the low half", [(PMP_A_NA4 | rw, DATA >> 2), (0, 0), (PMP_A_NAPOT | 7, all)], false),
        ("NA4 on the high half", [(PMP_A_NA4 | rw, (DATA >> 2) + 1), (0, 0), (PMP_A_NAPOT | 7, all)], false),
        ("TOR up to the middle", [(0, DATA >> 2), (PMP_A_TOR | rw, (DATA >> 2) + 1), (PMP_A_NAPOT | 7, all)], false),
        ("NAPOT on all of it", [(PMP_A_NAPOT | rw, pmp_napot_addr(DATA, 8)), (0, 0), (PMP_A_NAPOT | 7, all)], true),
        ("NA4 on the next word", [(PMP_A_NA4 | rw, (DATA >> 2) + 2), (0, 0), (PMP_A_NAPOT | 7, all)], true),
        ("a lower entry on all of it", [(PMP_A_NAPOT | 7, all), (PMP_A_NA4 | rw, DATA >> 2), (0, 0)], true),
    ];
    for (name, entries, allowed) in cases {
        for (access, cause) in [(ld, TrapCause::LoadAccessFault), (sd, TrapCause::StoreAccessFault)] {
            let mut m = machine(&[access]);
            for (i, (cfg, addr)) in entries.into_iter().enumerate() {
                m.pmpaddr[i] = addr;
                m.pmpcfg0 |= u64::from(cfg) << (8 * i);
            }
            m.priv_mode = PrivMode::User;
            // The code page needs an entry of its own when none of the three covers it.
            m.pmpaddr[7] = pmp_napot_addr(RAM, 0x1000);
            m.pmpcfg0 |= u64::from(PMP_A_NAPOT | PMP_X) << 56;
            m.step();
            assert_eq!(trap(&m, CODE), (!allowed).then_some((cause as u64, DATA)), "{name}, {access:?}");
        }
    }
}

/// The same access in M-mode, where only a locked entry restricts anything.
#[test]
fn a_split_doubleword_is_refused_in_machine_mode_too() {
    for lock in [0, PMP_L] {
        let mut m = machine(&[I::Ld { rd: T1, rs1: S0, imm: 0 }]);
        m.pmpaddr[0] = DATA >> 2;
        m.pmpcfg0 = u64::from(PMP_A_NA4 | PMP_R | PMP_W | lock);
        m.step();
        assert_eq!(trap(&m, CODE), Some((TrapCause::LoadAccessFault as u64, DATA)), "lock bit {lock:#x}");
    }
}

/// Section 3.7.1: `pmpaddr` holds bits 55..2 of an address, and bits 63..54 read as zero.
#[test]
fn pmpaddr_has_54_bits() {
    let mut m = machine(&[]);
    for i in 0..8 {
        m.write_csr_mmode(csr::PMPADDR0 + i, u64::MAX);
        assert_eq!(m.read_csr_mmode(csr::PMPADDR0 + i), (1 << 54) - 1);
    }
}

/// Section 2.1: a write to a CSR whose address has both top bits set is an illegal instruction.
/// `csrrs` and `csrrc` with `x0` do not write.
#[test]
fn a_write_to_a_read_only_csr_is_illegal() {
    const MHARTID: u16 = 0xF14;
    let cases = [
        (I::Csrrw { rd: T1, rs1: ZERO, csr: MHARTID }, true),
        (I::Csrrwi { rd: T1, zimm: 0, csr: MHARTID }, true),
        (I::Csrrs { rd: T1, rs1: T2, csr: MHARTID }, true),
        (I::Csrrc { rd: T1, rs1: T2, csr: MHARTID }, true),
        (I::Csrrs { rd: T1, rs1: ZERO, csr: MHARTID }, false),
        (I::Csrrc { rd: T1, rs1: ZERO, csr: MHARTID }, false),
        (I::Csrrw { rd: T1, rs1: ZERO, csr: csr::MSCRATCH }, false),
    ];
    for (insn, illegal) in cases {
        let mut m = machine(&[insn]);
        m.step();
        let expected = (TrapCause::IllegalInstruction as u64, u64::from(encode_const(insn)));
        assert_eq!(trap(&m, CODE), illegal.then_some(expected), "{insn:?}");
    }
}

/// Unprivileged ISA, sections 2.5.1 and 2.5.2: a jump or taken branch to an address that is not a
/// multiple of 4 raises the exception itself, and does not write the link register.
#[test]
fn a_misaligned_jump_traps_at_the_jump() {
    for (insn, target) in [
        (I::Jal { rd: RA, imm: 6 }, CODE + 6),
        (I::Jalr { rd: RA, rs1: S0, imm: 3 }, DATA + 2),
        (I::Beq { rs1: ZERO, rs2: ZERO, imm: -2 }, CODE - 2),
    ] {
        let mut m = machine(&[insn]);
        m.step();
        assert_eq!(trap(&m, CODE), Some((TrapCause::InstructionAddressMisaligned as u64, target)), "{insn:?}");
        assert_eq!(m.regs[RA as usize], 0, "{insn:?}");
    }
    let mut m = machine(&[I::Bne { rs1: ZERO, rs2: ZERO, imm: 6 }]);
    m.step();
    assert_eq!(m.pc, CODE + 4, "a branch that is not taken has no target");
}

/// Section 3.1.14: without compressed instructions the low two bits of `mepc` are zero.
#[test]
fn mepc_is_a_multiple_of_4() {
    let mut m = machine(&[I::Csrrw { rd: ZERO, rs1: S1, csr: csr::MEPC }, I::Mret]);
    m.regs[S1 as usize] = DATA + 3;
    m.step();
    assert_eq!(m.mepc, DATA);
    m.step();
    assert_eq!(m.pc, DATA);
}

/// A store that leaves RAM faults without writing the bytes that are still inside.
#[test]
fn a_store_across_the_end_of_ram_writes_nothing() {
    let end = RAM + 0x2000;
    let mut m = machine(&[I::Sd { rs1: S1, rs2: T0, imm: 0 }]);
    m.regs[S1 as usize] = end - 4;
    m.step();
    assert_eq!(trap(&m, CODE), Some((TrapCause::StoreAccessFault as u64, end - 4)));
    assert_eq!((end - 4..end).map(|a| m.peek_ram(a).unwrap()).collect::<Vec<_>>(), [0; 4]);
}

/// A trap while `mtvec` is 0 is written to `mepc`, `mcause` and `mtval`, and the machine stays stopped, so that the host
/// sees it. `Stage3Isa` goes to address 0 instead.
#[test]
fn a_trap_without_a_handler_stops_the_machine() {
    let load = I::Ld { rd: T1, rs1: ZERO, imm: 0 };
    for (insn, privilege, cause, tval) in [
        (I::Ecall, PrivMode::Machine, TrapCause::EnvCallFromMmode, 0),
        (I::Ecall, PrivMode::User, TrapCause::EnvCallFromUmode, 0),
        (load, PrivMode::Machine, TrapCause::LoadAccessFault, 0),
        (I::Mret, PrivMode::User, TrapCause::IllegalInstruction, u64::from(encode_const(I::Mret))),
    ] {
        let mut m = machine(&[insn]);
        (m.mtvec, m.mcause, m.mtval, m.priv_mode) = (0, 99, 99, privilege);
        (m.pmpaddr[0], m.pmpcfg0) = (PMP_NAPOT_ALL, u64::from(PMP_A_NAPOT | PMP_X));
        let stop = m.step();
        assert!(stop.is_some(), "{insn:?}");
        for _ in 0..2 {
            assert_eq!((m.pc, m.mepc, m.mcause, m.mtval, m.cycles), (CODE, CODE, cause as u64, tval, 1), "{insn:?}");
            assert_eq!(m.step(), stop, "{insn:?}");
        }
    }
}

/// `wfi` stops the machine too. The host can start the next program on it.
#[test]
fn a_stopped_machine_can_be_started_again() {
    let mut m = machine(&[I::Wfi, I::Addi { rd: T1, rs1: ZERO, imm: 1 }]);
    assert_eq!((m.step(), m.step()), (Some(HaltReason::MmodeWfi), Some(HaltReason::MmodeWfi)));
    assert_eq!((m.pc, m.cycles, m.regs[T1 as usize]), (CODE + 4, 1, 0));
    m.stopped = None;
    assert_eq!((m.step(), m.regs[T1 as usize]), (None, 1));
}

/// Section 3.1.9: a bit of `mie` may be read-only 0 if its interrupt can never become pending. The emulator has no interrupts,
/// so `mie` and `mip` are 0. Their addresses exist: a write is ignored and is no illegal instruction.
#[test]
fn mie_and_mip_are_0_because_there_are_no_interrupts() {
    let mut m = machine(&[]);
    m.write_csr_mmode(csr::MIE, u64::MAX);
    m.write_csr_mmode(csr::MIP, u64::MAX);
    m.write_csr_mmode(csr::MSCRATCH, u64::MAX);
    let read = [csr::MIE, csr::MIP, csr::MSCRATCH].map(|address| m.read_csr_mmode(address));
    assert_eq!(read, [0, 0, u64::MAX]);

    let write = |csr| I::Csrrw { rd: ZERO, rs1: S1, csr };
    let mut m = machine(&[write(csr::MIE), write(csr::MIP), I::Csrrs { rd: A0, rs1: ZERO, csr: csr::MIE }]);
    (m.regs[S1 as usize], m.regs[A0 as usize]) = (u64::MAX, 1);
    assert_eq!([m.step(), m.step(), m.step()], [None; 3]);
    assert_eq!((m.pc, m.regs[A0 as usize]), (CODE + 12, 0));
}

/// Section 3.1.6.3: with `MPRV = 1` loads and stores of M-mode have the rights of the mode in `MPP`. Fetches keep those
/// of M-mode, and below M-mode the bit has no effect.
#[test]
fn mprv_checks_loads_and_stores_with_the_mode_in_mpp() {
    const MPRV: u64 = 1 << 17;
    let (user, supervisor, machine_mode) = (0, 1 << 11, 3 << 11);
    let value = 0x1122_3344_5566_7788_u64;
    for (privilege, mstatus, allowed) in [
        (PrivMode::Machine, MPRV | user, false),
        (PrivMode::Machine, MPRV | supervisor, false),
        (PrivMode::Machine, MPRV | machine_mode, true),
        (PrivMode::Machine, user, true),
        (PrivMode::User, MPRV | machine_mode, false),
    ] {
        for (insn, cause) in [
            (I::Ld { rd: T1, rs1: S0, imm: 0 }, TrapCause::LoadAccessFault),
            (I::Sd { rs1: S0, rs2: ZERO, imm: 0 }, TrapCause::StoreAccessFault),
        ] {
            let mut m = machine(&[insn]);
            m.load_ram(DATA, &value.to_le_bytes()).unwrap();
            // Below M-mode PMP allows no load and no store, and a fetch only for the last case, which needs it.
            let rights = if privilege == PrivMode::User { PMP_X } else { 0 };
            (m.pmpaddr[0], m.pmpcfg0) = (PMP_NAPOT_ALL, u64::from(PMP_A_NAPOT | rights));
            (m.priv_mode, m.mstatus) = (privilege, mstatus);
            m.step();
            let context = format!("{insn:?} in {privilege:?}, mstatus {mstatus:#x}");
            assert_eq!(trap(&m, CODE), (!allowed).then_some((cause as u64, DATA)), "{context}");
            let is_load = cause == TrapCause::LoadAccessFault;
            assert_eq!(m.regs[T1 as usize], if allowed && is_load { value } else { 0 }, "{context}");
            assert_eq!(m.peek_ram(DATA), Some(if allowed && !is_load { 0 } else { 0x88 }), "{context}");
        }
    }
}

/// Section 3.1.16: `mtval` of a misaligned access is the address of the part that faults, here the first byte that PMP
/// refuses. An aligned access is one part, and an access that leaves RAM is refused as a whole.
#[test]
fn mtval_is_the_first_byte_that_pmp_refuses() {
    let load = |width| match width {
        2 => I::Lh { rd: T1, rs1: S0, imm: 0 },
        4 => I::Lw { rd: T1, rs1: S0, imm: 0 },
        _ => I::Ld { rd: T1, rs1: S0, imm: 0 },
    };
    let store = |width| match width {
        2 => I::Sh { rs1: S0, rs2: T0, imm: 0 },
        4 => I::Sw { rs1: S0, rs2: T0, imm: 0 },
        _ => I::Sd { rs1: S0, rs2: T0, imm: 0 },
    };
    let end = RAM + 0x2000;
    for (width, address, refused, tval) in [
        (8, DATA + 9, DATA + 12, DATA + 12),
        (8, DATA + 13, DATA + 12, DATA + 13),
        (8, DATA + 8, DATA + 12, DATA + 8),
        (4, DATA + 10, DATA + 12, DATA + 12),
        (2, DATA + 11, DATA + 12, DATA + 12),
        (8, end - 7, end - 4, end - 7),
    ] {
        for (insn, cause) in [(load(width), TrapCause::LoadAccessFault), (store(width), TrapCause::StoreAccessFault)] {
            let mut m = machine(&[insn]);
            m.regs[S0 as usize] = address;
            m.priv_mode = PrivMode::User;
            (m.pmpaddr[0], m.pmpaddr[1]) = (refused >> 2, PMP_NAPOT_ALL);
            m.pmpcfg0 = u64::from(PMP_A_NA4) | u64::from(PMP_A_NAPOT | PMP_R | PMP_W | PMP_X) << 8;
            m.step();
            assert_eq!(trap(&m, CODE), Some((cause as u64, tval)), "{insn:?} at {address:#x}");
            assert!((DATA..end).all(|a| m.peek_ram(a) == Some(0)), "{insn:?} at {address:#x}");
        }
    }
}

/// Section 3.1.10, and "Zicsr" in the Unprivileged ISA: both counters can be written, and a write to `minstret` replaces
/// the count of the writing instruction. As in `Stage3Isa` the next instruction reads `v + 1` from `mcycle` and `v` from
/// `minstret`, and a trap counts in `mcycle` only.
#[test]
fn mcycle_and_minstret_count_from_the_written_value() {
    const MINSTRET: u16 = 0xB02;
    let read = |rd, csr| I::Csrrs { rd, rs1: ZERO, csr };
    let write = |csr| I::Csrrw { rd: ZERO, rs1: S1, csr };
    let run = |program: [I; 3], s1: u64| {
        let mut m = machine(&program);
        m.mtvec = CODE + 4;
        m.regs[S1 as usize] = s1;
        for _ in 0..3 {
            assert_eq!(m.step(), None);
        }
        assert_eq!(m.cycles, 3, "the budget of `run` does not depend on the CSRs");
        (m.regs[A0 as usize], m.regs[A1 as usize])
    };
    let (cycle, instret) = (read(A0, csr::MCYCLE), read(A1, MINSTRET));
    assert_eq!(run([cycle, instret, I::Fence], 0), (1, 2));
    assert_eq!(run([write(csr::MCYCLE), cycle, instret], 100), (101, 3));
    assert_eq!(run([write(MINSTRET), instret, cycle], 100), (3, 100));
    assert_eq!(run([write(csr::MCYCLE), cycle, instret], u64::MAX), (0, 3));
    assert_eq!(run([I::Ecall, cycle, instret], 0), (2, 2));
    // The trap that stops the machine does not count either.
    let mut m = machine(&[I::Fence, I::Ecall]);
    m.mtvec = 0;
    assert!(m.step().is_none() && m.step().is_some());
    assert_eq!([csr::MCYCLE, MINSTRET].map(|address| m.read_csr_mmode(address)), [2, 1]);
}

/// UXL has to hold a legal value from the start: 2 stands for 64 bits.
#[test]
fn user_mode_has_64_bits_after_reset() {
    assert_eq!(Rv64Emulator::new().read_csr_mmode(csr::MSTATUS), 2 << 32);
}
