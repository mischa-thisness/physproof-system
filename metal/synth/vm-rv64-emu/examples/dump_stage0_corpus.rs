//! Dumps a corpus of RV64 programs and the verdict of the on-target Stage-0 gate on each.
//!
//! The corpus has three parts: every program and header that a `stage0_*` test in
//! `tests/gate_regressions.rs` hands to the gate (`regression`), the RV64 `.pcbm` fixtures of
//! `vm-integration` (`fixture`), and programs from a copy of the generator in
//! `tests/gate_fuzz.rs` (`fuzz`). `scripts/diff_stage0_gate.py` compares the verdicts with
//! the Lean model of the gate.
//!
//! ```text
//! cargo run --release -q -p vm-rv64-emu --example dump_stage0_corpus -- [--fuzz N] [--seed S]
//! ```
//!
//! Prints one JSON object `{"cases":[...]}`. A verdict is `Ok` or the `Debug` form of the
//! `Stage0VcgError`.

use vm_pcbm_format::{PCBM_HEADER_SIZE, PcbmBundle, PcbmHeader, PcbmSpec, encode_pcbm};
use vm_rv64_emu::decode::{Instruction as I, encode, encode_const, reg::*};
use vm_rv64_emu::exec::{HaltReason, Rv64Emulator};
use vm_rv64_emu::kernel::*;
use vm_rv64_emu::stage0_vcg::{STAGE0_VCG_PACKED_CNF_LEN, emit_rv64_stage0_vcg_packed_cnf};

// ----------------------------------------------------------------------------
// Output
// ----------------------------------------------------------------------------

fn verdict(header: &PcbmHeader, text: &[u8]) -> String {
    let mut cnf = [0u8; STAGE0_VCG_PACKED_CNF_LEN];
    match emit_rv64_stage0_vcg_packed_cnf(
        header,
        text,
        UMODE_CODE_BASE,
        STAGE0_MONITOR_BASE,
        STAGE0_MONITOR_SIZE,
        &mut cnf,
    ) {
        Ok(_) => "Ok".into(),
        Err(e) => format!("{e:?}"),
    }
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn case(name: &str, kind: &str, h: &PcbmHeader, text: &[u8]) -> String {
    let hex: String = text.iter().map(|b| format!("{b:02x}")).collect();
    format!(
        "{{\"name\":{},\"kind\":\"{kind}\",\"isa_id\":{},\"entry_offset\":{},\"wcet_cycles\":{},\
         \"cap_flags\":{},\"arena_base\":{},\"arena_size\":{},\"mmio_base\":{},\"mmio_size\":{},\
         \"code_base\":{},\"monitor_base\":{},\"monitor_size\":{},\"text_hex\":\"{hex}\",\"rust\":{}}}",
        json_str(name),
        h.isa_id,
        h.entry_offset,
        h.wcet_cycles,
        h.cap_flags,
        h.arena_base,
        h.arena_size,
        h.mmio_base,
        h.mmio_size,
        UMODE_CODE_BASE,
        STAGE0_MONITOR_BASE,
        STAGE0_MONITOR_SIZE,
        json_str(&verdict(h, text)),
    )
}

// ----------------------------------------------------------------------------
// Regression programs (`tests/gate_regressions.rs`)
// ----------------------------------------------------------------------------

fn text(program: &[I]) -> Vec<u8> {
    program.iter().flat_map(|&i| encode_const(i).to_le_bytes()).collect()
}

fn spec(wcet_cycles: u32) -> PcbmSpec {
    PcbmSpec { wcet_cycles, ..verified_uart_packet_kernel_spec() }
}

fn exit_cycles(program: &[I], entry: u32) -> u64 {
    let out = Rv64Emulator::new().run_umode_payload(&text(program), entry, 42, 16, 3_000_000);
    assert!(matches!(out.halt, HaltReason::UmodeEcall { syscall_id: PCBM_ECALL_EXIT, .. }), "{:x?}", out.halt);
    out.cycles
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
const ARENA: [I; 2] = [I::Lui { rd: S0, imm: 0x4001_8000 }, I::Slli { rd: S0, rs1: S0, shamt: 1 }];
const ARENA_TAIL: [I; 3] = [
    I::Lui { rd: S0, imm: 0x4002_0000 },
    I::Slli { rd: S0, rs1: S0, shamt: 1 },
    addi(S0, S0, -64),
];
const MONITOR: [I; 2] = [I::Lui { rd: S1, imm: 0x4000_0000 }, I::Slli { rd: S1, rs1: S1, shamt: 1 }];

macro_rules! program {
    ($($part:expr),* $(,)?) => { [$(&$part[..]),*].concat() };
}

fn regressions() -> Vec<(String, Vec<I>, PcbmSpec)> {
    let mut v: Vec<(String, Vec<I>, PcbmSpec)> = Vec::new();
    let mut add = |name: &str, p: Vec<I>, s: PcbmSpec| v.push((name.into(), p, s));

    add(
        "stage0_rejects_branch_to_itself",
        program!([I::Beq { rs1: ZERO, rs2: ZERO, imm: 0 }], EXIT),
        spec(4096),
    );

    for (tag, skip) in [("beq", I::Beq { rs1: ZERO, rs2: ZERO, imm: 8 }), ("jal", I::Jal { rd: ZERO, imm: 8 })] {
        let p = program!(
            [li(T0, 0), li(T1, 8), skip, addi(T0, T0, 1), I::Bltu { rs1: T0, rs2: T1, imm: -8 }],
            EXIT,
        );
        add(&format!("stage0_rejects_loop_whose_increment_is_skipped/{tag}"), p, spec(4096));
    }

    add(
        "stage0_rejects_store_through_pointer_changed_in_an_earlier_iteration",
        program!(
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
        ),
        spec(4096),
    );

    add(
        "stage0_rejects_induction_value_past_the_limit",
        program!(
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
        ),
        spec(4096),
    );

    add(
        "stage0_rejects_induction_value_that_starts_past_the_limit",
        program!(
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
        ),
        spec(4096),
    );

    let p = program!(ARENA, [sb(S0)], EXIT);
    add("stage0_rejects_entry_offset_that_skips_the_setup/entry0", p.clone(), spec(4096));
    add(
        "stage0_rejects_entry_offset_that_skips_the_setup/entry8",
        p,
        PcbmSpec { entry_offset: 8, ..spec(4096) },
    );

    add(
        "stage0_rejects_loop_exit_with_the_state_of_a_later_iteration",
        program!(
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
        ),
        spec(4096),
    );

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
        add(&format!("stage0_rejects_jump_that_skips_the_bound_setup/imm{imm}"), p, spec(4096));
    }

    add(
        "stage0_rejects_nested_loops_and_a_decreasing_second_write/nested",
        program!(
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
        ),
        spec(4096),
    );
    add(
        "stage0_rejects_nested_loops_and_a_decreasing_second_write/down",
        program!(
            [
                li(T0, 0),
                li(T1, 4),
                addi(T0, T0, 1),
                addi(T0, T0, -1),
                I::Bltu { rs1: T0, rs2: T1, imm: -8 },
            ],
            EXIT,
        ),
        spec(4096),
    );

    add(
        "stage0_rejects_store_into_code_even_if_the_header_calls_it_arena",
        program!([I::Auipc { rd: S0, imm: 0 }, I::Sw { rs1: S0, rs2: ZERO, imm: 0 }], EXIT),
        PcbmSpec { arena_base: UMODE_CODE_BASE, ..spec(4096) },
    );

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
    add("stage0_rejects_index_one_past_a_bound_check/guarded65", guarded(65), spec(4096));
    add("stage0_rejects_index_one_past_a_bound_check/guarded64", guarded(64), spec(4096));

    add(
        "stage0_rejects_pointer_that_wraps_before_its_bound_check",
        program!(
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
        ),
        spec(4096),
    );

    let p = program!([I::Lui { rd: S1, imm: UART0_MMIO_BASE as i32 }, sb(S1)], EXIT);
    add("stage0_rejects_mmio_without_capability/caps", p.clone(), spec(256));
    add(
        "stage0_rejects_mmio_without_capability/cap_flags0",
        p,
        PcbmSpec { cap_flags: 0, ..spec(256) },
    );

    let p = program!(
        ARENA,
        [
            li(T0, 0),
            li(T1, 8),
            I::Beq { rs1: A0, rs2: ZERO, imm: 8 },
            li(T3, 1),
            I::Add { rd: T2, rs1: S0, rs2: T0 },
            sb(T2),
            I::Beq { rs1: A1, rs2: ZERO, imm: 12 },
            addi(T0, T0, 1),
            I::Bltu { rs1: T0, rs2: T1, imm: -24 },
            li(T0, 0),
            li(T1, 31),
            I::Add { rd: T2, rs1: S0, rs2: T0 },
            sb(T2),
            addi(T0, T0, 2),
            I::Bltu { rs1: T0, rs2: T1, imm: -12 },
        ],
        EXIT,
    );
    let cycles = exit_cycles(&p, 0);
    add("stage0_admits_branches_breaks_and_repeated_registers_in_loops/wcet4096", p.clone(), spec(4096));
    add(
        "stage0_admits_branches_breaks_and_repeated_registers_in_loops/wcet_cycles_minus_1",
        p,
        spec(cycles as u32 - 1),
    );

    add(
        "stage0_admits_entry_behind_other_code",
        program!(EXIT, ARENA, [sb(S0)], EXIT),
        PcbmSpec { entry_offset: 8, ..spec(64) },
    );
    v
}

// ----------------------------------------------------------------------------
// Fuzz programs (condensed copy of the generator in `tests/gate_fuzz.rs`)
// ----------------------------------------------------------------------------

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

struct Program {
    words: Vec<u32>,
    entry: u32,
    wcet: u32,
    arena_size: u64,
}

impl Program {
    fn text(&self) -> Vec<u8> {
        self.words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    fn header(&self, text: &[u8]) -> PcbmHeader {
        let mut raw = [0u8; PCBM_HEADER_SIZE];
        raw[..4].copy_from_slice(b"PCBM");
        let mut h = PcbmHeader::from_le_bytes(&raw);
        let spec = verified_uart_packet_kernel_spec();
        h.version = 1;
        h.isa_id = spec.isa_id;
        h.entry_offset = self.entry;
        h.text_size = text.len() as u32;
        h.wcet_cycles = self.wcet;
        h.cap_flags = spec.cap_flags;
        h.arena_base = spec.arena_base;
        h.arena_size = self.arena_size;
        h.mmio_base = spec.mmio_base;
        h.mmio_size = spec.mmio_size;
        h.validate_semantics().expect("generator builds valid headers");
        h
    }
}

const DATA: [u8; 6] = [T0, T1, T2, T3, A0, A1];
const BASES: [u8; 4] = [S0, S0, S1, S2];
const IMMS: [i32; 20] =
    [0, 1, 1, 1, 2, 3, 4, 7, 8, 8, 16, 63, 64, 255, 2040, 2047, -1, -1, -8, -2048];
const PTR: u8 = T4;

struct Gen<'a> {
    r: &'a mut Rng,
    p: Vec<I>,
}

impl Gen<'_> {
    fn li(&mut self, rd: u8, imm: i32) {
        self.p.push(I::Addi { rd, rs1: ZERO, imm });
    }

    fn exit(&mut self) {
        self.li(A7, 93);
        self.p.push(I::Ecall);
    }

    fn branch(&mut self, rs1: u8, rs2: u8, imm: i32) -> I {
        match self.r.below(8) {
            0 => I::Beq { rs1, rs2, imm },
            1 => I::Bne { rs1, rs2, imm },
            2 => I::Blt { rs1, rs2, imm },
            3 => I::Bge { rs1, rs2, imm },
            4 | 5 => I::Bltu { rs1, rs2, imm },
            _ => I::Bgeu { rs1, rs2, imm },
        }
    }

    fn aim(&mut self, at: usize, target: usize) {
        let d = (target as i32 - at as i32) * 4;
        match &mut self.p[at] {
            I::Beq { imm, .. } | I::Bne { imm, .. } | I::Blt { imm, .. } | I::Bge { imm, .. }
            | I::Bltu { imm, .. } | I::Bgeu { imm, .. } | I::Jal { imm, .. } => *imm = d,
            _ => {}
        }
    }

    fn data_reg_or_zero(&mut self) -> u8 {
        if self.r.chance(15) { ZERO } else { self.r.pick(&DATA) }
    }

    fn alu(&mut self) {
        let (rd, rs1, rs2) = (self.r.pick(&DATA), self.r.pick(&DATA), self.r.pick(&DATA));
        let (imm, shamt) = (self.r.pick(&IMMS), self.r.below(8) as u8);
        let i = match self.r.below(25) {
            0..=3 => I::Addi { rd, rs1: ZERO, imm },
            4 | 5 => I::Addi { rd, rs1, imm },
            6 => I::Addi { rd, rs1: rd, imm: 1 },
            7 => I::Add { rd, rs1, rs2 },
            8 | 9 => I::Andi { rd, rs1, imm: self.r.pick(&[0, 1, 7, 15, 63, 63, 127, 2047, -8]) },
            10 => I::Slli { rd, rs1, shamt },
            11 => I::Srli { rd, rs1, shamt: shamt + 56 },
            12 => I::Sub { rd, rs1, rs2 },
            13 => match self.r.below(4) {
                0 => I::Xor { rd, rs1, rs2 },
                1 => I::Or { rd, rs1, rs2 },
                2 => I::Xori { rd, rs1, imm },
                _ => I::Ori { rd, rs1, imm },
            },
            14 => match self.r.below(4) {
                0 => I::Mul { rd, rs1, rs2 },
                1 => I::Mulhu { rd, rs1, rs2 },
                2 => I::Srai { rd, rs1, shamt },
                _ => I::And { rd, rs1, rs2 },
            },
            15 => match self.r.below(4) {
                0 => I::Sltu { rd, rs1, rs2 },
                1 => I::Sltiu { rd, rs1, imm },
                2 => I::Slt { rd, rs1, rs2 },
                _ => I::Slti { rd, rs1, imm },
            },
            16 => match self.r.below(5) {
                0 => I::Addiw { rd, rs1, imm },
                1 => I::Addw { rd, rs1, rs2 },
                2 => I::Sll { rd, rs1, rs2 },
                3 => I::Srl { rd, rs1, rs2 },
                _ => I::Sra { rd, rs1, rs2 },
            },
            17 => I::Lui { rd, imm: self.r.pick(&[0, 0x1000, 0x1_0000, 0x1000_0000, 0x4000_0000, -0x1000]) },
            18 => I::Auipc { rd, imm: self.r.pick(&[0, 0, 0x1000, 0x1_0000]) },
            19 => I::Fence,
            20 | 21 => I::Addi { rd: PTR, rs1: self.r.pick(&BASES), imm: self.r.pick(&[0, 0, 0, 8, 56]) },
            22 => I::Addi { rd: PTR, rs1: PTR, imm: self.r.pick(&[1, 8, 8, 64, -8, 2047]) },
            _ => I::Addi { rd, rs1: self.r.pick(&BASES), imm: self.r.pick(&IMMS) },
        };
        self.p.push(i);
    }

    fn mem(&mut self) {
        let base = if self.r.chance(4) { S3 } else { self.r.pick(&BASES) };
        let mut idx = self.r.pick(&DATA);
        let mut guard = None;
        match self.r.below(12) {
            0..=3 => return self.access(base),
            4 | 5 => return self.access(PTR),
            6 => return self.access(idx),
            7..=9 => {
                self.p.push(I::Andi { rd: PTR, rs1: idx, imm: self.r.pick(&[7, 15, 63, 63, 127]) });
                idx = PTR;
            }
            10 => {
                let limit = self.r.pick(&[1, 8, 57, 63, 64, 64, 65, 128]);
                self.li(T5, limit);
                guard = Some(self.p.len());
                self.p.push(I::Bgeu { rs1: idx, rs2: T5, imm: 12 });
            }
            _ => {
                let (rs1, imm) = (self.r.pick(&[S0, S1]), 0);
                self.p.push(I::Sb { rs1, rs2: idx, imm });
                self.p.push(if self.r.chance(50) { I::Lb { rd: idx, rs1, imm } } else { I::Lbu { rd: idx, rs1, imm } });
            }
        }
        self.p.push(I::Add { rd: PTR, rs1: base, rs2: idx });
        self.access(PTR);
        if let Some(at) = guard {
            let here = self.p.len();
            self.aim(at, here);
        }
    }

    fn access(&mut self, rs1: u8) {
        let imm = self.r.pick(&[0, 0, 0, 0, 1, 4, 8, 56, 60, 63, -1, -8, 2047]);
        let (rd, rs2) = (self.r.pick(&DATA), self.r.pick(&DATA));
        self.p.push(match self.r.below(14) {
            0 | 1 => I::Lbu { rd, rs1, imm },
            2 => I::Lb { rd, rs1, imm },
            3 => I::Lh { rd, rs1, imm },
            4 => I::Lhu { rd, rs1, imm },
            5 => I::Lw { rd, rs1, imm },
            6 => I::Lwu { rd, rs1, imm },
            7 => I::Ld { rd, rs1, imm },
            8 | 9 => I::Sb { rs1, rs2, imm },
            10 => I::Sh { rs1, rs2, imm },
            11 => I::Sw { rs1, rs2, imm },
            _ => I::Sd { rs1, rs2, imm },
        });
    }

    fn counted_loop(&mut self, depth: usize, exits: &mut Vec<usize>) {
        let iv = self.r.pick(&[T0, T1, T2, T3]);
        let bound = if self.r.chance(95) { self.r.pick(&[T5, T5, T6, T1]) } else { iv };
        let shape = self.r.below(20);
        let down = shape >= 17;
        if self.r.chance(92) {
            let start = if down {
                self.r.pick(&[0, 1, 2, 4, 5, 8, 16])
            } else {
                self.r.pick(&[0, 0, 0, 0, 1, 2, 8, 9, 100, -1])
            };
            self.li(iv, start);
        }
        if !down && self.r.chance(92) {
            let limit = self.r.pick(&[1, 2, 3, 4, 8, 8, 9, 16, 33, 0, -1, 2047]);
            self.li(bound, limit);
        }
        let step = match (down, self.r.below(12)) {
            (false, 0) => 2,
            (false, 1) => 3,
            (false, 2) => 0,
            (false, 3) => -1,
            (false, 4) => 2047,
            (true, 0) => -2,
            (true, 1) => -3,
            (true, 2) => 1,
            (true, _) => -1,
            _ => 1,
        };
        let walk = self.r.chance(15);
        if walk {
            self.p.push(I::Addi { rd: PTR, rs1: S0, imm: 0 });
        }
        let head = self.p.len();
        let mut breaks = Vec::new();
        let early = self.r.chance(20);
        let advance = |g: &mut Self| {
            let guarded = g.r.chance(6).then(|| {
                let (a, b) = (g.data_reg_or_zero(), g.data_reg_or_zero());
                let b = g.branch(a, b, 8);
                g.p.push(b);
                g.p.len() - 1
            });
            g.p.push(I::Addi { rd: iv, rs1: iv, imm: step });
            if let Some(at) = guarded {
                let to = g.p.len();
                g.aim(at, to);
            }
        };
        if early {
            advance(self);
        }
        if walk {
            self.access(PTR);
            let imm = self.r.pick(&[0, 1, 8, 8, 64, 2047]);
            self.p.push(I::Addi { rd: PTR, rs1: self.r.pick(&[PTR, PTR, PTR, S0]), imm });
        }
        let n = self.r.below(4);
        self.block(n, depth + 1, &mut breaks);
        if self.r.chance(4) {
            self.p.push(I::Addi { rd: bound, rs1: bound, imm: 1 });
        }
        if !early || self.r.chance(8) {
            advance(self);
        }
        let back = self.p.len();
        let close = match shape {
            0..=13 => I::Bltu { rs1: iv, rs2: bound, imm: 0 },
            14 | 15 => I::Bne { rs1: iv, rs2: bound, imm: 0 },
            16 => self.branch(iv, bound, 0),
            17 | 18 => I::Bne { rs1: iv, rs2: ZERO, imm: 0 },
            _ => I::Bltu { rs1: ZERO, rs2: iv, imm: 0 },
        };
        self.p.push(close);
        self.aim(back, head);
        let after = self.p.len();
        for b in breaks {
            if self.r.chance(80) { self.aim(b, after) } else { exits.push(b) }
        }
    }

    fn block(&mut self, stmts: usize, depth: usize, breaks: &mut Vec<usize>) {
        for _ in 0..stmts {
            match self.r.below(20) {
                0..=6 => self.alu(),
                7..=11 => self.mem(),
                12..=14 => {
                    let at = self.p.len();
                    let (a, b) = (self.data_reg_or_zero(), self.data_reg_or_zero());
                    let b = self.branch(a, b, 8);
                    self.p.push(b);
                    let n = 1 + self.r.below(2);
                    self.block(n, depth + 1, breaks);
                    if self.r.chance(25) {
                        let skip = self.p.len();
                        self.p.push(I::Jal { rd: ZERO, imm: 8 });
                        let here = self.p.len();
                        self.aim(at, here);
                        self.block(1, depth + 1, breaks);
                        let here = self.p.len();
                        self.aim(skip, here);
                    } else {
                        let here = self.p.len();
                        self.aim(at, here);
                    }
                }
                15 | 16 if depth < 3 => self.counted_loop(depth, breaks),
                17 if depth > 0 => {
                    breaks.push(self.p.len());
                    let (a, b) = (self.data_reg_or_zero(), self.data_reg_or_zero());
                    let b = self.branch(a, b, 8);
                    self.p.push(b);
                }
                18 if self.r.chance(30) => self.exit(),
                19 if self.r.chance(30) => {
                    let rd = self.r.pick(&[RA, RA, RA, PTR, T0]);
                    self.p.push(I::Jal { rd, imm: 4 * (1 + self.r.below(6)) as i32 });
                    if self.r.chance(70) {
                        self.block(1, depth + 1, breaks);
                        self.p.push(I::Jalr { rd: ZERO, rs1: RA, imm: 0 });
                    }
                }
                _ => self.alu(),
            }
        }
    }

    fn mutate(&mut self) {
        let n = self.p.len();
        let at = self.r.below(n);
        let delta = 4 * (self.r.below(9) as i32 - 4);
        match self.r.below(6) {
            0..=2 => {
                let from = (0..n).map(|k| (at + k) % n).find(|&k| {
                    matches!(self.p[k], I::Beq { .. } | I::Bne { .. } | I::Blt { .. } | I::Bge { .. }
                        | I::Bltu { .. } | I::Bgeu { .. } | I::Jal { .. })
                });
                if let Some(k) = from
                    && let I::Beq { imm, .. } | I::Bne { imm, .. } | I::Blt { imm, .. }
                    | I::Bge { imm, .. } | I::Bltu { imm, .. } | I::Bgeu { imm, .. }
                    | I::Jal { imm, .. } = &mut self.p[k]
                {
                    *imm += delta;
                }
            }
            3 => self.p[at] = I::Addi { rd: ZERO, rs1: ZERO, imm: 0 },
            4 => {
                let b = self.r.below(n);
                self.p.swap(at, b);
            }
            _ => {
                if let I::Addi { imm, .. } = &mut self.p[at] {
                    *imm = self.r.pick(&IMMS);
                }
            }
        }
    }
}

fn generate(seed: u64) -> Program {
    let mut r = Rng(seed);
    let arena_size = r.pick(&[64, 256, 4096, UMODE_ARENA_SIZE, UMODE_ARENA_SIZE]);
    let mut g = Gen { r: &mut r, p: Vec::new() };
    g.p.push(I::Lui { rd: S0, imm: (UMODE_ARENA_BASE / 2) as i32 });
    g.p.push(I::Slli { rd: S0, rs1: S0, shamt: 1 });
    if arena_size <= 4096 {
        g.p.push(I::Addi { rd: S1, rs1: S0, imm: (arena_size as i32 - 64).min(2047) });
    } else {
        g.p.push(I::Lui { rd: S1, imm: ((UMODE_ARENA_BASE + arena_size) / 2) as i32 });
        g.p.push(I::Slli { rd: S1, rs1: S1, shamt: 1 });
        g.p.push(I::Addi { rd: S1, rs1: S1, imm: -64 });
    }
    g.p.push(I::Lui { rd: S2, imm: UART0_MMIO_BASE as i32 });
    if g.r.chance(20) {
        g.p.push(I::Lui { rd: S3, imm: 0x4000_0000 });
        g.p.push(I::Slli { rd: S3, rs1: S3, shamt: 1 });
    }
    let stmts = 1 + g.r.below(7);
    g.block(stmts, 0, &mut Vec::new());
    g.exit();
    for _ in 0..g.r.pick(&[0, 0, 0, 1, 1, 2, 3]) {
        g.mutate();
    }
    let words: Vec<u32> = g.p.iter().map(|&i| encode(i).unwrap_or(0x13)).collect();
    let entry = if r.chance(5) { 4 * r.below(words.len()) as u32 } else { 0 };
    Program { words, entry, wcet: r.pick(&[32, 100, 400, 2000, 20_000]), arena_size }
}

// ----------------------------------------------------------------------------
// Driver
// ----------------------------------------------------------------------------

fn main() {
    let (mut fuzz, mut seed) = (2000u64, 1u64);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut value = |name: &str| -> u64 {
            let v = args.next().unwrap_or_else(|| panic!("{name} needs a value"));
            v.parse().unwrap_or_else(|_| panic!("bad {name} {v}"))
        };
        match a.as_str() {
            "--fuzz" => fuzz = value("--fuzz"),
            "--seed" => seed = value("--seed"),
            other => panic!("unknown argument {other}; usage: [--fuzz N] [--seed S]"),
        }
    }

    let mut cases = Vec::new();
    for (name, p, s) in regressions() {
        let blob = encode_pcbm(&s, &text(&p), &[]).unwrap();
        let bundle = PcbmBundle::parse(&blob).unwrap();
        cases.push(case(&name, "regression", &bundle.header, bundle.text));
    }

    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../integration/vm-integration/fixtures");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "pcbm"))
        .collect();
    files.sort();
    let rv64 = verified_uart_packet_kernel_spec().isa_id;
    for path in files {
        let blob = std::fs::read(&path).unwrap();
        let Ok(bundle) = PcbmBundle::parse(&blob) else { continue };
        if bundle.header.isa_id != rv64 {
            continue;
        }
        let name = format!("fixture/{}", path.file_name().unwrap().to_string_lossy());
        cases.push(case(&name, "fixture", &bundle.header, bundle.text));
    }

    let base = Rng(seed).next();
    for i in 0..fuzz {
        let prog = generate(Rng(base.wrapping_add(i)).next());
        let text = prog.text();
        cases.push(case(&format!("fuzz/{i}"), "fuzz", &prog.header(&text), &text));
    }

    println!("{{\"cases\":[\n{}\n]}}", cases.join(",\n"));
}
