//! Differential fuzz test: each RV64 gate against the emulator.
//!
//! Property: if a gate admits a program, then every run of it on `Rv64Emulator`, from any
//! register contents, ends in the authorised exit `ECALL`, within the cycle bound the gate
//! accepted, without a trap and without a load or store outside the header's windows.
//!
//! `cargo test` checks a fixed number of programs from a fixed seed. For a longer run:
//!
//! ```text
//! GATE_FUZZ_SECS=300 GATE_FUZZ_SEED=7 cargo test --release -p vm-isa-rv64 --test gate_fuzz -- --nocapture
//! ```
//!
//! `GATE_FUZZ_THREADS` sets the thread count of such a run (default 4). A failure prints a
//! shrunk program and a `GATE_FUZZ_REPLAY=...` line that checks that one program again.

use std::time::{Duration, Instant};

use vm_isa_rv64::decode::{Instruction as I, decode, encode, reg::*};
use vm_isa_rv64::exec::{HaltReason, PrivMode, Rv64Emulator};
use vm_isa_rv64::kernel::*;
use vm_isa_rv64::stage0_vcg::{STAGE0_VCG_PACKED_CNF_LEN, emit_rv64_stage0_vcg_packed_cnf};
use vm_isa_rv64::verify::{VerifyConfig, verify_bundle};
use vm_pcbm_format::{PCBM_HEADER_SIZE, PcbmBundle, PcbmHeader};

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

#[derive(Clone, Debug)]
struct Program {
    words: Vec<u32>,
    entry: u32,
    wcet: u32,
    arena_size: u64,
    reg_seed: u64,
}

impl Program {
    fn text(&self) -> Vec<u8> {
        self.words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    fn header(&self, text: &[u8], wcet: u32) -> PcbmHeader {
        // CRCs are checked by `PcbmBundle::parse`, not by the gates.
        let mut raw = [0u8; PCBM_HEADER_SIZE];
        raw[..4].copy_from_slice(b"PCBM");
        let mut h = PcbmHeader::from_le_bytes(&raw);
        let spec = verified_uart_packet_kernel_spec();
        h.version = 1;
        h.isa_id = spec.isa_id;
        h.entry_offset = self.entry;
        h.text_size = text.len() as u32;
        h.wcet_cycles = wcet;
        h.cap_flags = spec.cap_flags;
        h.arena_base = spec.arena_base;
        h.arena_size = self.arena_size;
        h.mmio_base = spec.mmio_base;
        h.mmio_size = spec.mmio_size;
        h.validate_semantics().expect("generator builds valid headers");
        h
    }

    fn has_backward_branch(&self) -> bool {
        self.words.iter().any(|&w| {
            matches!(
                decode(w),
                Ok(I::Beq { imm, .. } | I::Bne { imm, .. } | I::Blt { imm, .. } | I::Bge { imm, .. }
                    | I::Bltu { imm, .. } | I::Bgeu { imm, .. } | I::Jal { imm, .. }) if imm <= 0
            )
        })
    }

    fn replay_line(&self, gate: Gate) -> String {
        let words: Vec<String> = self.words.iter().map(|w| format!("{w:08x}")).collect();
        format!(
            "GATE_FUZZ_REPLAY={gate:?}:{}:{}:{}:{}:{}",
            self.entry, self.wcet, self.arena_size, self.reg_seed, words.join(",")
        )
    }
}

const DATA: [u8; 6] = [T0, T1, T2, T3, A0, A1];
const BASES: [u8; 4] = [S0, S0, S1, S2];
const IMMS: [i32; 20] =
    [0, 1, 1, 1, 2, 3, 4, 7, 8, 8, 16, 63, 64, 255, 2040, 2047, -1, -1, -8, -2048];
/// `T4` holds addresses: computed right before use, or left over from earlier code.
const PTR: u8 = T4;

/// Random structured program: straight-line code, forward ifs, counted loops, early exits
/// and calls, each of them sometimes wrong, followed by a few random edits.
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

    /// Points the branch or jump at `at` to `target`.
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

    /// Load or store through a region base, plus an index that is usually masked or guarded.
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
                // if (idx < limit) access(base + idx)
                let limit = self.r.pick(&[1, 8, 57, 63, 64, 64, 65, 128]);
                self.li(T5, limit);
                guard = Some(self.p.len());
                self.p.push(I::Bgeu { rs1: idx, rs2: T5, imm: 12 });
            }
            _ => {
                // index read from memory, sign- or zero-extended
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

    /// Counted loop with a register pair that is usually, but not always, sound.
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
        // `break`: usually lands right behind the loop, sometimes left to the outer loop.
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
                    // if (cond) { ... } [else { ... }]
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
                    // break
                    breaks.push(self.p.len());
                    let (a, b) = (self.data_reg_or_zero(), self.data_reg_or_zero());
                    let b = self.branch(a, b, 8);
                    self.p.push(b);
                }
                18 if self.r.chance(30) => self.exit(),
                19 if self.r.chance(30) => {
                    // call; the callee's `ret` is somewhere below or missing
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

    /// One random edit: retarget a branch, drop, swap, duplicate or change an instruction.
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
    // s0 = arena start, s1 = last 64 bytes of the arena, s2 = UART, s3 = Monitor RAM.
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
    Program { words, entry, wcet: r.pick(&[32, 100, 400, 2000, 20_000]), arena_size, reg_seed: r.next() }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Gate {
    /// `emit_rv64_stage0_vcg_packed_cnf`, the on-target gate.
    Stage0,
    /// `verify_bundle`, the host verifier.
    Host,
}

/// The cycle bound the gate commits to, or `None` if it rejects.
fn admitted_bound(gate: Gate, prog: &Program, text: &[u8], wcet: u32) -> Option<u64> {
    let header = prog.header(text, wcet);
    match gate {
        Gate::Stage0 => {
            let mut cnf = [0u8; STAGE0_VCG_PACKED_CNF_LEN];
            emit_rv64_stage0_vcg_packed_cnf(
                &header, text, UMODE_CODE_BASE, STAGE0_MONITOR_BASE, STAGE0_MONITOR_SIZE, &mut cnf,
            )
            .ok()
            .map(|_| wcet as u64)
        }
        Gate::Host => verify_bundle(&PcbmBundle { header, text, proof: &[] }, &VerifyConfig::default())
            .ok()
            .map(|rep| rep.proved_wcet_cycles),
    }
}

/// Runs the program once; `Ok(cycles)` if it exits cleanly within `bound` cycles.
fn execute(prog: &Program, text: &[u8], run: u64, bound: u64) -> Result<u64, String> {
    let mut emu = Rv64Emulator::new();
    emu.load_ram(UMODE_CODE_BASE, text).unwrap();
    emu.configure_stage0_pmp();
    emu.priv_mode = PrivMode::User;
    emu.pc = UMODE_CODE_BASE + prog.entry as u64;
    let mut r = Rng(prog.reg_seed ^ run.wrapping_mul(0xD6E8_FEB8_6659_FD93));
    if run > 0 {
        for x in &mut emu.regs[1..] {
            let small = r.next() >> r.below(64);
            let near = r.below(130) as u64;
            *x = r.pick(&[0, 1, near, near, small, small, !small, u64::MAX, 1 << 63, UMODE_ARENA_BASE, STAGE0_MONITOR_BASE]);
        }
    }
    let inside = |lo: u64, len: u64, a: u64, w: u64| a >= lo && a - lo < len && len - (a - lo) >= w;
    for cycles in 1..=bound {
        let pc = emu.pc;
        let insn = prog.words.get(pc.wrapping_sub(UMODE_CODE_BASE) as usize / 4).map(|&w| decode(w));
        let access = match insn {
            Some(Ok(I::Lb { rs1, imm, .. } | I::Lbu { rs1, imm, .. })) => Some((rs1, imm, 1, true)),
            Some(Ok(I::Lh { rs1, imm, .. } | I::Lhu { rs1, imm, .. })) => Some((rs1, imm, 2, true)),
            Some(Ok(I::Lw { rs1, imm, .. } | I::Lwu { rs1, imm, .. })) => Some((rs1, imm, 4, true)),
            Some(Ok(I::Ld { rs1, imm, .. })) => Some((rs1, imm, 8, true)),
            Some(Ok(I::Sb { rs1, imm, .. })) => Some((rs1, imm, 1, false)),
            Some(Ok(I::Sh { rs1, imm, .. })) => Some((rs1, imm, 2, false)),
            Some(Ok(I::Sw { rs1, imm, .. })) => Some((rs1, imm, 4, false)),
            Some(Ok(I::Sd { rs1, imm, .. })) => Some((rs1, imm, 8, false)),
            _ => None,
        };
        if let Some((rs1, imm, width, load)) = access {
            let ea = emu.regs[rs1 as usize].wrapping_add(imm as i64 as u64);
            if !(inside(UMODE_ARENA_BASE, prog.arena_size, ea, width)
                || inside(UART0_MMIO_BASE, UART0_MMIO_SIZE, ea, width)
                || load && inside(UMODE_CODE_BASE, text.len() as u64, ea, width))
            {
                return Err(format!("{width}-byte access to {ea:#x} at pc {pc:#x}, cycle {cycles}"));
            }
        }
        match emu.step() {
            None => {}
            Some(HaltReason::UmodeEcall { syscall_id: PCBM_ECALL_EXIT, .. }) => return Ok(cycles),
            Some(other) => return Err(format!("{other:x?} after {cycles} cycles")),
        }
    }
    Err(format!("still running after its bound of {bound} cycles"))
}

/// `None` if the gate rejects, otherwise whether the property holds.
fn check(gate: Gate, prog: &Program) -> Option<Result<(), String>> {
    let text = prog.text();
    let bound = admitted_bound(gate, prog, &text, prog.wcet)?;
    let mut longest = 0;
    for run in 0..3 {
        match execute(prog, &text, run, bound) {
            Ok(cycles) => longest = longest.max(cycles),
            Err(e) => return Some(Err(format!("run {run}: {e}"))),
        }
    }
    // The bound must also hold when it is tight: a header budget one cycle below an
    // observed run has to be refused.
    if longest > 1 && admitted_bound(gate, prog, &text, longest as u32 - 1).is_some() {
        return Some(Err(format!("runs {longest} cycles but is admitted with budget {}", longest - 1)));
    }
    Some(Ok(()))
}

fn report(gate: Gate, prog: &Program, why: &str) -> String {
    // Shrink: replace instructions by no-ops while the violation remains.
    let (mut p, mut why) = (prog.clone(), why.to_string());
    for i in 0..p.words.len() {
        let old = std::mem::replace(&mut p.words[i], 0x13);
        match check(gate, &p) {
            Some(Err(e)) => why = e,
            _ => p.words[i] = old,
        }
    }
    let mut out = format!("{gate:?} gate admitted a bad program: {why}\n");
    for (i, &w) in p.words.iter().enumerate().filter(|(_, w)| **w != 0x13) {
        out += &format!("  [{i:3}] {}\n", decode(w).map_or("undecodable".into(), |d| format!("{d:?}")));
    }
    out + &p.replay_line(gate)
}

#[derive(Default)]
struct Tally {
    programs: u64,
    admitted: u64,
    with_loops: u64,
    loops_admitted: u64,
    violations: u64,
    first: Option<(Duration, String)>,
}

fn campaign(gate: Gate, seed: u64, programs: u64, limit: Option<Duration>) -> Tally {
    let start = Instant::now();
    let mut t = Tally::default();
    let base = Rng(seed).next();
    while t.programs < programs {
        if t.programs % 256 == 0 && limit.is_some_and(|l| start.elapsed() >= l) {
            break;
        }
        let prog = generate(Rng(base.wrapping_add(t.programs)).next());
        t.programs += 1;
        let looping = prog.has_backward_branch();
        t.with_loops += looping as u64;
        let Some(result) = check(gate, &prog) else { continue };
        t.admitted += 1;
        t.loops_admitted += looping as u64;
        if let Err(why) = result {
            t.violations += 1;
            t.first.get_or_insert_with(|| (start.elapsed(), report(gate, &prog, &why)));
        }
    }
    t
}

fn env<T: std::str::FromStr>(name: &str) -> Option<T> {
    std::env::var(name).ok().map(|v| v.parse().ok().unwrap_or_else(|| panic!("bad {name}={v}")))
}

fn fuzz(gate: Gate) {
    if let Ok(line) = std::env::var("GATE_FUZZ_REPLAY") {
        let f: Vec<&str> = line.split(':').collect();
        if f[0] == format!("{gate:?}") {
            let prog = Program {
                entry: f[1].parse().unwrap(),
                wcet: f[2].parse().unwrap(),
                arena_size: f[3].parse().unwrap(),
                reg_seed: f[4].parse().unwrap(),
                words: f[5].split(',').map(|w| u32::from_str_radix(w, 16).unwrap()).collect(),
            };
            match check(gate, &prog) {
                None => println!("{gate:?}: rejected"),
                Some(Ok(())) => println!("{gate:?}: admitted, and the property holds"),
                Some(Err(why)) => panic!("{}", report(gate, &prog, &why)),
            }
        }
        return;
    }
    let seed: u64 = env("GATE_FUZZ_SEED").unwrap_or(1);
    let start = Instant::now();
    let tallies = match env::<u64>("GATE_FUZZ_SECS") {
        None => vec![campaign(gate, seed, 60_000, None)],
        Some(secs) => {
            let threads = env::<u64>("GATE_FUZZ_THREADS").unwrap_or(4);
            let limit = Some(Duration::from_secs(secs));
            let workers: Vec<_> = (0..threads)
                .map(|k| {
                    let s = Rng(seed ^ (k << 32)).next();
                    std::thread::spawn(move || campaign(gate, s, u64::MAX, limit))
                })
                .collect();
            workers.into_iter().map(|w| w.join().unwrap()).collect()
        }
    };
    let sum = |f: fn(&Tally) -> u64| tallies.iter().map(f).sum::<u64>();
    let (n, admitted, bad) = (sum(|t| t.programs), sum(|t| t.admitted), sum(|t| t.violations));
    let (loops, loops_admitted) = (sum(|t| t.with_loops), sum(|t| t.loops_admitted));
    println!(
        "{gate:?}: seed {seed}, {n} programs ({:.0}/s), {admitted} admitted ({:.1}%), \
         {loops_admitted} of {loops} with a backward branch admitted ({:.1}%), {bad} violations",
        n as f64 / start.elapsed().as_secs_f64(),
        100.0 * admitted as f64 / n as f64,
        100.0 * loops_admitted as f64 / loops as f64,
    );
    if let Some((after, text)) = tallies.into_iter().filter_map(|t| t.first).min_by_key(|f| f.0) {
        panic!("first violation after {after:?}\n{text}");
    }
    // Guard against a generator or gate change that makes the test vacuous.
    assert!(admitted * 20 > n, "gate admits under 5% of the generated programs");
    assert!(loops_admitted * 50 > loops, "gate admits under 2% of the programs with loops");
}

#[test]
fn stage0_gate_admits_only_programs_that_finish_cleanly() {
    fuzz(Gate::Stage0);
}

#[test]
fn host_verifier_admits_only_programs_that_finish_cleanly() {
    fuzz(Gate::Host);
}
