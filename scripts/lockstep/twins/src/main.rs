//! `lockstep-twins <model> <programs>` runs every program in the file on one of the Rust machine
//! models and prints one line per step. `scripts/lockstep/README.md` describes both formats.
//!
//! - `soc-wasm` is the SoC core that the public site runs.
//! - `vm-rv64-emu` is the emulator that the fuzz test of the program gates uses.

use std::fmt::Write as _;
use std::io::Write as _;

use physproof_soc_wasm::SocMachine;
use vm_rv64_emu::exec::{HaltReason, PrivMode, Rv64Emulator};

const DRAM_BASE: u64 = 0x8000_0000;
const DRAM_SIZE: usize = 0x1_0000;
/// Reset value of `mstatus` in the Lean models: `MPP = 3`, `UXL = SXL = 2`.
const MSTATUS_RESET: u64 = 0xA_0000_1800;

/// CSRs in the order in which the trace lists them.
const CSRS: [(&str, u16); 23] = [
    ("mstatus", 0x300), ("mtvec", 0x305), ("mepc", 0x341), ("mcause", 0x342), ("mtval", 0x343), ("satp", 0x180),
    ("pmpcfg0", 0x3A0), ("pmpaddr0", 0x3B0), ("pmpaddr1", 0x3B1), ("pmpaddr2", 0x3B2), ("pmpaddr3", 0x3B3),
    ("pmpaddr4", 0x3B4), ("pmpaddr5", 0x3B5), ("pmpaddr6", 0x3B6), ("pmpaddr7", 0x3B7),
    ("stvec", 0x105), ("sscratch", 0x140), ("sepc", 0x141), ("scause", 0x142), ("stval", 0x143),
    ("mscratch", 0x340), ("menvcfg", 0x30A), ("senvcfg", 0x10A),
];

/// Why a machine makes no further step.
enum Stop {
    Halted,
    /// A trap while `mtvec` is 0. Only the emulator stops there.
    Trap { cause: u64, tval: u64 },
}

trait Model {
    /// The machine after reset, with `image` in DRAM.
    fn load(image: &[u8]) -> Self;
    fn step(&mut self) -> Option<Stop>;
    fn pc(&self) -> u64;
    fn privilege(&self) -> u8;
    fn reg(&self, index: usize) -> u64;
    fn csr(&self, address: u16) -> u64;
    fn dram(&self) -> &[u8];
    fn uart(&self) -> &[u8];
    /// The word of the instruction that the last step executed, which started at `pc`.
    fn word(&self, pc: u64, dram_before: &[u8]) -> u32;
    /// Counters for the last line of a program.
    fn totals(&self) -> Vec<(&'static str, u64)>;
}

struct Soc {
    machine: SocMachine,
    word: u32,
}

impl Model for Soc {
    fn load(image: &[u8]) -> Self {
        let mut machine = SocMachine::new();
        let words: Vec<u32> = image.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect();
        machine.load_words(DRAM_BASE, &words);
        Soc { machine, word: 0 }
    }
    fn step(&mut self) -> Option<Stop> {
        for _ in 0..4 {
            self.word = self.machine.step_cycle().ir;
        }
        self.machine.halted().then_some(Stop::Halted)
    }
    fn pc(&self) -> u64 {
        self.machine.pc()
    }
    fn privilege(&self) -> u8 {
        self.machine.priv_mode()
    }
    fn reg(&self, index: usize) -> u64 {
        self.machine.reg(index)
    }
    fn csr(&self, address: u16) -> u64 {
        self.machine.csr(address)
    }
    fn dram(&self) -> &[u8] {
        self.machine.dram()
    }
    fn uart(&self) -> &[u8] {
        self.machine.uart_bytes()
    }
    fn word(&self, _pc: u64, _dram_before: &[u8]) -> u32 {
        self.word
    }
    fn totals(&self) -> Vec<(&'static str, u64)> {
        let m = &self.machine;
        vec![
            ("walks", m.mmu_walks()),
            ("merasure", m.merasure()),
            ("mtoggle", m.mtoggle()),
            ("trapped", m.trapped().into()),
        ]
    }
}

impl Model for Rv64Emulator {
    fn load(image: &[u8]) -> Self {
        let mut machine = Rv64Emulator::with_ram_size(DRAM_SIZE);
        machine.load_ram(DRAM_BASE, image).expect("the image has the size of DRAM");
        machine.mstatus = MSTATUS_RESET;
        machine
    }
    fn step(&mut self) -> Option<Stop> {
        match Rv64Emulator::step(self)? {
            HaltReason::MmodeWfi => Some(Stop::Halted),
            HaltReason::UmodeEcall { .. } => Some(Stop::Trap { cause: 8, tval: 0 }),
            HaltReason::Trap { cause, tval, .. } => Some(Stop::Trap { cause: cause as u64, tval }),
            HaltReason::CycleBudgetExceeded => unreachable!("a single step has no budget"),
        }
    }
    fn pc(&self) -> u64 {
        self.pc
    }
    fn privilege(&self) -> u8 {
        match self.priv_mode {
            PrivMode::User => 0,
            PrivMode::Machine => 3,
        }
    }
    fn reg(&self, index: usize) -> u64 {
        self.regs[index]
    }
    fn csr(&self, address: u16) -> u64 {
        self.read_csr_mmode(address)
    }
    fn dram(&self) -> &[u8] {
        self.ram()
    }
    fn uart(&self) -> &[u8] {
        self.uart_output()
    }
    fn word(&self, pc: u64, dram_before: &[u8]) -> u32 {
        let offset = pc.wrapping_sub(DRAM_BASE) as usize;
        dram_before.get(offset..offset.saturating_add(4)).map_or(0, |b| u32::from_le_bytes(b.try_into().unwrap()))
    }
    fn totals(&self) -> Vec<(&'static str, u64)> {
        Vec::new()
    }
}

struct Program {
    name: String,
    steps: usize,
    image: Vec<u8>,
}

/// What a line of the trace is compared with: the machine before the step.
#[derive(PartialEq)]
struct Before {
    pc: u64,
    privilege: u8,
    regs: [u64; 32],
    csrs: [u64; CSRS.len()],
    dram: Vec<u8>,
    uart: usize,
}

impl Before {
    fn of(m: &impl Model) -> Self {
        Before {
            pc: m.pc(),
            privilege: m.privilege(),
            regs: std::array::from_fn(|i| m.reg(i)),
            csrs: CSRS.map(|(_, address)| m.csr(address)),
            dram: m.dram().to_vec(),
            uart: m.uart().len(),
        }
    }
}

/// The trace of a trap that stops the machine does not show CSRs, so this looks at them here: they hold the trap,
/// and a further step changes nothing.
fn stays_stopped(m: &mut impl Model, pc: u64, cause: u64, tval: u64) -> bool {
    const SHOWN: [u16; 6] = [0x341, 0x342, 0x343, 0x300, 0xB00, 0xB02]; // mepc, mcause, mtval, mstatus, mcycle, minstret
    let (before, all) = (SHOWN.map(|address| m.csr(address)), Before::of(m));
    let stopped = matches!(m.step(), Some(Stop::Trap { .. })) && m.pc() == pc && all == Before::of(m);
    stopped && before[..3] == [pc, cause, tval] && before == SHOWN.map(|address| m.csr(address))
}

fn run<M: Model>(program: &Program, out: &mut String) {
    let mut m = M::load(&program.image);
    let mut a = Before::of(&m);
    let mut result = "limit";
    let _ = writeln!(out, "program {}", program.name);
    for _ in 0..program.steps {
        let stop = m.step();
        let mtvec = m.csr(0x305);
        let trap = match stop {
            Some(Stop::Trap { cause, tval }) => Some((cause, tval)),
            // The step went to the handler, as `tookTrap` in `LockstepTrace.lean` says it.
            _ if m.privilege() == 3 && m.pc() == mtvec & !3 && m.csr(0x341) == a.pc => {
                Some((m.csr(0x342), m.csr(0x343)))
            }
            _ => None,
        };
        let fetch_failed = matches!(trap, Some((0 | 1 | 12, tval)) if tval == a.pc);
        let _ = write!(out, "{:x} ", a.pc);
        let _ = if fetch_failed { write!(out, "-") } else { write!(out, "{:08x}", m.word(a.pc, &a.dram)) };
        let _ = write!(out, " {}", a.privilege);
        if let Some((cause, tval)) = trap {
            let _ = write!(out, " trap={cause}:{tval:x}");
        }
        if let Some(Stop::Trap { cause, tval }) = stop {
            out.push('\n');
            result = if stays_stopped(&mut m, a.pc, cause, tval) { "stop" } else { "not-stopped" };
            break;
        }
        if m.pc() != a.pc.wrapping_add(4) {
            let _ = write!(out, " pc={:x}", m.pc());
        }
        if m.privilege() != a.privilege {
            let _ = write!(out, " priv={}", m.privilege());
        }
        a.pc = m.pc();
        a.privilege = m.privilege();
        for (i, old) in a.regs.iter_mut().enumerate() {
            if m.reg(i) != *old {
                *old = m.reg(i);
                let _ = write!(out, " x{i}={old:x}");
            }
        }
        if m.dram() != a.dram {
            for (i, (old, new)) in a.dram.chunks_exact_mut(8).zip(m.dram().chunks_exact(8)).enumerate() {
                if old != new {
                    old.copy_from_slice(new);
                    let value = u64::from_le_bytes(new.try_into().unwrap());
                    let _ = write!(out, " [{:x}]={value:x}", DRAM_BASE + 8 * i as u64);
                }
            }
        }
        for byte in &m.uart()[a.uart..] {
            let _ = write!(out, " uart={byte:x}");
        }
        a.uart = m.uart().len();
        for ((name, address), old) in CSRS.iter().zip(&mut a.csrs) {
            if m.csr(*address) != *old {
                *old = m.csr(*address);
                let _ = write!(out, " {name}={old:x}");
            }
        }
        out.push('\n');
        if stop.is_some() {
            result = "halt";
            break;
        }
    }
    let _ = write!(out, "end {result}");
    for (name, value) in m.totals() {
        let _ = write!(out, " {name}={value:x}");
    }
    out.push('\n');
}

fn parse(text: &str) -> Result<Vec<Program>, String> {
    let mut programs: Vec<Program> = Vec::new();
    for line in text.lines() {
        let mut fields = line.split_whitespace();
        let bad = || format!("cannot read this line: {line}");
        match fields.next() {
            None => {}
            Some(f) if f.starts_with('#') => {}
            Some("program") => {
                let name = fields.next().ok_or_else(bad)?.to_owned();
                let steps = fields.next().and_then(|n| n.parse().ok()).ok_or_else(bad)?;
                programs.push(Program { name, steps, image: vec![0; DRAM_SIZE] });
            }
            Some(f) => {
                let address = f.strip_prefix('@').and_then(|a| u64::from_str_radix(a, 16).ok()).ok_or_else(bad)?;
                let mut offset = address.checked_sub(DRAM_BASE).ok_or_else(bad)? as usize;
                let image = &mut programs.last_mut().ok_or_else(bad)?.image;
                for word in fields {
                    let word = u32::from_str_radix(word, 16).map_err(|_| bad())?;
                    image.get_mut(offset..offset + 4).ok_or_else(bad)?.copy_from_slice(&word.to_le_bytes());
                    offset += 4;
                }
            }
        }
    }
    Ok(programs)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [model, path] = args.as_slice() else {
        return Err("usage: lockstep-twins soc-wasm|vm-rv64-emu <programs>".into());
    };
    let run = match model.as_str() {
        "soc-wasm" => run::<Soc>,
        "vm-rv64-emu" => run::<Rv64Emulator>,
        _ => return Err(format!("unknown model {model}").into()),
    };
    let mut stdout = std::io::stdout().lock();
    writeln!(stdout, "# lockstep trace 1 {model}")?;
    for program in parse(&std::fs::read_to_string(path)?)? {
        let mut out = String::new();
        run(&program, &mut out);
        stdout.write_all(out.as_bytes())?;
    }
    Ok(())
}
