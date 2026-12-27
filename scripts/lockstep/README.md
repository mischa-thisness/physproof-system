# Lockstep test of the machine models

The repository has several hand-written models of the same RISC-V machine. This test runs them on the
same programs and compares every step.

| Name in the traces | Model | Compared with |
|---|---|---|
| `lean-isa` | `PhysProofISA.Stage3Isa.stepStage3` | |
| `lean-soc` | `PhysProofSoC.SocCore.rtlStep`, four clock cycles per step | `lean-isa` |
| `soc-wasm` | `silicon/crates/soc-wasm`, which the public site runs | `lean-soc` |
| `vm-rv64-emu` | `metal/synth/vm-rv64-emu`, the emulator that the fuzz test of the program gates uses | `lean-isa` |
| `sail` | the simulator of the official Sail model, only if it is given ([below](#comparing-with-the-official-sail-model)) | `lean-isa`, `lean-soc` |

```text
python3 scripts/check.py lockstep                                   # what CI runs
python3 scripts/lockstep/lockstep.py run --seed 7 --programs 50000  # a longer run
python3 scripts/lockstep/lockstep.py faults                         # does the CI run notice known faults?
```

The random programs depend only on the seed, so a failure can be repeated. For a failure the test
prints the first step that differs and a smaller program that differs in the same items, and writes that
program to `build/check/lockstep/`. `lockstep.py replay FILE` runs it again.

A pass says that the models agree on these programs, except for the accepted differences. It proves
nothing about other programs, and it does not say that the models follow the RISC-V specification:
an error that all of them share is visible only in the comparison with the Sail model (see below). The
Lean traces come from compiled code, so they also depend on the Lean compiler, which the theorems do not.
The test compares the state after each instruction. It does not compare the signals of single clock cycles
(`RtlSignals` in Lean, `WireSample` in `soc-wasm`).

## Accepted differences

The models differ on purpose in some points. Each such point is a rule in `compare.py` with the number of
its entry in [`isa/DEVIATIONS.md`](../../isa/DEVIATIONS.md). Everything else is a failure. After most accepted differences
the machines are in different states, and the rest of that program is not compared for that pair.

Before any rule is asked, the step of each side has to be one that its instruction can make, and a trap has to save and
set what the specification says. A rule then checks that both sides do what the entry says. For loads, stores, fetches and
CSRs it uses a second description of PMP, Sv39, MPRV, the UARTs, the counters and the legal CSR values in `compare.py`, also
for the simulator of the Sail model. So the values on both sides are checked, with three exceptions, which are about something
that only one side of the pair has:

- the results of the instructions that the emulator does not have, for example `div` (DEV-VM-001);
- the results of `pp.mac61`, `pp.zeroize`, the MAC unit and the CSRs `0xBC0` and `0xBC1` of the SoC core (DEV-ISA-009, DEV-ISA-022);
- what an instruction does that only one side has fetched, because the other side translates the address of the instruction in
  another way or not at all (DEV-ISA-019, DEV-VM-003). The word that each side has fetched is checked, and for a trap also what
  it saves and sets.

A pair in which both sides have the instruction, the device or the translation compares the results.

The CI run also fails if a rule was never needed, if an instruction or a trap cause did not occur, or if
too few steps were compared. The limits are at the top of `lockstep.py`.

A new difference is a bug in one of the models or a new entry in `isa/DEVIATIONS.md` with a rule.

## Files

- `generate.py`: the fixed programs and the random ones.
- `rv64.py`: encoder, decoder and disassembler.
- `compare.py`: reading of traces, the rules, the comparison.
- `sail.py`: runs the simulator of the Sail model and converts its log.
- `irq_sail.py`: the comparison of the ISA model with interrupts and the simulator ([below](#interrupts-irq_sailpy)).
- `lockstep.py`: runs the models, minimises failing programs, checks the coverage.
- `faults.py`: the faults for `lockstep.py faults`. In some of them the changed `soc-wasm` takes the place of a Lean
  model, to show that the test finds an error that `SocCore` and `soc-wasm` have in common, or one of `Stage3Isa`.
  For each fault the test prints the first instruction that shows it, so that one can see whether it was found for the right reason.
- `silicon/PhysProofSoC/LockstepTrace.lean` and `twins/`: the programs that print the traces.

`scripts/test_lockstep.py` tests the Python part without Lean and Cargo.

## Format of the programs

Plain text. All numbers are hexadecimal, except the step count. Lines that start with `#` are comments.

```text
program pmp-locks 400
@80000000 00000f97 500f8e93 305e9073
@80000500 34102e73
```

`program <name> <steps>` starts a program and gives the largest number of steps. `@<address> <word>...`
puts 32-bit words at an address and behind it. The rest of memory is 0.

Every program starts in this state:

- 64 KiB of RAM at `80000000`, and a UART whose transmit register is at `10000000`;
- `pc` = `80000000`, M-mode, all registers 0;
- `mstatus` = `a00001800`, which is `MPP` = 3 and 64-bit S-mode and U-mode (DEV-VM-007); no PMP entry in use;
- the first instruction reads 1 from `mcycle` and from `minstret`; `misa` is constant, and all other CSRs are 0.

## Format of a trace

An example, shortened:

```text
# lockstep trace 1 lean-isa
program example
80000000 00000f97 3 x31=80000000
80000004 30200073 3 pc=80002000 priv=0 mstatus=a00000080
80002000 0062b423 0 [80003008]=1122334455667788
80002004 0072b023 0 trap=7:80001000 pc=80000500 priv=3 mstatus=a00000000 mepc=80002004 mcause=7 mtval=80001000
80000500 10500073 3
end halt
```

The first line names the version of the format and the model. A program is a line `program <name>`, one line
for each step, and a line `end <reason>`. A step is an instruction that retires or a trap. Its fields are
separated by one space:

1. The address of the instruction, without leading zeros.
2. The instruction word with 8 digits, or `-` if the fetch itself failed.
3. The privilege mode in which the instruction ran: 0, 1 or 3.
4. What the step changed, in any order. A value that stays the same is left out, also if it was written.

| Field | Meaning |
|---|---|
| `trap=<cause>:<tval>` | The step was a trap. The cause is a decimal number. |
| `pc=<address>` | The next address, if it is not the address of this instruction plus 4. |
| `priv=<mode>` | The new privilege mode. |
| `x<n>=<value>` | The new value of an integer register. |
| `[<address>]=<value>` | The new contents of an aligned doubleword of RAM. A store that crosses a boundary gives two. |
| `uart=<byte>` | A byte that was sent to the UART. An instruction sends at most one, and further ones in a line are compared as well. |
| `uart+<offset>=<byte>` | A byte that was stored elsewhere in the page of the UART. Only the simulator of the Sail model has memory there (DEV-SAIL-001). |
| `<csr>=<value>` | The new value of a CSR (see below). |

A trace lists the CSRs `mstatus`, `mtvec`, `mscratch`, `mepc`, `mcause`, `mtval`, `menvcfg`, `pmpcfg0`, `pmpaddr0` to `pmpaddr7`,
`stvec`, `sscratch`, `sepc`, `scause`, `stval`, `senvcfg` and `satp`. It does not list the counters, `misa` and the CSRs that are
constant 0, such as `mie` and `mip`. An error in one of these shows when a program reads it.

The last line gives the reason for the end: `halt` after `wfi`, or `limit` after the largest number of steps. A trap with `mtvec` = 0
goes to address 0 and is a step like any other. Only the emulator stops there (DEV-VM-009). Its line then ends after `trap=`,
and the last line is `end stop`, or `end not-stopped` if `mepc`, `mcause` or `mtval` does not hold the trap or if one more step changes
something. Behind the reason there can be totals of the form `<name>=<value>`; they are compared if both traces have them.

## Comparing with the official Sail model

The simulator that is built from the [official Sail model](https://github.com/riscv/sail-riscv) can be a fifth machine. It is not part of
this repository. The job `compare-with-sail` in `.github/workflows/ci-silicon.yml` downloads it, checks its SHA-256, and runs the first two
commands below without network access. To do the same on your computer:

1. Download `sail-riscv-Linux-x86_64.tar.gz` of release 0.17.1 (3.2 MB) and compare its SHA-256 with
   `840cc6e51834ad9ef2906bb96f948aee6d5e18ddbe6d40fc30310c58b9d8893d`.
2. Unpack it and run one of these commands with the path of its `bin/sail_riscv_sim`:

```text
python3 scripts/lockstep/lockstep.py run --sail PATH     # the programs of the CI run
python3 scripts/lockstep/lockstep.py roms --sail PATH    # the images of os/build/ up to their last instruction
python3 scripts/lockstep/lockstep.py replay FILE --sail PATH
```

With `sail_riscv_sim` on `PATH`, `python3 scripts/check.py lockstep-sail` does both.

`sail.py` configures the simulator as the machine of `Stage3Isa`, puts a program into an ELF file, and turns the log into a trace.
Where the specification leaves a choice, it takes the one of the models: no interrupts, so that `mie` and `mip` are 0; `medeleg`, `mideleg`,
`mcounteren`, `scounteren`, `mcountinhibit` and the event counters constant 0; one cycle for each step; 8 PMP entries; `mtval` = 0 after
`ebreak`. It gives a reason for each value. A few instructions outside the RAM of the program set the start state, also of the
counters. A line of the log that it does not know is an error.
`lean-isa` and `lean-soc` are both compared with it, under the rules with the pairs `SPECS` in `compare.py`. These say where the Lean models
and the simulator make different choices. The results of `pp.mac61`, `pp.zeroize` and the devices of the core are not checked here. Only the comparison
with `soc-wasm` does that. [`isa/DEVIATIONS.md`](../../isa/DEVIATIONS.md#comparison-with-the-official-sail-model)
lists what the comparison has shown.

## Interrupts: `irq_sail.py`

`lean-isa` and `lean-soc` have no interrupts. `PhysProofISA.Stage3Irq.stepIrq` puts them around `stepStage3`, and `irq_sail.py` compares it, step by
step, with the same simulator. It is a separate program, and neither the CI run nor `check.py` starts it:

```text
(cd silicon && lake build lockstep_trace)
python3 scripts/lockstep/irq_sail.py --sail PATH --seed 1 --programs 1000
```

The programs take all six interrupts from M-, S- and U-mode, with direct and vectored `mtvec`, one at a time and together, wait with `wfi`,
and write `mie`, `mip`, `mideleg`, `sie` and `sip`. The simulator has a CLINT and an interrupt generator, which the programs use to
drive the lines. `stepIrq` has the lines as an input, so it gets their values from the log of the simulator, and its program has a `nop` in the place of
each store to a device. The start of the file says what is compared and how the simulator is configured. The run
fails if one of the events in `REQUIRED` did not occur.

For this, `lockstep_trace lean-irq-sail` reads one more line in a program, `lines <digits>`: for each step one digit with the values of the
lines, software = 1, timer = 2, external = 4. A step is an instruction, a trap, an interrupt, a step of waiting or the end of `wfi`. The trace has no
instruction words. It has `irq=<code>` if an interrupt is taken, `halted=1` if the machine waits after the step, `mie`, and the
three bits of `mip` that software writes.

## Adding another reference

Any other simulator needs only a trace in the format above. `lockstep.py generate FILE` writes the programs, and
`lockstep.py replay FILE --reference NAME=TRACE` compares a trace of them with `lean-isa`. The simulator needs the RAM and UART addresses and the start state
above and 8 PMP entries, and an access to an address without a device has to raise an access fault. The rules describe the
choices of the Sail model, for example that it splits an access that crosses a page. `sail.py` is an example.
