# Lockstep test of the machine models

The repository has several hand-written models of the same RISC-V machine. This test runs them on the
same programs and compares every step.

| Name in the traces | Model | Compared with |
|---|---|---|
| `lean-isa` | `PhysProofISA.Stage3Isa.stepStage3` | |
| `lean-soc` | `PhysProofSoC.SocCore.rtlStep`, four clock cycles per step | `lean-isa` |
| `soc-wasm` | `silicon/crates/soc-wasm`, which the public site runs | `lean-soc` |
| `vm-isa-rv64` | `metal/tcb/vm-isa-rv64`, the emulator that the fuzz test of the program gates uses | `lean-isa` |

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
an error that all of them share is not visible here. That needs an outside reference (see below). The
Lean traces come from compiled code, so they also depend on the Lean compiler, which the theorems do not.
The test compares the state after each instruction. It does not compare the signals of single clock cycles
(`RtlSignals` in Lean, `WireSample` in `soc-wasm`).

## Accepted differences

The models differ on purpose in some points. Each such point is a rule in `compare.py` with the number of
its entry in [`isa/DEVIATIONS.md`](../../isa/DEVIATIONS.md). Everything else is a failure. After most accepted differences
the machines are in different states, and the rest of that program is not compared for that pair.

The CI run also fails if a rule was never needed, if an instruction or a trap cause did not occur, or if
too few steps were compared. The limits are at the top of `lockstep.py`.

A new difference is a bug in one of the models or a new entry in `isa/DEVIATIONS.md` with a rule.

## Files

- `generate.py`: the fixed programs and the random ones.
- `rv64.py`: encoder, decoder and disassembler.
- `compare.py`: reading of traces, the rules, the comparison.
- `lockstep.py`: runs the models, minimises failing programs, checks the coverage.
- `faults.py`: the faults for `lockstep.py faults`.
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
- `mstatus` = `a00001800`, which is `MPP` = 3 and 64-bit S-mode and U-mode (DEV-VM-007); all other CSRs 0, no PMP entry in use.

## Format of a trace

An example, shortened:

```text
# lockstep trace 1 lean-isa
program example
80000000 00000f97 3 x31=80000000
80000004 30200073 3 pc=80002000 priv=0 mstatus=a00000000
80002000 0062b423 0 [80003008]=1122334455667788
80002004 0072b023 0 trap=7:80001000 pc=80000500 priv=3 mepc=80002004 mcause=7 mtval=80001000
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
| `uart=<byte>` | A byte that was sent to the UART. |
| `<csr>=<value>` | The new value of a CSR: `mstatus`, `mtvec`, `mepc`, `mcause`, `mtval`, `satp`, `pmpcfg0`, `pmpaddr0` to `pmpaddr7`. A model lists others that it has, but never counters. |

If `mtvec` is 0, a trap stops the machine (DEV-ISA-016). The line then ends after `trap=`, and the last line is
`end stop`. The other reasons are `halt` after `wfi` and `limit` after the largest number of steps. Behind
the reason there can be totals of the form `<name>=<value>`; they are compared if both traces have them.

## Adding an outside reference

The next one is meant to be the simulator that is built from the official Sail model. It is not part of
this repository, and nothing here has been compared with it yet. It needs an adapter with this job:

1. Write the programs with `lockstep.py generate FILE`, or take any file in the format above.
2. For each program, put the words into the memory of the simulator, set the start state above, and run it
   with the RAM and UART addresses above and 8 PMP entries.
3. Turn its log into a trace. The format needs only what a log of register and memory writes contains. The
   adapter keeps the registers, the CSRs and the RAM, and prints what is different after each step. An
   access to an address without a device must raise an access fault.
4. Compare: `lockstep.py replay FILE --reference sail=TRACE`.

The reference is compared with `lean-isa`. Only the rules with the pair `SPEC` in `compare.py` apply to it. They
cover open entries of `isa/DEVIATIONS.md` in which the Lean model does not do what the specification says, and
they are a start: DEV-ISA-003, 004, 016 and 018, the other CSRs of 008 and the other values of 017 have no rule
yet, because there was no trace to test one with. Choices that the specification leaves open, such as misaligned
accesses, have to be configured in the simulator as listed there, or need a rule.
