# Roadmap

Written after the audit of 2026-12-22. The order is by what each step adds to the claims of this repository. Every step has a check that can fail.

The weakest point is not a proof but what the proofs are about: a hand-written ISA model, and kernel images that contain no compiled Rust. Steps 1 to 4 address that.

## 1. Close the differences to the official ISA model

Every theorem about machine code depends on `isa/`. `scripts/lockstep/lockstep.py run --sail PATH` compares `stepStage3` and `SocCore` with the simulator of the official Sail model, as the council decision `CNL-20261209-2612` asked. Every difference it finds is listed in [`isa/DEVIATIONS.md`](../isa/DEVIATIONS.md).

- **Done so far:** jumps to addresses that are not a multiple of 4 (005b), CSRs that do not exist (part of 008), reserved bits of page-table entries and of `pmpcfg` (002 to 004), reserved `fence` words (006), illegal values in CSRs (017), the interrupt bits and `MPRV` in traps and returns (026), the memory and trap bits of `mstatus` (007), `mscratch` and `FIOM` (008), the whole M extension (013), the S-mode CSRs and `sret` (014), a trap with `mtvec = 0` (016), the counters (018), and `mtval` of misaligned accesses (024). The older walker keeps its difference on purpose; the vault theorem now also holds for a strict translation with `A`, `D` and `MXR` (023).
- **Next:** no entry has the status `open` any more. What is left are things the model leaves out on purpose: interrupts in `stepStage3` (015; `stepIrq` has them, with the limits in 028 to 031), delegated traps, a TLB (step 4), and the smaller machine `stepSecure`, which is not compared with the simulator itself (020). Interrupts and delegation are worth adding when a kernel image uses them.
- **CI (done on 2026-12-24):** the job `compare-with-sail` in `ci-silicon.yml` downloads a pinned release of the simulator (3.2 MB) and runs the comparison, so a new difference fails a pull request.
- **Cost:** local CPU, about a minute per run. A change of `stepStage3` means that the kernel proofs have to be rebuilt.

## 2. Isolation of the two domains on the machine

**Done for both the shortened Stage-3 image and a reset-clean, strict-MAC, single-switch CLINT image:**
- `bootStage3SuperoptRom` (`os/PhysProofOS/Isolation*.lean`, `integration/PhysProofSystem/CoreIsolation.lean`): for any two programs and any number of instructions, neither changes the memory of the other or of the kernel except the mailbox, and Domain B learns only one 64-bit message about Domain A (`IsolationLimits.lean` shows the four remaining attacks on that image).
- `bootStage3PreemptStrictRom` (`os/PhysProofOS/{PreemptStrictRom,PreemptStrictIsolation}.lean`, `integration/PhysProofSystem/CorePreemptIsolation.lean`): the boot ROM zeroes every entry of all 6 Sv39 page-table pages, checks `< 2^61 - 1` on both send and verify, and arms the CLINT timer (`PREEMPT_QUANTUM = 4096`) before entering Domain A. On timer expiry or fault, it switches **at most once** to Domain B (`mie = 0`, so nothing interrupts B and A never resumes). Integrity, confidentiality (`preempt_A_learns_nothing` assuming `hTicks` that the timer expires at the same instruction in both runs; `preempt_B_learns_only_the_message`), strict message confirmation (the kernel confirms iff A sent a valid message and B passes mask `0`; the two MAC keys are fixed constants in the public image, so this says nothing against a forger who knows them), single-switch bounded entry into B (`j ≤ 13,520`), and all five concrete closures (eliminating `a_loops`, `a_stops_b`, `forged_text`, and `tampered_message_accepted`) are proved on `stepClint` and lifted to the Lean circuit model `Core64Clint.coreClint` with **no zero-RAM and no zero-GPR assumption after reset** (`ResetCleanCore`). Confidentiality compares instruction boundaries `t k`, not wall-clock cycles, and `bootStage3PreemptStrictRom` has not been run on the printed Verilog.
- **Still open:** switching back and forth between the programs (a multi-switch scheduler).

## 3. One kernel image with compiled Rust

**Done for the Stage-1 trap handler (`os/PhysProofOS/Stage1RustcRom.lean`, `os/build/boot_isolation_rustc.bin`):** `rv64_stage1_trap_handler` (`os/firmware/rv64-bin/src/lib.rs`) is compiled by pinned `rustc 1.100.0` to 19 uncompressed RV64I+Zicsr words (76 B, 0 relocations), spliced at `0x8000_0064` into `bootIsolationRustcRom`, checked byte-for-byte against live `rustc` by `extract_rustc_rv64.py` (`rustc-parity`), proved against `BootProof.passesIsolationContract` and universally in `stepSecure`, and booted in QEMU `virt` (`PMP_OK`).

- **Still open:** the 25-instruction Stage-1 reset/PMP boot prologue and the Stage-2/Stage-3 boot images remain hand-assembled.

## 4. One page-table walker

`isa/` has two Sv39 walkers with different leaf checks. The TLB theorems belong to neither machine that boots the images: that machine has no TLB, so an image without `sfence.vma` still passes.

- **Work:** one shared walk with the access check as a parameter; then a TLB in the executing model.
- **Done when:** the second walker is deleted, and an image without its `sfence.vma` fails its contract.

## 5. Prove the Stage-0 program gate

The gates in `metal/tcb` are now fuzzed against the emulator, but the guarantee still rests on unverified Rust. The LRAT step checks the same constant for every program. `CNL-20261220-BC75` ratified a Lean-verified gate for the first quarter of 2027, and step 6 as well; its revisit date is 2027-01-06.

- **Work:** define the gate in Lean, prove that an accepted program stays in its windows and ends within its bound, and compare the Rust gate with it on the fuzz corpus.
- **Done when:** the theorem has no assumption about the analyser, and all cases in `gate_regressions.rs` agree.

## 6. Machine code of one neural controller

Trained controllers already ship as RV64 payloads, with closed-loop theorems about the network but none about the machine code. The training is done; what is missing is a proof.

- **Work:** extend the memory map of the model to the payload and its arena, then prove that the 242-instruction CartPole payload computes the integer network without overflow in its input box.
- **Done when:** the theorem is about the committed bytes, and changing one weight breaks it.

## 7. Hardware, in this order

1. **Testbench:** generate the vectors from the Lean definitions and add a clocked test of the wrapper. The present testbench misses 224 of 528 single mutations that change behaviour (measured in the audit of 2026-12-22).
2. **Multiplier:** make `pp_mac61_unit` multi-cycle. It is the reason for the missed clock target.
3. **Keys:** load them through pins, only if a tapeout is planned. They are constants now.
4. **Netlist:** compare the SKY130 netlist with the RTL, not only a generic synthesis.
5. **Layout sweep:** clock, synthesis strategy and density with LibreLane.
6. **Extend the RV64IM core.** `Core64.lean` is a processor with printed Verilog and a proof that it follows `stepStage3`, with CSRs, exceptions, three modes, PMP and Sv39. The Stage-3 kernel boots on it (`CoreBoot.lean`). `Core64Irq.lean` puts timer, software and external interrupts around it, with a proof against `stepIrq`, and `Core64Clint.lean` adds a programmable CLINT timer with printed Verilog (`silicon/rtl/pp_rv64im_clint_core.v`, `EmitCore64Clint.lean`, tested by `core_clint_lockstep.py` on 500 random + 34 fixed test programs and 34/34 planted faults). In Lean, `CorePreemptIsolation.lean` proves reset-clean, single-switch timer-preempted isolation for `bootStage3PreemptStrictRom` on `Core64Clint.coreClint` (the kernel image has not been run on the printed Verilog). Next steps: a multi-switch scheduler; running the kernel on the printed Verilog; a run on an FPGA; a printer with a proof. The core with the vault and `custom-0` (`SocCore`) still exists only as a Lean model.
7. **A verified printer:** give the printed subset of Verilog a meaning in Lean and prove that `Module.verilog` keeps it. Now only `core_lockstep.py` tests the printer.

## 8. Refine the official model

The strongest long-term result is a proof that `isa/` refines the Lean export of the Sail model. Start with one session that only answers whether that export builds on Lean v4.37.0. If not, it needs its own repository, because this one keeps a single toolchain.

## Compute

No step above waits for compute. Steps 1 to 6 are proof and engineering work that runs on one workstation. The searches behind the shorter kernels took minutes on one GPU.

- **Worth a cloud run later:** the layout sweep in step 7, on CPU machines, after the multiplier is multi-cycle. Before that it would only measure the known problem.
- **No training run:** the controllers of step 6 are already trained, and the missing part is a proof. "Not now" gives the reasons for the other candidates.

## Not now

- **More superoptimised kernels.** The enumerator finds them quickly, but no kernel image needs them, and fewer instructions are not measured to be faster.
- **Machine learning for this repository:** a learned search policy (enumeration already solves the short kernels and also shows that nothing shorter exists), tactic or premise selection (too few proofs to learn from), learned placement (about 1,200 cells, no macros), and a side-channel classifier (it would test no claim made here).
- **x86-64 and AArch64 hypervisor work**, as decided in `CNL-20261220-BC75`.
