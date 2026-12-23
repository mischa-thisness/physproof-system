# Roadmap

Written after the audit of 2026-12-22. The order is by what each step adds to the claims of this repository. Every step has a check that can fail.

The weakest point is not a proof but what the proofs are about: a hand-written ISA model, and kernel images that contain no compiled Rust. Steps 1 to 4 address that.

## 1. Close the differences to the official ISA model

Every theorem about machine code depends on `isa/`. `scripts/lockstep/lockstep.py run --sail PATH` compares `stepStage3` and `SocCore` with the simulator of the official Sail model, as the council decision `CNL-20261209-2612` asked. Every difference it finds is listed in [`isa/DEVIATIONS.md`](../isa/DEVIATIONS.md).

- **Done so far:** jumps to addresses that are not a multiple of 4 (005b), CSRs that do not exist (part of 008), reserved bits of page-table entries and of `pmpcfg` (002 to 004), reserved `fence` words (006), illegal values in CSRs (017), and the interrupt bits and `MPRV` in traps and returns (026 and part of 007).
- **Next:** two open entries are left that U-mode code can cause: the nine instructions of the M extension that `Stage3Isa` refuses (013), and `mtval` for a misaligned access whose second part faults (024). After that the entries that only a kernel can reach: `mscratch`, `mie`, `mip` and `FIOM` (008), `MPRV`, `MXR`, `TVM`, `TW` and `TSR` (007), S-mode traps (014), a trap with `mtvec = 0` (016), the counters (018) and `A` and `D` in the older walker (023). Then add interrupts, delegated traps and the `mhpm` registers to the comparison.
- **CI:** the comparison runs only where the simulator is installed. A CI job would download a pinned binary of 3.2 MB from the releases of `riscv/sail-riscv`. That is the owner's decision.
- **Done when:** no open entry is left that U-mode code can reach, the rule of each fixed entry is deleted from `compare.py`, and the comparison still passes.
- **Cost:** local CPU, about a minute per run. Each fix changes `stepStage3`, so the kernel proofs have to be rebuilt. For 013 the constant-time checker also has to decide which of the new instructions take the same time for all operands.

## 2. Isolation of the two domains on the machine

`two_domain_ipc_isolation` is about an abstract scheduler with two separate memories. No theorem says that Domain A cannot change or read Domain B on the RV64 model under Sv39.

- **Work:** first let the boot code write every entry of both page tables. It clears one unused entry of Domain B now, so after a reset that keeps the RAM an old entry can still map a page of Domain A. Then prove which tag `SYS_IPC_SEND_MAC` writes and which verdict `SYS_IPC_VERIFY_MAC` returns; the present theorems only say that there is one. Then prove integrity (no U-mode run of A changes B's pages), then confidentiality. Move the Stage-3 lemmas on low-equivalent states from `silicon/` to `isa/`, and build on `translateStage3_ok_bytewise`.
- **Done when:** these theorems hold for every U-mode program and any number of steps, and a page table that maps one page of B into A refutes the statement.

## 3. One kernel image with compiled Rust

The proofs of the Rust helpers and the proofs of the kernel images do not meet: the kernel images are hand-assembled and contain none of the compiler's output.

- **Work:** write one trap handler in Rust, starting with Stage 1, compile it with the pinned `rustc`, and use those words in the image.
- **Done when:** the image boots in QEMU, its words are the compiler's output byte for byte, and the existing Stage-1 contract is proved for it.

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
6. **A core:** a small RV64I core in the RTL IR, refining `SocCore`. Until then the core exists only as a Lean model. This is the largest step on this page.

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
