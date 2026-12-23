# Roadmap

Written after the audit of 2026-12-22. The order is by what each step adds to the claims of this repository. Every step has a check that can fail.

The weakest point today is not a proof but what the proofs are about: a hand-written ISA model that nothing outside this repository has confirmed, and kernel images that contain no compiled Rust. Steps 1 to 4 address that.

## 1. Compare the ISA model with the official one

Every theorem about machine code depends on `isa/`. The three RISC-V models of this repository can be compared with each other, but they share their author.

- **Work:** run single steps of `stepStage3` and of the official Sail simulator on the same states: all supported instructions, traps, PMP ranges, Sv39 walks and page crossings. Test code only; it proves nothing and enters no trusted part.
- **Files:** `isa/DEVIATIONS.md`, the lockstep scripts, a job in `ci-os.yml`.
- **Done when:** each difference is either fixed or listed in `DEVIATIONS.md` with its effect on the theorems, and a deliberately wrong instruction makes the job fail.
- **Cost:** local CPU. The council decision `CNL-20261209-2612` already asks for this.

## 2. Isolation of the two domains on the machine

`two_domain_ipc_isolation` is about an abstract scheduler with two separate memories. No theorem says that Domain A cannot change or read Domain B on the RV64 model under Sv39.

- **Work:** first integrity (no U-mode run of A changes B's pages), then confidentiality. Move the Stage-3 lemmas on low-equivalent states from `silicon/` to `isa/`, and build on `translateStage3_ok_bytewise`.
- **Done when:** both theorems hold for every U-mode program and any number of steps, and a page table that maps one page of B into A refutes the statement.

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

1. **Testbench:** generate the vectors from the Lean definitions and add a clocked test of the wrapper. The present testbench misses 224 of 528 single mutations that change behaviour.
2. **Multiplier:** make `pp_mac61_unit` multi-cycle. It is the reason for the missed clock target.
3. **Keys:** load them through pins, only if a tapeout is planned. They are constants now.
4. **Netlist:** compare the SKY130 netlist with the RTL, not only a generic synthesis.
5. **Layout sweep:** clock, synthesis strategy and density with LibreLane.
6. **A core:** a small RV64I core in the RTL IR, refining `SocCore`. Until then the core exists only as a Lean model. This is the largest step on this page.

## 8. Refine the official model

The strongest long-term result is a proof that `isa/` refines the Lean export of the Sail model. Start with one session that only answers whether that export builds on Lean v4.37.0. If not, it needs its own repository, because this one keeps a single toolchain.

## Not now

- **New superoptimised kernels** until step 1 is green. The enumerator finds them quickly, but each is one more theorem about an unconfirmed model.
- **Machine learning for this repository:** a learned search policy (enumeration already solves the short kernels and also shows that nothing shorter exists), tactic or premise selection (too few proofs to learn from), learned placement (about 1,200 cells, no macros), and a side-channel classifier (it would test no claim made here).
- **x86-64 and AArch64 hypervisor work**, as decided in `CNL-20261220-BC75`.
