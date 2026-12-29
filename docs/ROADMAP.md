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

**Done (`isa/PhysProofISA/{Sv39Mmu,Sv39Hw,Stage3Isa,Stage3Tlb}.lean`, `os/PhysProofOS/Stage3TlbProof.lean`):**

- **Single parameterized Sv39 walker:** `Sv39Mmu.sv39WalkCore` is now the single 3-level Sv39 page-table walker in `isa/`, parameterized by the PTE-read gate and leaf permission policy (`pteAllowsAccess` for relaxed `translateSv39`, `pteAllowsHw` for strict `translateSv39Hw` and `translateStage3`). The duplicated walker `Stage3Isa.sv39RawWalk3` has been deleted, with `translateStage3_ok_iff_translateSv39Hw`, `Core64Walk`, `IsolationMmu`, `PreemptStrictIsolation`, and `RefinementProof` all proved on the unified walker.
- **Executing TLB & missing-`sfence.vma` negative controls:** `Stage3Tlb.stepStage3Tlb` layers an explicit Sv39 TLB with RISC-V Priv Spec §4.2.1 `sfence.vma` invalidation over `stepStage3` (proving single-step coherent refinement `stepStage3Tlb_refines_stepStage3_of_coherent`, universal PMP vault protection under arbitrary poisoned TLBs `translateStage3Tlb_denies_rom_and_vault`, and an `ASIDLEN = 16` empty-TLB same-ASID unmap witness `same_asid_unmap_tlb_witness`). `Stage3TlbProof.lean` proves that both `bootStage3SuperoptRom` (`330` cycles) and `bootStage3BaselineRom` (`353` cycles) pass `passesStage3TlbContract` with real TLB hits (`tlbHits = 17`, `mmuWalks = 6` vs `23` without TLB), AND proves that replacing any `sfence.vma` (`0x130`/`0x1CC` superopt, `0x194`/`0x280` baseline) with `nop` (`0x00000013`) **fails `passesStage3TlbContract` for all cycle counts**: without `#2` alone (shown for a TLB without ASIDs that starts empty), Domain B reads the value in Domain A's private page (`0x5EED_CAFE`) into `a1` and omits `"MMU_"`; without `#1` alone (shown for a TLB with ASIDs and stale entries from before a warm reset), Domain A's store is redirected onto Domain B's page so Domain A's own page (`DOMA_DATA_BASE`) stays empty (`0`, failing the contract without a shown read into Domain B's `a1`); without both `#1` and `#2`, the read of `0x5EED_CAFE` into `a1` (and missing `"MMU_"`) is shown for a TLB with ASIDs and one stale entry, whereas the TLB without ASIDs starting empty is shown to give wrong output (missing `"MMU_"`). `os/scripts/stage3_nop_sweep.lean` removes all four `noTlb` survivors.
- **Honest limits:** Under `ASIDLEN = 16` (`asidTagged = true`) starting from an empty TLB, non-global (`G = 0`) entries tagged `ASID = 1` do not match `ASID = 2` (Priv Spec §4.1.11); thus removing `sfence.vma` #2 alone from an empty TLB is caught by `asidTagged = false`, removing `sfence.vma` #1 or both is caught under `asidTagged = true` on warm-reset stale TLB entries, and same-ASID empty-TLB unmap failure under `asidTagged = true` is proved in `same_asid_unmap_tlb_witness`. `Stage3Tlb` caches leaf PTEs in an unbounded list while checking PMP live on every hit (it does not cache PMP decisions or model replacement policies), and `stepStage3`, `stepIrq`, `stepClint`, `SocCore`, and `Core64*` RTL remain TLB-free.

## 5. Prove the Stage-0 program gate

The gates in `metal/tcb` are now fuzzed against the emulator, but the guarantee still rests on unverified Rust. The LRAT step checks the same constant for every program. `CNL-20261220-BC75` ratified a Lean-verified gate for the first quarter of 2027, and step 6 as well; its revisit date is 2027-01-06.

- **Work:** define the gate in Lean, prove that an accepted program stays in its windows and ends within its bound, and compare the Rust gate with it on the fuzz corpus.
- **Done when:** the theorem has no assumption about the analyser, and all cases in `gate_regressions.rs` agree.

## 6. Machine code of one neural controller

Trained controllers already ship as RV64 payloads, with closed-loop theorems about the network but none about the machine code. The training is done; what is missing is a proof.

- **Work:** extend the memory map of the model to the payload and its arena, then prove that the 242-instruction CartPole payload computes the integer network without overflow in its input box.
- **Done when:** the theorem is about the committed bytes, and changing one weight breaks it.

## 7. Hardware, in this order

1. **Testbench (done on 2026-12-28):** `silicon/PhysProofSoC/TbVectors.lean` (`lake exe emit_tb_vectors`) generates `1,601` deterministic vectors (`silicon/rtl/tb_vectors.vh`, parity-checked by `soc_loop.py`) directly from the Lean definitions across all `15` modules in `silicon/rtl/physproof_soc.v`, including exhaustive sweeps (`pp_popcount8` all 256 inputs, `pp_ct_mul_ctrl` all 64 control tuples, `pp_q411_mac_ctrl` all 16 control tuples), `OFF`/`TOR`/`NA4`/`NAPOT`/`napot_all` + per-entry priority tests for `pp_pmp_entry`/`pp_pmp_firewall`/`pp_pmp_firewall8`, and a clocked cycle-by-cycle trace of `tt_um_physproof_guard` (with `pp_mac61_seq`). Measured by our independent stdlib single-mutation sweeper (`silicon/scripts/rtl_mutants.py`, syntactic single-site mutations without equivalence filtering — distinct from the 2026-12-22 audit's 224/528 behavioral-change tool), kill rate rose from `207/363` (`57.02%`, `156` survived) to `442/448` (`98.66%`, `6` survived — all `6` semantically equivalent: `4` one-hot `|`→`^` in `pp_mac61_seq`, `1` shifted-zero `|`→`^` in `pp_pmp_entry`, and `1` unobserved bit-0 reset in `tt_um_physproof_guard`; `369/371` = `99.46%` on the 13 original modules).
2. **Multiplier (done on 2026-12-28; final `-1.38 ns` timing closure stays in step 5):** `silicon/PhysProofSoC/Mac61Seq.lean` defines `mac61SeqModule` (`pp_mac61_seq`, a 4-limb 16-bit Horner shift-add + Mersenne `2^61 - 1` fold with `start`/`busy`/`done`/`tag_out`/`verify_ok`) and proves IR refinement (`ir_mac61_seq_step`, `ir_mac61_seq_outputs`), exactness from any state after `start` + 5 clocks with inputs held stable (`mac61_seq_correct`, `mac61_seq_eq_wcMac61`, `ir_mac61_seq_correct`), data-independent latency (`mac61_seq_latency_data_independent`, `mac61_seq_trace_data_independent`, `ir_mac61_seq_control_data_independent`), a positive witness, and a single-bit negative control (`mac61_seq_mutant_wrong`). `tt_um_physproof_guard` now instantiates `pp_mac61_seq` (leaving combinational `pp_mac61_unit` and all `15/15` RTL + `6/6` CMOS mutants intact). On GitHub CI Yosys `0.52` Lattice ECP5 synthesis (`soc.json`), standalone `pp_mac61_seq` drops from `16` to `4` `MULT18X18D` DSPs (`892 → 253` LUT4, `370 → 196` CCU2C, `0 → 67` FF, `1,850 → 595` total cells), and `tt_um_physproof_guard` drops from `4` to `1` DSP while growing in LUT4/FF/cells (`33 → 214` LUT4, `131 → 159` CCU2C, `62 → 130` FF, `236 → 526` total cells vs `db6d34d0` `soc.json`). On LibreLane `3.0.17` SKY130A (`sky130_fd_sc_hd`, `20.0 ns` / 50 MHz target), `tt_um_physproof_guard` improved from `28.94 MHz` (setup WNS `-14.55 ns`) to **`46.77 MHz`** (setup WNS **`-1.3792 ns`**, hold WNS `+0.1178 ns`, `6,329` placed cells, `42,331.08 µm²` die, `7.15 mW`, `0` Magic DRC / `0` Netgen LVS / `0` Antenna) — cutting the setup miss by 90.5%, with status still `timing_missed` by `1.38 ns` (left for the LibreLane layout/synthesis sweep in step 5). Not covered: `RtlIr.emitVerilogModule` is unverified; inputs `k1, k2, msg` must stay stable during steps 1..5; and `pp_mac61_seq` and `tt_um_physproof_guard` are not checked by `yosys equiv`.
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
