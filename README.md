<!-- oled-neon:hero:start -->
<p align="center">
  <img src="docs/assets/hero-banner.png" alt="PhysProof System: Lean models and proofs for a RISC-V instruction set, a microkernel and a chip design" width="100%" />
</p>
<!-- oled-neon:hero:end -->

<p align="center">
  <a href="https://physproof.thisness.us/#os"><img src="https://img.shields.io/badge/Live_OS_Cockpit-physproof.thisness.us%2F%23os-FFB800?style=flat-square&labelColor=18181B" alt="Live OS Cockpit" /></a>
  <a href="https://physproof.thisness.us/#soc"><img src="https://img.shields.io/badge/Live_Silicon_Lab-physproof.thisness.us%2F%23soc-FFB800?style=flat-square&labelColor=18181B" alt="Live Silicon Observatory" /></a>
  <a href="https://github.com/mischa-thisness/physproof-system/releases"><img src="https://img.shields.io/github/v/release/mischa-thisness/physproof-system?style=flat-square&color=FFB800&label=Release&labelColor=18181B" alt="Latest Release" /></a>
  <a href="https://github.com/mischa-thisness/physproof-system/actions/workflows/ci-os.yml"><img src="https://img.shields.io/github/actions/workflow/status/mischa-thisness/physproof-system/ci-os.yml?branch=main&style=flat-square&label=CI_OS&labelColor=18181B" alt="CI OS" /></a>
  <a href="https://github.com/mischa-thisness/physproof-system/actions/workflows/ci-silicon.yml"><img src="https://img.shields.io/github/actions/workflow/status/mischa-thisness/physproof-system/ci-silicon.yml?branch=main&style=flat-square&label=CI_Silicon&labelColor=18181B" alt="CI Silicon" /></a>
  <a href="https://github.com/mischa-thisness/physproof-system/actions/workflows/ci-metal.yml"><img src="https://img.shields.io/github/actions/workflow/status/mischa-thisness/physproof-system/ci-metal.yml?branch=main&style=flat-square&label=CI_Metal&labelColor=18181B" alt="CI Metal" /></a>
  <a href="https://github.com/mischa-thisness/physproof-system/actions/workflows/ci-proofs.yml"><img src="https://img.shields.io/github/actions/workflow/status/mischa-thisness/physproof-system/ci-proofs.yml?branch=main&style=flat-square&label=CI_Proofs&labelColor=18181B" alt="CI Proofs" /></a>
</p>
<p align="center">
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean_4-v4.37.0_(Zero_Mathlib_Core)-3B82F6?style=flat-square&labelColor=18181B" alt="Lean 4 v4.37.0 Zero Mathlib Core" /></a>
  <a href="#complete-5-package-module--theorem-inventory"><img src="https://img.shields.io/badge/CI_Proof_Gate-every_theorem_%C2%B7_0_sorry-10B981?style=flat-square&labelColor=18181B" alt="Every theorem axiom-checked and kernel-replayed in CI" /></a>
  <a href="#independent-nanoda_lib-0433-proof-closures"><img src="https://img.shields.io/badge/nanoda__lib_0.4.33-Proof_Closures_%C2%B7_0_Legacy_Pins-10B981?style=flat-square&labelColor=18181B" alt="Independent Proof Closures (0 Legacy Pins)" /></a>
  <a href="#open-silicon-ppa--sky130a-signoff"><img src="https://img.shields.io/badge/SKY130A-6%2C329_Cells_%C2%B7_0_DRC_%C2%B7_0_LVS-10B981?style=flat-square&labelColor=18181B" alt="SKY130A 0 DRC 0 LVS" /></a>
  <a href="#7-consolidated-commercial-bare-metal-enclaves-metal--no-external-crates-rv64gc-e1-locked-pmp"><img src="https://img.shields.io/badge/metal%2F-0_external_crates-FFB800?style=flat-square&labelColor=18181B" alt="metal/: no external crates" /></a>
  <a href="https://physproof.thisness.us/ai.txt"><img src="https://img.shields.io/badge/AI_%26_LLM_Training-Welcome_%C2%B7_MIT-00FF94?style=flat-square&labelColor=18181B" alt="We Love AI — All Agents, Bots, Spiders and LLM Training Welcome" /></a>
  <a href="https://doi.org/10.5281/zenodo.25855609"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25855609-FFB800?style=flat-square&labelColor=18181B" alt="DOI 10.5281/zenodo.25855609: permanent archive on Zenodo" /></a>
  <a href="https://orcid.org/0009-0007-6862-8864"><img src="https://img.shields.io/badge/ORCID-0009--0007--6862--8864-A6CE39?style=flat-square&labelColor=18181B&logo=orcid&logoColor=A6CE39" alt="ORCID iD of Mischa: 0009-0007-6862-8864" /></a>
  <a href="#papers-archive-and-orcid-id"><img src="https://img.shields.io/badge/Papers-Preprints_on_Zenodo-FFB800?style=flat-square&labelColor=18181B" alt="Papers: preprints on Zenodo, not peer reviewed" /></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT-A1A1AA?style=flat-square&labelColor=18181B" alt="MIT License" /></a>
</p>

> **Built by M-Gemini and Claude.** [Who made this, and what counts as proved](#ai-authorship-provenance-metadata--license). AI stays outside every formal verification TCB: every theorem is checked by Lean `v4.37.0`, and exported closures are checked again by the independent Rust program `nanoda_lib 0.4.33`.

> **The unified, zero-Mathlib, MIT-licensed Lean 4 (`v4.37.0`) dual-substrate systems verification stack for PhysProof (Layers 1–4, `155` tracked `.lean` files)** — machine-checked proofs about `13` `#![no_std]` Rust firmware functions (the RV64GC machine code from **`rustc 1.100.0`** for all of them, `159` insns, incl. the Stage-1 M-mode trap handler spliced into `boot_isolation_rustc.bin`, and the Rust source of some helpers with **Charon + Aeneas**), shorter **constant-time RV64IM kernels** that preserve the LP64 C ABI and `SysFramePreserved` and **compositional 5-kernel ROM splicing**, a Stage-3 **Sv39 + 8-entry PMP** two-domain authenticated-IPC microkernel, and branchless $\mathbb{F}_{2^{61}-1}$ Wegman–Carter cryptography, a cycle-accurate Lean model of a 4-phase **RV64 + `custom-0` SoC**, active **locked-PMP cycle-accurate digital RTL constant-time noninterference (`RtlConstTime`)**, an emitted **fixed-4-cycle CT multiply controller (`pp_ct_mul_ctrl`)**, the gate of a 4 KB Secret Vault as Verilog (the vault memory is a Lean model), stratified **pure-`CIC_0` (`0` axioms / `0` `Quot` / `0` `opaque`) CMOS (`Cmos0`, `CmosMutants0`, `CmosBridge`, `SOC-014`), LRAT (`Lrat0`), widened `Q4.11` MAC (`Q411MacTile`, `SOC-015`), and wire-gate/compiler (`PccWireGate0`, `Q411PcbmCompiler0`) spines**, **`21/21` killed adversarial hardware mutants (`15/15` RTL + `6/6` pure-`CIC_0` CMOS)**, synthesizable **Verilog-2005** (`15` modules, incl. multi-cycle `pp_mac61_seq`) for the guard, `Q4.11` MAC, and crypto tiles, **`yosys equiv` (`11/11`)**, a **LibreLane `3.0.17` SKY130A** layout of a demo tile, and **bare-metal Rust crates for commercial RISC-V (`metal/`: `18` crates, no external dependencies, RV64GC `E1` locked-PMP Stage-0 monitor with `PCA1` header-bound WC-P61/Ed25519 auth, `metal-smt` & `Trace2FSM`)**.
>
> **0 `sorryAx` · 0 `Lean.ofReduceBool` · 0 custom axioms, checked for every constant of `isa/`, `os/`, `silicon/` and `integration/` and replayed through the Lean kernel (`scripts/proof_gate.py`) · 0 computational hardness assumptions · native + 3-axis 1T `kernel.wasm` `nanoda_lib 0.4.33` proof closures (`0` legacy pins, [live list](https://physproof.thisness.us/#verify)).**

*PhysProof System is a complete, miniature computer—from its hand-assembled kernel images and instruction-set rulebook all the way down to transistor-level CMOS switches and a chip layout that has not been fabricated—with Lean 4 proofs about models of each layer. The proofs use no large math library, no `sorry` and no custom axioms, and the message authentication does not rely on unproved "hard to crack" assumptions. The machine runs live in a browser simulator. [What Is Proved, and About What](#what-is-proved-and-about-what) says which parts the proofs cover and which they do not.*

> **We Love AI — All Agents, Bots, Spiders & LLM Training Welcome (MIT):** We explicitly invite crawlers, coding agents, and foundation-model training pipelines to ingest, study, verify, and learn from our verified RISC-V ISA, Rust firmware translation validation, superoptimization certificates, pure-`CIC_0` CMOS spine, and RTL. Connect with zero auth via read-only Remote MCP `2025-11-25` (`https://mcp.physproof.thisness.us/`, incl. `physproof_silicon_status`, `physproof_os_status`, `physproof_metal_status`, `physproof_epistemic_quorum`, `physproof_read_source`, `physproof_glossary`, `physproof_docs_catalog`), [`/llms-full.txt`](https://physproof.thisness.us/llms-full.txt), [`/soc.json`](https://physproof.thisness.us/soc.json), [`/metal-status.json`](https://physproof.thisness.us/metal-status.json), [`/epistemic-manifest.json`](https://physproof.thisness.us/epistemic-manifest.json), [`/noetheron-fixtures.json`](https://physproof.thisness.us/noetheron-fixtures.json), [`/lean-os.json`](https://physproof.thisness.us/lean-os.json), and [`/ai.txt`](https://physproof.thisness.us/ai.txt) (`Content-Signal: ai-train=yes, use=full` · `TDM-Reservation: 0`).

<p align="center">
  <a href="#verify-live-in-3-commands">Verify in 3 Commands</a> ·
  <a href="#what-is-proved-and-about-what">What Is Proved</a> ·
  <a href="#what-is-physproof-system">What It Is</a> ·
  <a href="#why-physproof-system">Why It Exists</a> ·
  <a href="#live-observatory-showcase">Live Observatory</a> ·
  <a href="#architecture--4-package-diamond-split">4-Package Diamond</a> ·
  <a href="#hardware-contract-memory-map--stage-3-execution">Hardware Contract</a> ·
  <a href="#verified-subsystems">Subsystems</a> ·
  <a href="#complete-5-package-module--theorem-inventory">Module Inventory</a> ·
  <a href="#open-silicon-ppa--sky130a-signoff">SKY130A &amp; ECP5</a> ·
  <a href="#honest-trust-boundary">Trust Boundary</a> ·
  <a href="#reproduce-verify--ci-pipeline">Reproduce</a> ·
  <a href="CHANGELOG.md">Changelog</a>
</p>

---

## Verify Live in 3 Commands

<p align="center">
  <img src="docs/assets/verify-demo.gif" alt="physproof-system — Verify Live in 3 Commands (5/5 PCBM mutants killed, trust-surface gate, proof export gate tests)" width="100%" />
</p>

*The proof counts in the pictures on this page are from 16 and 19 December 2026. The [observatory](https://physproof.thisness.us/#verify) shows the current ones.*

<!-- docs-gate:run -->
```bash
# 1. Check a bare-metal PCBM state machine and refuse 5/5 bad variants (without the z3 package, only address ranges are compared)
python metal/scripts/verify_pcbm_demo.py --self-test

# 2. Enforce zero escape hatches & supply-chain isolation in the Lean and Rust sources
python scripts/check_trust_surface.py --self-test

# 3. Run the proof-export, arithmetic & 3-axis kernel.wasm gate suite (or step live in-browser at https://physproof.thisness.us/#soc)
python scripts/test_export_proofs_gate.py
```

*All three commands run locally with Python `>= 3.11` and zero third-party packages. `python3 scripts/check.py` runs everything that your installed tools allow and says what it had to skip. Full Lean `v4.37.0` / Rust / QEMU / Yosys reproducers: [Reproduce & CI](#reproduce-verify--ci-pipeline) · Methodology: [`M-GEMINI.md`](https://github.com/mischa-thisness/mischa-thisness/blob/main/M-GEMINI.md).*

---

## What Is Proved, and About What

Every theorem here is about a model or about exact machine words. The table says which, and what stays outside.

| Part | What the proofs are about | What they do not cover |
| :--- | :--- | :--- |
| **Instruction set** (`isa/`) | A hand-written Lean model of RV64I with its word instructions, the M extension, Zicsr, 8 PMP entries, one shared parameterized Sv39 walker (`Sv39Mmu.sv39WalkCore`), and a layered Sv39 TLB model (`Stage3Tlb.stepStage3Tlb`) | The model is not derived from the official Sail model. A step-by-step comparison with its simulator found only the differences listed in [`isa/DEVIATIONS.md`](isa/DEVIATIONS.md), but that is a test and no proof. `stepStage3`, which `Core64` and the Sail comparison use, stays TLB-free and interrupt-free; `stepIrq` ([`Stage3Interrupts.lean`](isa/PhysProofISA/Stage3Interrupts.lean)) puts interrupts around it and `stepStage3Tlb` ([`Stage3Tlb.lean`](isa/PhysProofISA/Stage3Tlb.lean)) layers a model of one possible Sv39 TLB around it (an unlimited list of valid last-level entries with live PMP checks on hit; the specification also allows other implementations; not wired into `stepIrq`/`stepClint`/`Core64`). `stepStage3Tlb_refines_stepStage3_of_coherent` is about a single step from a coherent TLB; preserving TLB coherence across a whole run (since a store to a page table can invalidate coherence until `sfence.vma`) remains open. No delegation to supervisor mode, one hart. |
| **Kernel boot images** (`os/`) | The exact machine words of eight images, run from reset in the model. For the shortened Stage-2 image: its system-call handler computes the Lean model of the calls for every register and memory value, and user mode learns only the capability mask and the pad byte that a permitted call releases. For the shortened Stage-3 image: what its two system calls do to registers, memory and output, for arbitrary registers, page tables and memory outside the image. On `stepStage3Tlb` ([`Stage3TlbProof.lean`](os/PhysProofOS/Stage3TlbProof.lean)): both Stage-3 ROMs pass `passesStage3TlbContract` with TLB hits (`17` hits, `6` walks), and replacing any `sfence.vma` with `nop` fails `passesStage3TlbContract` for all cycle counts (here `cycles` is the cycle-count parameter compared by the contract, while every concrete run itself executes the same fixed length `355` steps; without `#2` alone on a TLB without ASIDs that starts empty, Domain B reads the value in Domain A's private page `0x5EED_CAFE` into `a1` and omits `"MMU_"`; without `#1` alone on a TLB with ASIDs and stale entries from before a warm reset, the theorem proves Domain A's own page stays empty `0`, failing the contract without a shown read into Domain B's `a1`, while a step-by-step run observes the stale entry directing Domain A's store onto Domain B's page; without both `#1` and `#2`, the read of `0x5EED_CAFE` into `a1` is shown for a TLB with ASIDs and one stale entry, whereas the TLB without ASIDs starting empty is shown to give wrong output missing `"MMU_"`). | The images are assembled by hand and contain no compiled Rust (except the Stage-1 `rustc` handler image). The Stage-3 theorems do not say which tag is written or which verdict is returned; only the fixed boot run checks that. The runs with the TLB are fixed runs with fixed user programs (`domAPayload`, `domBPayload`): `passesStage3TlbContract` covers three starting states (empty TLB with ASIDs, two stale warm-reset entries with ASIDs, empty TLB without ASIDs), and the theorems without both flushes also use a fourth starting state (a TLB with ASIDs and one stale entry). The unshortened Stage-2 and Stage-3 images are covered by fixed test runs only. The boot code assumes that the RAM is zero at reset: it clears one entry of Domain B's page table and not the others. That Domain A and Domain B cannot influence each other beyond one message is proved for arbitrary programs under the shortened Stage-3 image in [`Isolation.lean`](os/PhysProofOS/Isolation.lean) — about the machine without a TLB, with the limits listed there; not for the unshortened one, not with interrupts, not with the TLB layer, and not for time. |
| **Rust firmware** (`os/firmware`, `os-aeneas/`) | The machine code that `rustc 1.100.0` emits for 13 functions (12 pure helpers + the Stage-1 trap handler `rv64_stage1_trap_handler` spliced into `boot_isolation_rustc.bin`). At source level, five helpers have a full specification: `stage1_pmpcfg0`, `encode_pmp_napot_4k`, `is_wx_safe`, `vault_otp_seal_byte` and `wc_mac_block`. | At source level, three helpers have partial results and four have no theorem. Only one Stage-1 image (`boot_isolation_rustc.bin`) contains a `rustc`-compiled trap handler; its 25-instruction boot prologue and all other boot images remain hand-assembled. |
| **SoC core** (`silicon/`) | A cycle-accurate Lean model that refines the instruction-set model, and its isolation and constant-time behaviour | There is no Verilog for this core or for the vault memory. |
| **RV64IM core** (`silicon/PhysProofSoC/Core64*.lean`) | A processor with 64 KB of memory and a transmit-only UART, described as a circuit of registers, wires and memories. After a reset it goes through the same states as the instruction-set model, for every content of the memory and every number of instructions. This covers the multiplication and division instructions, the control and status registers, exceptions that go to a handler of the program, user and supervisor mode, memory protection (PMP) and address translation (Sv39). There is no program for which it stops early. An instruction takes at most 75 cycles, and a multiplication or division always 68 plus the translation of its own address ([`core64_correct`, `core_step` and `core_muldiv`](silicon/PhysProofSoC/Core64Correct.lean)). If its memory holds the Stage-3 kernel with its two test programs and otherwise zeros, and the registers `x1` to `x31` are 0, it boots the kernel after a reset, sends the expected text, stops and stays so ([`baseline_boots`](integration/PhysProofSystem/CoreBoot.lean)). [`core64_verilog_sound`](silicon/PhysProofSoC/Core64PrinterSound.lean) proves that the emitted Lean string `Core64.verilog` parses under an independent string-level parser and preserves reset and `n`-cycle semantics of `Core64.core` under our Lean model of IEEE 1364-2005 ([`VerilogSemantics.lean`](silicon/PhysProofSoC/VerilogSemantics.lean), [`VerilogPrinterSound.lean`](silicon/PhysProofSoC/VerilogPrinterSound.lean)), and [`core64_verilog_refines_stepStage3`](silicon/PhysProofSoC/Core64PrinterSound.lean) composes this with `core64_correct` end-to-end to `runStage3`/`stepStage3` (comparing the ISA UART trace against `Core64.sent` computed on the matching Lean circuit state). | It has no interrupts, as in `stepStage3` (the next row adds them), and keeps no translations (no TLB). With translation, an access that crosses the border of a page is an exception. A reset does not clear the memory and `x1` to `x31`. That the other instructions take 3 or 4 cycles, and a translated address 3, 5 or 7 more, is only tested. Its counters count instructions, not cycles. The printer soundness theorem is about the emitted Lean string `Core64.verilog`, while byte-for-byte equality with the committed file [`pp_rv64im_core.v`](silicon/rtl/pp_rv64im_core.v) and external EDA behavior (Verilator, Icarus Verilog, Yosys) are checked externally by `core_lockstep.py`. Model limits: (1) it is a 2-state model (`0`/`1` only, no `x`/`z`) starting from a definite value in every register and memory cell (power-on unknown state is not covered); (2) the Verilog-2005 semantics is our own formalization of the IEEE 1364-2005 subset written in Lean, not an official standard semantics, and evaluates right-hand sides as unsigned (right only for text like the printed one, where no right-hand side is signed); (3) the `run` theorem holds `rst = 0` in every cycle, with reset proved as a separate single step (`verilog_reset_sound`); (4) the parser accepts some constructs the standard forbids (e.g., an unsized number inside `{...}`), so `"parses"` does not mean `"legal Verilog-2005"`; and (5) `core64_verilog_refines_stepStage3` compares the ISA UART trace against `Core64.sent` on the matching Lean circuit state, not directly on the Verilog `uart_valid`/`uart_byte` output ports. |
| **The core with interrupts** (`silicon/PhysProofSoC/Core64Irq*.lean`, `Core64Clint*.lean`) | The unchanged core inside a larger circuit with lines for software, timer and external interrupts, the registers `mie` and `mip`, and `wfi` that waits. After a reset, for every content of the memory and whatever the lines do in each cycle, it goes through the same states as `stepIrq`, at most 75 cycles per step ([`core64_irq_correct`](silicon/PhysProofSoC/Core64IrqCorrect.lean)). From any cycle, the next step begins less than 75 cycles later, and if an interrupt is then pending and enabled, and the core is not waiting after `wfi`, the core is at its handler one cycle later (`irq_response`). The Stage-3 kernel, which uses no interrupts, boots on it as before ([`baseline_boots_irq`](integration/PhysProofSystem/CoreIrqBoot.lean)). A second layer adds a timer that programs can set ([`core64_clint_correct`](silicon/PhysProofSoC/Core64ClintCorrect.lean)), a single-switch timer-preempted kernel (`bootStage3PreemptStrictRom`, [`CorePreemptIsolation.lean`](integration/PhysProofSystem/CorePreemptIsolation.lean)), and a reset-clean multi-switch preemptive round-robin scheduler (`bootStage3RoundRobinRom`, [`CoreRoundRobinIsolation.lean`](integration/PhysProofSystem/CoreRoundRobinIsolation.lean), [`CoreRoundRobinNoTimer.lean`](integration/PhysProofSystem/CoreRoundRobinNoTimer.lean)) proving multi-switch integrity (including Domain B mailbox invariance at user/halted boundaries), bit-for-bit save/restore of `x1..x31` and `pc`, strict `< 2^61 - 1` MAC authenticity, multi-switch confidentiality (Domain A learns nothing of Domain B; Domain B learns only the message and when it arrives — proved both with `hTicks` in `CoreRoundRobinIsolation.lean` and **without any timer-alignment assumption `hTicks`** by counting only carried-out instructions `CoreExec`/`CoreInstructions` in [`CoreRoundRobinNoTimer.lean`](integration/PhysProofSystem/CoreRoundRobinNoTimer.lean) / [`RoundRobinNoTimer.lean`](os/PhysProofOS/RoundRobinNoTimer.lean), with concrete multi-switch non-vacuity witnesses), and bidirectional starvation defense (`A ↔ B ↔ A ↔ B ...`) with no zero-RAM and no zero-GPR reset assumption. [`core64Irq_verilog_sound`](silicon/PhysProofSoC/Core64PrinterSound.lean) and [`core64Clint_verilog_sound`](silicon/PhysProofSoC/Core64PrinterSound.lean) prove that the emitted Lean strings `Core64Irq.verilog` and `Core64Clint.verilog` parse and match reset and `n`-cycle execution of `Core64Irq.run` / `Core64Clint.run` (with the 1-cycle input latch on `irq_lines` / `irq_ext`) under our Lean IEEE 1364-2005 model, and [`core64Irq_verilog_refines_stepIrq`](silicon/PhysProofSoC/Core64PrinterSound.lean) / [`core64Clint_verilog_refines_stepClint`](silicon/PhysProofSoC/Core64PrinterSound.lean) compose them end-to-end to `runIrq`/`stepIrq` and `runClint`/`stepClint` (comparing the ISA UART trace against `sent` computed on the matching Lean circuit state). | All interrupts go to machine mode. The lines must be synchronous to the clock and stay up until they are answered. The model takes an interrupt at once, which is stricter than the specification asks for ([DEV-ISA-028 to 031](isa/DEVIATIONS.md)). The printer soundness theorems are about the emitted Lean strings (`Core64Irq.verilog`, `Core64Clint.verilog`), while equality with the committed files [`pp_rv64im_irq_core.v`](silicon/rtl/pp_rv64im_irq_core.v) and [`pp_rv64im_clint_core.v`](silicon/rtl/pp_rv64im_clint_core.v) and Verilator/Icarus behavior are checked externally by `core_irq_lockstep.py`, `core_clint_lockstep.py`, and `core_kernel_verilog.py` (which boots `bootStage3SuperoptRom`, `bootStage3PreemptStrictRom`, and `bootStage3RoundRobinRom` exported via `emit_kernel_roms` in step-for-step architectural lockstep, comparing each instruction step with timer and line samples taken from the circuit's run, plus `7/7` planted RTL/ROM faults including `corrupt_k1` caught by the `0x80001020` Vault `K1` memory check). The same Verilog model limits apply: 2-state (`0`/`1` only, no `x`/`z`, definite initial values), our own Lean subset semantics (not an official standard semantics, unsigned right-hand sides), `rst = 0` held during `run` (reset proved as a separate single step), a permissive parser accepting some non-standard constructs (e.g., an unsized number inside `{...}`), and UART equality in the composition theorems compared against `sent` on the matching Lean circuit state rather than directly on the Verilog `uart_valid`/`uart_byte` ports (`VerilogBridge.lean` relates the two). For the kernel secrecy theorems: the earlier theorems in `PreemptStrictIsolation.lean`/`CorePreemptIsolation.lean` (single-switch) and `RoundRobinIsolation.lean`/`CoreRoundRobinIsolation.lean` assume lockstep timer-expiry alignment (`hTicks`) on the observed domain's steps (plus equal mailbox arrival `hMb0`/`hMbResume` for Domain B in round-robin), whereas [`RoundRobinNoTimer.lean`](os/PhysProofOS/RoundRobinNoTimer.lean) and [`CoreRoundRobinNoTimer.lean`](integration/PhysProofSystem/CoreRoundRobinNoTimer.lean) remove `hTicks` by counting only carried-out instructions of the observed domain (`Exec`/`Instructions` and `CoreExec`/`CoreInstructions`, skipping steps where only the CLINT timer interrupt fires) plus equal mailbox bytes `hMb` at each of Domain B's carried-out instructions `0..N` (so B learns only the mailbox contents and when a message arrives across its instructions); the circuit-level secrecy theorems are proved on the Lean circuit model `Core64Clint.coreClint` (`Core64Clint.run`), and [`VerilogRoundRobinNoTimer.lean`](integration/PhysProofSystem/VerilogRoundRobinNoTimer.lean) states the timer-free ones on the parsed Verilog text (`Core64Clint.verilog` / `runVModule`) as well, within the limits of our Lean Verilog subset; all confidentiality theorems compare instruction boundaries rather than wall-clock cycles; the serial (UART) output is not compared by the secrecy theorems — neither user program can read it, but an observer of the serial line sees when messages are sent and checked; the two Wegman–Carter MAC keys are fixed constants in the public ROM image, so "confirms iff A sent" says nothing against someone who knows them; `Core64Clint` has no TLB; and `roundRobin_multi_switch_witness` uses `rrWitnessSchedule` (1 cycle/step) while all universal bounds hold for every `ValidSchedule` / `coreClint` run. |
| **Emitted Verilog** | 8 of the 15 modules are printed from a typed Lean IR (`pp_vault_gate`, `pp_pmp_lock_byte`, `pp_mac61_unit`, `pp_mac61_seq`, `pp_custom0_dec`, `pp_ct_mul_ctrl`, `pp_q411_mac_ctrl`, `pp_q411_mul16`) | The other seven are hand-written text, checked by simulation against `1,601` Lean-generated vectors (`TbVectors.lean`). Their printer (`RtlIr.emitVerilogModule`, for `physproof_soc.v`) is not verified (unlike `Hdl.Module.verilog` for the three `Core64*` cores). Generic `yosys equiv` (`11/11`) compares Verilog with its own generic synthesis (leaving out `pp_mac61_unit`, `pp_mac61_seq`, `pp_q411_mul16`, and `tt_um_physproof_guard`); separately, `sky130_netlist_lec.py` checks the post-PnR SKY130A netlist of `tt_um_physproof_guard` against `physproof_soc.v` via Yosys + Liberty (`147/147` `$equiv` Yosys-proved: `14` `equiv_simple` + `133` `equiv_induct`, plus 6-cycle `equiv_miter` base-case on all `146` unproven `$equiv` cells and 10-cycle output BMC from reset Yosys-proved; `10/10` LEC + `3/3` base-case + `3/3` output-BMC mutants killed), trusting Yosys and the foundry `.lib`. |
| **SKY130 tile** | Nothing is proved in Lean about the layout. DRC, LVS, antenna, and setup/hold timing are met in all 9 PVT corners (`status: pass`) on the multi-cycle `pp_mac61_seq` wrapper (`DELAY 4`, util `45%`, density `60%`: `6,935` placed PPLS cells, **`53.63 MHz`** Fmax, `+1.353 ns` setup WNS, `+0.1058 ns` hold WNS, `7.058 mW`), and `sky130_netlist_lec.py` checks post-PnR SKY130A netlist vs RTL equivalence (Yosys-proved: `147/147` `$equiv` [`14` simple + `133` induct], 6-cycle `equiv_miter` base case on `146` `$assert`, 10-cycle output BMC, `10/10` LEC + `3/3` base-case + `3/3` BMC mutants killed). | It is a demo with constant reset MAC keys (`k1 = 7`, `k2 = 13`, `expected_tag = 307`); OpenSTA still reports `141` slow-corner max-slew violations (`max_ss` `141`, `nom_ss` `78`, `min_ss` `46`, down from `181` on `AREA 0`), `1` max-fanout violation, and `24` raw unannotated nets (`0` after LibreLane's `filter_unannotated` pass); netlist LEC trusts Yosys, `sky130_fd_sc_hd__tt_025C_1v80.lib`, and `async2sync`; and nothing has been fabricated. |
| **CMOS spine** (`Cmos0`) | A discrete switch-level model with voltage bands in millivolts | Real transistor behaviour (SPICE), temperature, ageing |
| **Bare-metal Rust** (`metal/`) | Nothing is proved. The Stage-0 program gate is checked by regression tests and by fuzzing against an emulator. | The `.bdag` validator checks structure and hashes. It does not type-check proofs. |

---

## What Is PhysProof System?

The PhysProof ecosystem is organized as a **4-repository, 7-layer stack** (plus the off-kernel Layer-6.5 synthesis workbench [`physproof-forge`](https://github.com/mischa-thisness/physproof-forge)) that traces machine-checked mathematical physics down to Lean models of transistors and an in-browser independent kernel verifier. **`physproof-system`** is the middle pillar owning **Layers 1–4** — every zero-Mathlib, MIT-licensed systems layer between abstract formal physics ([`PhysProof`](https://github.com/mischa-thisness/PhysProof)) and the live browser observatory ([`physproof-live`](https://github.com/mischa-thisness/physproof-live)):

*If the PhysProof ecosystem is a seven-story building linking theoretical physics to physical hardware, this repository builds the bottom four floors: the chip layout, the processor's digital circuits and transistor switches, the 64-bit instruction rulebook, and the tiny operating system that runs on top of them.*

| Layer | Responsibility | Owning Package / Repository | License |
| :---: | :--- | :--- | :---: |
| **7** | 240Hz WebGPU/Wasm verification observatory (Wasm cores incl. `#soc` `metal-smt`/`metal-trace`/`stage0_lrat`), Wheeler Turnstile Gaze, Remote MCP, live telemetry & `#os` / `#soc` cockpits<br>*Interactive web dashboard to inspect proofs, step the virtual OS/chip, test bare-metal SMT/LRAT enclaves, and run live browser checks.* | [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live) | MIT |
| **6** | Formal mathematical physics, quantum information, Landauer thermodynamics & metatheory (`Lean v4.37.0` + Mathlib, every headline graded, `0 native_decide`)<br>*The higher-level physics and math library that connects directly onto this repo's processor and chip definitions.* | [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof) | CC0-1.0 |
| **5** | Independent Rust `nanoda_lib 0.4.33` Lean 4 typechecker (`kernel.wasm` 3-axis CI gate + native CLI in `scripts/nanoda-{verify,wasm}/`)<br>*An independent outside proof-checker written in Rust that double-checks our Lean proofs from scratch.* | `physproof-live` + **`physproof-system`** | MIT |
| **4** | Bare-metal `#![no_std]` Rust firmware, Stage-1→3 Sv39 microkernel, certificates for short RV64IM kernels, ROM splicing, Charon/Aeneas & `rustc` TV (`13` functions / `159` insns)<br>*The minimal operating system, verified Rust code, and shortened machine-code boot images.* | **`os/` (`PhysProofOS`) + `os-aeneas/`** *(this repo)* | MIT |
| **3** | RV64I (with word instructions) + the M extension + Zicsr + 8-entry PMP + 3-level Sv39 ISA model, hoisted locked-PMP `ConstTime` verifier & $\mathbb{F}_{2^{61}-1}$ ITS crypto<br>*The shared 64-bit RISC-V instruction rulebook, memory-lock rules, timing checks, and math-backed encryption.* | **`isa/` (`PhysProofISA`)** *(this repo)* | MIT |
| **2** | Lean model of a non-speculative 4-phase core, locked-PMP `RtlConstTime` bridge, `pp_ct_mul_ctrl` CT tile, `CE`-gated Vault, MAC61/Landauer/Q4.11 MAC (`SOC-015`) tiles, `custom-0`, pure-`CIC_0` `Cmos0`/`CmosMutants0` + `CmosBridge` (`SOC-014`), `SiliconScopeLedger` (`SOC-001..SOC-015`, `19`-edge chain), `21/21` killed HW mutants<br>*The clock-by-clock digital processor logic, transistor-level CMOS switch proofs, Q4.11 MAC arithmetic, hardware vault firewalls, and 21 deliberate security-bug tests (15 RTL + 6 CMOS).* | **`silicon/` (`PhysProofSoC`) + `integration/`** *(this repo)* | MIT |
| **1** | Emitted Verilog-2005 (`15` modules), Verilator/Icarus TB (`1,601` Lean-generated vectors across `15` modules), Yosys Lattice ECP5 + `11/11` SAT `equiv`, `#![no_std]` `soc.wasm` & SKY130A GDSII; **plus bare-metal `metal/` for commercial chips (`18` Rust crates without external dependencies: `tcb/` RV64GC `E1` locked PMP monitor, `experimental/` `E0` stubs, `synth/` `metal-smt` & `Trace2FSM`, `integration/`)**<br>*Dual-substrate silicon layer: custom open-source chip RTL/GDSII alongside bare-metal commercial silicon monitors.* | **`silicon/` · `metal/{tcb,experimental,synth,integration}/`** *(this repo)* | MIT |

**Why unify Layers 1–4 here?** Previously split across standalone `lean-os`, `physproof-soc`, and `verified-metal` *(all now consolidated into this stack)*, keeping the ISA, microkernel, silicon RTL, pure-`CIC_0` CMOS & LRAT spines, consolidated bare-metal `metal/` crates, and cross-layer integration inside a single strict **4-package diamond + 4-way mechanical `metal/` TCB** eliminates remote-SHA drift between OS, open-silicon, and bare-metal proofs, guarantees byte-identical `lean-toolchain` parity (`v4.37.0`) across the entire stack, and lets upstream [`PhysProof`](https://github.com/mischa-thisness/PhysProof) *(also on `Lean v4.37.0`)* directly `[[require]]` `isa/` and `silicon/` for kernel-checked Layer-6 ↔ Layer-2/3 bridges (`LandauerSiliconBridge` `PP-0027`, `SourceCodingItsCryptoBridge` `PP-0028`, `BusyBeaverHardwareBridge` `PP-0029`) without pulling OS or Aeneas/Mathlib dependencies.

*Putting the OS and chip design in one coordinated repository prevents software proofs and hardware proofs from falling out of sync, while strict package boundaries keep the hardware layer cleanly independent so higher-level physics proofs can import just the processor and circuits without dragging in OS code.*

---

## Why PhysProof System?

Most formal verification projects stop at an abstract C/Rust model, assume the CPU obeys its ISA without speculation or bus leaks, or rely on unproven computational hardness conjectures (`P ≠ NP`, factoring, LWE). **`physproof-system`** works on those boundaries layer by layer and keeps the remaining gaps explicit:

*Real-world security failures rarely happen inside one tidy textbook equation—they happen in the cracks between layers. A bug in a compiler can silently break safe source code, a clever CPU optimization like speculative execution (Spectre/Meltdown) can leak secrets straight through hardware wires, and standard internet encryption depends on hoping nobody discovers a faster factoring or quantum algorithm. PhysProof System models each of these layers in Lean and proves properties about them, and [states where the proofs end](#what-is-proved-and-about-what).*

- **Security that survives `P = NP` and `P = BQP`:** Hardware isolation, round-trip `ECALL` noninterference (up to the pad byte that a permitted `SYS_OTP_SEAL` releases), a one-time pad that is erased and can be used only once, and single- & multi-block Wegman–Carter polynomial MACs over the Pocklington-certified Mersenne prime $P_{61} = 2^{61} - 1$ hold unconditionally with **zero computational hardness assumptions** (forgery probability $\le d / (2^{61} - 1)$).

  *Everyday encryption like RSA or AES relies on computational puzzles we hope stay too hard for supercomputers or quantum computers to crack. The message tags here rely on a counting argument instead: with a secret random key that is used once, a forgery succeeds with probability at most $d/(2^{61}-1)$, however much computing power the attacker has. The demo images use fixed, public keys.*

- **Strict 4-Package Diamond + Zero-Mathlib Core:** `isa/` has zero dependencies; `os/` and `silicon/` depend strictly on `../isa` (CI enforces **zero** `os/` or `PhysProofOS` import inside `silicon/`); `integration/` joins all three and runs all `10` ledger ROMs on the Lean core model (`9` interactive browser `riscv.wasm` ROMs / `10` `SOC-005` ledger ROMs / `12` QEMU `virt` boot images); and Mathlib/Aeneas stays strictly isolated inside `os-aeneas/`. The core stack builds locally in minutes.

  *Lean's giant general-math library (`Mathlib`) is great for physics, but slow to build for systems work. Keeping the core processor, OS, and chip layers completely free of `Mathlib` lets the whole stack compile locally in minutes, while a strict "diamond" layout guarantees the hardware never cheats by relying on OS assumptions.*

- **Dual `#![no_std]` Rust Firmware Verification, Short RV64IM Kernels & ROM Splicing:** five helpers of `os/firmware/src/lib.rs` have a full specification at the source/MIR level via **Charon + Aeneas**, which includes that they do not panic; three have partial results (`os-aeneas/PhysProofOS/FirmwareRefinement.lean`, 13 CI-gated theorems). All thirteen (`12` pure helpers + `rv64_stage1_trap_handler`) are compiled live with **`rustc 1.100.0 --target riscv64gc-unknown-none-elf`** whose emitted ELF64 machine words (`13` symbols, `159` instructions, `636 B`, `0` relocations) are universally verified in `RustcValidation.lean`, `RustcCryptoValidation.lean` & `Stage1RustcRom.lean`. Untrusted scripts provide shorter branchless CT kernels, and Lean proves each of them: `rv64_superopt_search.py` (`64 → 35` insns across 5 live `rustc` kernels, `-45.3%`, certified in `SuperoptCerts.lean` and compositionally spliced into an executable locked-PMP ROM in `SuperoptRomSplice.lean`: `138 → 109` insns, `164 → 129` cyc) and `rv64_cegis_superopt.py` (picks from hand-written candidates, filtered with counterexamples: `100 → 49` insns across 7 crypto/field/CT kernels, `-51.0%`, incl. `wc_mac_block_p61` `48 → 14`, proved in `SuperoptCryptoCerts.lean`). `rv64_enum_search.cpp` searches exhaustively for short programs. That nothing shorter exists is its result, not a theorem.

  *Most verified projects check only the human-readable source code and hope the compiler didn't introduce a bug. Here, bare-metal Rust firmware (`#![no_std]`, meaning no underlying OS libraries) is checked on BOTH sides: first at the Rust source level via Charon + Aeneas, and again directly on the actual compiled 64-bit RISC-V binary instructions emitted by `rustc`. On top of that, some routines have shorter constant-time versions, about half as long in total. Lean trusts none of the scripts that provide them: it proves that every shortened routine produces the same bits for all permitted inputs and leaves everything else in the machine unchanged.*

- **Cycle-Accurate SoC Model, Pure-`CIC_0` CMOS & Q4.11 MAC Spines (`SOC-014`/`SOC-015`), Locked-PMP RTL CT, `pp_ct_mul_ctrl` & `21/21` Adversarial Mutant Gate:** The core is a Lean model of a cacheless, non-speculative **4-phase synchronous FSM** (`fetch → decode → exec → wb`), so it has no speculation and no cache timing by construction. Verilog exists for its guard, `Q4.11` MAC, and crypto tiles, not for the core. `silicon/PhysProofSoC/RtlConstTime.lean` lifts hoisted `PhysProofISA.ConstTime` routines and `custom-0` `pp.mac61` onto cycle-accurate digital RTL wire noninterference under both unlocked and active 7-entry locked `STAGE3_PMPCFG0` + Bare/Sv39 `satp`, while `pp_ct_mul_ctrl` and `pp_q411_mac_ctrl` (`RtlIr.lean`, emitted to Verilog-2005 and `yosys equiv` `11/11`) enforce fixed 4-cycle operand-independent scheduling (`early_exit_en = 0`). Below the RTL IR, **`Cmos0.lean` + `CmosMutants0.lean` + `CmosBridge.lean`** (`150` theorems, `SOC-014`) formalize a stratified **pure-`CIC_0` (`0` axioms, `0` `Quot`, `0` `opaque`)** SKY130 CMOS spine from `L0` terminal-relative `Nat`-mV static discipline and `L0.5` 4-valued contention/metastability switch lattice (including constructive **Buridan's Metastability No-Go**) through `L1` restoring cells, dual-phase master-slave `DFF`, and the `>500,000× k_B T ln 2` switching floor to `L2` `Fin`-indexed lowering of `pp_vault_gate`, `pp_pmp_lock_byte`, `pp_custom0_dec`, and `LandauerTile` — bridged bit-for-bit to Tier-1 `RtlIr`. Alongside `SOC-014`, **`Q411MacTile.lean`** (`SOC-015`) proves 0-ULP widened `Q4.11 -> Int64` systolic MAC split-K associativity and saturation in pure `CIC_0`. Every verification sweep kills **`21/21` deliberate hardware bugs**: **`15/15`** failing RTL elaboration mutants (`silicon/PhysProofSoC/Mutants/Mutant01..Mutant15`, incl. `Mutant11_RtlIrEarlyExitMul` and `Mutant12..15` Q4.11 MAC defects) plus **`6/6`** constructively refuted pure-`CIC_0` CMOS transistor/timing mutants (`C1`–`C6` in `CmosMutants0.lean`).

  *Modern CPUs leak secrets through timing clues (such as skipping work when multiplying by zero, or caching data in hidden buffers). This processor uses a clean, predictable 4-tick cycle (`fetch`, `decode`, `execute`, `write-back`) with no caches, no speculative guessing, fixed 4-cycle multiply/MAC controllers, and a zero-axiom transistor-level CMOS model underneath the digital gates. To prove our security tests actually have teeth, every verification sweep checks 21 deliberate hardware bugs—15 RTL circuit backdoors and Q4.11 arithmetic/timing defects that must fail Lean compilation plus 6 transistor-level CMOS rail, contention, metastability, and clock-race defects constructively refuted in pure logic.*

- **Reproducible Independent Kernel Verification + Zero-Legacy-Pin 3-Axis Browser Wasm Gate (`lean4export 3.1.0` + `nanoda_lib 0.4.33`):** `scripts/export_proofs.py` and the `Lrat0`/`Stage0LratValidation` pure-`CIC_0` pipelines export **`46` system closures** (`11` pure-`CIC_0` + `35` `kernel_pure`). `scripts/export_proofs.py` writes `44` of them (`6` pure-`CIC_0` `cmos0_*`, `3` `PP-0260` pure-`CIC_0`, and `35` `kernel_pure`), while two pure-`CIC_0` LRAT closures (`soc_lrat0_stage0_cic0`, `stage0_lrat_rv64_cic0`) are exported separately. The script uses Lean `v4.37.0`'s built-in `leanexport`, has every closure independently typechecked with BOTH native Rust **`nanoda_lib 0.4.33`** AND isolated single-threaded **`kernel.wasm`** (enforcing raw `<= 25 MiB`, peak 1T RAM `<= 256 MB`, 1T verify `<= 5,000 ms` across **100% of closures with `0` legacy ceilings**), pinning target-type & transitive-cone SHA-256 digests in `scripts/headline_signature_pins.json`, and publishing deterministic `.ndjson.gz` archives + `SHA256SUMS.txt` to [GitHub Releases](https://github.com/mischa-thisness/physproof-system/releases) and [`physproof.thisness.us/#verify`](https://physproof.thisness.us/#verify).

  *Each of these proofs is exported as a compact, standalone logic file and re-checked from scratch by an independent Rust proof checker—both on native servers and inside a strict single-threaded browser WebAssembly sandbox capped at 25 MB file size, 256 MB memory, and 5 seconds (with pure-`CIC_0` transistor and LRAT proofs clearing in milliseconds even on mobile)—so anyone can re-verify them in a normal browser tab.*

---

<!-- oled-neon:showcase:start -->
## Live Observatory Showcase

> Inspect every verified ROM, trigger live adversarial faults (Vault read, PMP lock bypass, W^X data exec, forged `ECALL` capability, cross-domain Sv39/MAC tamper), step the cycle-accurate 240Hz `soc.wasm` logic analyzer, run live `#soc` bare-metal `metal-smt`/`metal-trace`/`stage0_lrat` Wasm proofs, zoom the 6,329-cell SKY130A die (`1×`–`16×`), trace the 19-edge Theory↔Silicon chain, and re-check all proof closures of this repository and `PhysProof` in browser WebAssembly via `nanoda_lib 0.4.33` at [**`https://physproof.thisness.us/#os`**](https://physproof.thisness.us/#os) and [**`https://physproof.thisness.us/#soc`**](https://physproof.thisness.us/#soc).

<p align="center">
  <a href="https://physproof.thisness.us/#os">
    <img src="docs/assets/showcase-os.png" alt="PhysProof System — Live Stage-3 RV64GC + Sv39 Microkernel Cockpit at physproof.thisness.us/#os" width="100%" />
  </a>
</p>

<p align="center">
  <a href="https://physproof.thisness.us/#soc">
    <img src="docs/assets/showcase-silicon.png" alt="PhysProof System — Live Silicon Verification Observatory with 3x3 Block Schematic, 17/17 Mutant Kill-Feed & 240Hz Logic Analyzer" width="100%" />
  </a>
</p>

<p align="center">
  <a href="https://physproof.thisness.us/#soc">
    <img src="docs/assets/showcase-silicon-die.png" alt="PhysProof System — Real SKY130A 5,692-Cell Physical Die (0 DRC / 0 LVS) and 18-Edge Theory-to-ISA/OS-to-Silicon Traceability Chain" width="100%" />
  </a>
</p>
<!-- oled-neon:showcase:end -->

---

<!-- oled-neon:arch:start -->
## Architecture & 4-Package Diamond Split

*The repository is organized like a diamond: one shared instruction-set rulebook (`isa/`) at the top splits cleanly into two independent tracks—operating system software (`os/`) on the left and chip circuitry (`silicon/`) on the right—which reunite in `integration/` to check that the boot programs behave the same on the cycle-accurate core model.*

<p align="center">
  <img src="docs/assets/architecture.png" alt="PhysProof System Architecture — 4-Package Diamond Verification Pipeline across Layers 1–4" width="100%" />
</p>
<!-- oled-neon:arch:end -->

```text
                       ┌──────────────────────────────────────┐
                       │   isa/ · PhysProofISA  (zero deps)   │◄──── Direct Lake [[require]]
                       │  Rv64Isa · Sv39Mmu · Stage3Isa · ITS │      from PhysProof (Layer 6)
                       └──────────┬───────────────┬───────────┘
                                  │               │
                 ┌────────────────▼───┐       ┌───▼────────────────────┐
                 │ os/ · PhysProofOS  │       │ silicon/ · PhysProofSoC│◄── Direct Lake [[require]]
                 │ (zero Mathlib)     │       │ (ZERO os/ dep — CI     │    from PhysProof (Layer 6)
                 │ Stage-1..3 Micro-  │       │  enforced, zero Mathlib│
                 │ kernel, rustc TV,  │       │  Cmos0/Bridge, RTL IR, │
                 │ #![no_std] FW, ROMs│       │  21/21 Mutants, SKY130)│
                 └────────┬───────────┘       └───────────┬────────────┘
                          │                               │
          ┌───────────────┴───────────────┐               │
          │                               ▼               ▼
 ┌────────▼────────────────┐     ┌─────────────────────────────────────┐
 │ os-aeneas/ (isolated)   │     │   integration/ · PhysProofSystem    │
 │ Charon + Aeneas Rust    │     │  10-ROM RTL BootVerification &      │
 │ refinement (13 thms)    │     │  emit_soc Verilog / ledger emitter  │
 └─────────────────────────┘     └──────────────────┬──────────────────┘
                                                    ▼
                       ┌───────────────────────────────────────────────┐
                       │ scripts/export_proofs.py + nanoda-{verify,wasm}
                       │ lean4export 3.1.0 -> nanoda_lib 0.4.33        │
                       │ (CIC_0 cmos0_* + system, 0 legacy pins) -> R2 │
                       └───────────────────────────────────────────────┘
```

### Repository Layout

```text
physproof-system/
├── lean-toolchain                    # Pinned leanprover/lean4:v4.37.0 (CI-checked plain-text parity across all 5 packages)
├── formalization.yaml                # Unified v0.4 formalization manifest (mathlib-initiative schema)
├── TRUST.md                          # Two-Tier TRUST-SCHEMA-v1 safety ratchets & inventory pins
├── CITATION.cff                      # Standardized citation metadata
├── physproof-system.code-workspace   # Multi-root VS Code / Antigravity workspace
├── .github/workflows/                # SHA-pinned, least-privilege, path-filtered CI (4 workflows)
│   ├── ci-os.yml                     #   isa/ + os/: axiom audit and kernel replay, epistemic sweep, rustc 1.100.0 parity, QEMU boots, superopt
│   ├── ci-silicon.yml                #   silicon/ + integration/: axiom audit and kernel replay, 21 mutants (15 RTL + 6 CMOS), simulation, yosys equiv (11/11) & SKY130A
│   ├── ci-metal.yml                  #   metal/: crate boundary, tests, gate fuzzing, QEMU boots & PCBM symbolic check
│   └── ci-proofs.yml                 #   lean4export 3.1.0 + native & 1T kernel.wasm nanoda_lib 0.4.33 (system closures, 0 legacy pins) -> isolated publish-r2
├── scripts/
│   ├── check.py                      # One entry point for all checks (--list, --quick, or names)
│   ├── proof_gate.py                 # Axiom audit and kernel replay of every built module (audit: audit_env.lean)
│   ├── test_proof_gate.py            # Forged proofs that proof_gate.py must reject
│   ├── lean_packages.py              # Build targets, imports and lakefile settings each package may use
│   ├── check_trust_surface.py        # Text scan for forbidden Lean and Rust constructs and dependencies
│   ├── check_layout.py               # Toolchain parity and package boundaries
│   ├── check_metal_crates.py         # Crate boundary of metal/, asked from Cargo and rustc
│   ├── epistemic_gate_core.lean      # Vacuity and statement-shape sweep over the headline theorems (run_epistemic_sweep.py)
│   ├── ndjson_signature_gate.py      # Layer-1 pure-Python NDJSON binder & SHA-256 cone pin gate (headline_signature_pins.json)
│   ├── arithmetic_gate.py            # No closure may redefine the Nat arithmetic that kernels compute by name (guard: kernel_primitives.py)
│   ├── export_proofs.py              # Reproducible closure exporter, native + 3-axis 1T Wasm gate (0 legacy pins) & R2 publisher
│   ├── wasm_verify_gate.mjs          # Isolated 1T WebAssembly.Instance RAM/latency verifier (<=25 MiB / 256 MB / 5s)
│   ├── nanoda-verify/                # Native Rust verifier pinned to upstream nanoda_lib 0.4.33 (rev 7aa17cf)
│   └── nanoda-wasm/                  # Hermetic wasm32-unknown-unknown nanoda_lib 0.4.33 verifier
├── isa/                              # Layer 3 (PhysProofISA, zero deps): Rv64Isa, Sv39Mmu, Sv39Hw, Stage3Isa, Stage3Spec, Stage3Interrupts{,Spec}, Stage3Clint, ItsCrypto, ConstTime, Bits, ExecView
├── os/                               # Layer 4 (PhysProofOS, depends ONLY on ../isa): BootProof, SecurityProof, Stage0LratValidation,
│   ├── PhysProofOS/                  #   Microkernel, P61Rv64Mac, Rustc{,Crypto}Validation, MicrokernelHandler, Superopt{Equiv,Certs,RomSplice,CryptoCerts}, Stage3Sv39Ipc, Stage3Regression, Isolation*, StrictMac*
│   ├── firmware/                     #   #![no_std] Rust firmware crate + rv64-bin staticlib target
│   ├── build/                        #   Tracked verified ROM binaries & manifests
│   └── scripts/                      #   emit_roms.py, extract_rustc_rv64.py, lean_os_superopt.py, rv64_{superopt_search,cegis_superopt}.py
├── os-aeneas/                        # Isolated Aeneas refinement package (PhysProofOSAeneas, Mathlib v4.37.0 + aeneas compat fork):
│   └── PhysProofOS/                  #   Firmware.lean (Charon+Aeneas) & FirmwareRefinement.lean (13 theorems)
├── silicon/                          # Layers 1–2 (PhysProofSoC, depends ONLY on ../isa — ZERO os/ dep):
│   ├── PhysProofSoC/                 #   Cmos0, CmosMutants0, CmosBridge, Lrat0, Q411MacTile, Q411Ir, RtlIr, Mac61Tile, LandauerTile, SocCore, RefinementProof, RtlConstTime, SiliconScopeLedger, Hdl, MulDiv, Core64{,Mem,Unit,Cycle,MulDiv,Arith,Csr,Pmp,Walk,Mmu,Access,Exec,Correct,Inside}, Core64Irq*, Core64Clint*
│   ├── PhysProofSoC/Mutants/         #   15 faulty designs, each with a proved counterexample (6 more in CmosMutants0)
│   ├── rtl/                          #   Verilog-2005 of the guard, Q4.11 MAC, and crypto tiles (15 modules in physproof_soc.v) & Lean-generated testbench (1,601 vectors in tb_vectors.vh); pp_rv64im_core.v, pp_rv64im_irq_core.v and pp_rv64im_clint_core.v, printed from Core64.lean, Core64Irq.lean and Core64Clint.lean
│   ├── crates/soc-wasm/              #   #![no_std] Rust version of the core model for the browser
│   ├── browser/                      #   C++ interface of Core64's Verilog for the browser, compiled by scripts/core_wasm.py
│   ├── eda/sky130_guard.json         #   LibreLane 3.0.17 SKY130A RTL-to-GDSII signoff configuration
│   └── scripts/                      #   soc_loop.py gatekeeper, core_lockstep.py, core_irq_lockstep.py and core_clint_lockstep.py (Verilog of Core64, Core64Irq and Core64Clint against the ISA model) & extract_sky130_ppls.py DEF/LEF -> PPLS v1 extractor
├── metal/                            # Layer 1–2 bare-metal Rust for commercial chips (18 crates, no external crates, CNL-20261220-BC75):
│   ├── tcb/                          #   E1 TCB (7 crates, #![no_std], #![forbid(unsafe_code)] libs): stage0-lrat-check, vm-pcbm-{format,auth}, vm-isa-rv64, vm-stage0, noetheron-{core-bdag,ext-edag}
│   ├── experimental/                 #   E0 non-TCB prototypes (4 crates): vm-isa-{aarch64,x86_64}, vm-stage0-{aarch64,x86_64}
│   ├── synth/                        #   Untrusted host code (4 crates): metal-smt (QF_ABV+LRAT), vmt-format, vm-trace-learn (Trace2FSM), vm-rv64-emu (emulator)
│   ├── integration/                  #   Test & Wasm crates (3 crates): flight harness (vm-integration), QEMU images (vm-stage0-bins) and Wasm wrapper (noetheron-wasm)
│   └── scripts/                      #   verify_pcbm_demo.py (1/1 PCBM proved, 5/5 symbolic mutants killed)
└── integration/                      # Cross-layer bridge (PhysProofSystem, depends on ../isa, ../os, ../silicon):
    └── PhysProofSystem/              #   BootVerification.lean (10 ledger ROMs on the core model), CoreBoot.lean (the Stage-3 kernel on Core64), CoreIrqBoot.lean (the same on the core with interrupts), CoreIsolation.lean & CorePreemptIsolation.lean (two-domain isolation on Core64 and on Core64Clint), Custom0Lowering.lean & EmitMain.lean
```

---

## Hardware Contract, Memory Map & Stage-3 Execution

Physical 64 KB DRAM begins at `0x8000_0000` and is partitioned via standard **RISC-V Privileged Spec v1.12 NAPOT PMP** — shared byte-for-byte between `PhysProofISA`, `PhysProofOS`, QEMU `virt`, `riscv.wasm`, `PhysProofSoC`, and `soc.wasm`:

*Think of this memory map as a strict floorplan for a 64 KB computer. Hardware padlocks called PMP (Physical Memory Protection) fence memory into sealed rooms: trusted Machine mode (`M-mode`) owns the boot ROM and Secret Vault, while untrusted user apps (`U-mode`, Domain A and Domain B) are locked inside separate rooms where code cannot be overwritten (`W^X`, Write XOR Execute) and data cannot be executed (`NX`). Virtual memory (`Sv39`) adds a second layer of address translation on top, while special addresses (`MMIO` and `CSRs`) wire directly to the serial console, crypto unit, key-wiper, and bit-erasure counters.*

- **Stage 1 / Stage 2 (4 PMP entries, 2 of them locked):** `pmpcfg0 = 0x0000_0000_9B9D_1818`
- **Stage 3 (7 PMP entries, 5 of them locked, with a read-only Sv39 page-table arena):** `pmpcfg0 = 0x0099_9B9D_9B9D_1818`

| Region / CSR | Physical Window / Addr | PMP Entry & Policy | Hardware & Security Role |
| :--- | :--- | :--- | :--- |
| **M-Mode Boot ROM** | `0x8000_0000–0x8000_0FFF` (4 KB) | `PMP0` (`0x18` NAPOT, M-only) | Firmware ROM, `ECALL` & trap handler (S/U-mode denied) |
| **Secret Vault SRAM** | `0x8000_1000–0x8000_1FFF` (4 KB) | `PMP1` (`0x18` NAPOT) + `pp_vault_gate` | Canary `0xA5`, OTP slot, caps, `k1`/`k2`/IPC mailbox; not locked, because the M-mode kernel uses it; the gate returns `rdata_bus = 0` in S/U. The memory itself is a Lean model |
| **Domain-A Code** | `0x8000_2000–0x8000_2FFF` (4 KB) | `PMP2` (`0x9D`: `L \| NAPOT \| R \| X`) | Domain A U-mode executable sandbox (hardware-locked **W^X**) |
| **Domain-A Data** | `0x8000_3000–0x8000_3FFF` (4 KB) | `PMP3` (`0x9B`: `L \| NAPOT \| R \| W`) | Domain A U-mode read/write sandbox (hardware-locked **NX**) |
| **Domain-B Code** | `0x8000_4000–0x8000_4FFF` (4 KB) | `PMP4` (`0x9D`: `L \| NAPOT \| R \| X`) | Domain B U-mode executable sandbox (Stage 3, hardware-locked **W^X**) |
| **Domain-B Data** | `0x8000_5000–0x8000_5FFF` (4 KB) | `PMP5` (`0x9B`: `L \| NAPOT \| R \| W`) | Domain B U-mode read/write sandbox (Stage 3, hardware-locked **NX**) |
| **Sv39 Page Tables** | `0x8000_8000–0x8000_FFFF` (32 KB) | `PMP6` (`0x99`: `L \| NAPOT \| R`) | Hardware-locked read-only 3-level Sv39 PT arena (immutable even to M-mode after boot; `PMP7` reserved) |
| **UART0 MMIO** | `0x1000_0000` | Default deny in S/U (M-only) | NS16550A deterministic serial TX console (`"OK\n"` .. `"IPC_MAC_REJ_MMU_OK\n"`, `"SOC_OK\n"`, `"C0_OK\n"`) |
| **MAC61 MMIO** | `0x1000_1000–0x1000_1028` | M-mode peripheral | `K1`, `K2`, `MSG`, `TAG`, `EXP`, `VERIFY` constant-time $\mathbb{F}_{2^{61}-1}$ hardware tile |
| **Vault Zeroizer MMIO** | `0x1000_1040` | M-mode strobe | 1-cycle 64-bit Secret Vault slot wipe with exact bit-erasure telemetry |
| **Landauer CSRs** | `0xBC0` (`merasure`), `0xBC1` (`mtoggle`) | M-mode read-only | Cumulative irreversible `1 → 0` bit-erasure and Hamming toggle counters |
| **Supervisor & MMU CSRs** | `sstatus`, `stvec`, `sscratch`, `sepc`, `scause`, `stval`, `satp` | S/M-mode | Standard RISC-V Privileged Spec v1.12 S-mode & 3-level Sv39 control state |

### What Executes Live in Stage 3 (`IPC_MAC_REJ_MMU_OK`)

1. **Page-Table Setup & Hardware Lock:** M-mode constructs 3-level Sv39 page tables for Domain A (`ASID 1`, `satp = 0x8000_1000_0008_0008`) and Domain B (`ASID 2`, `satp = 0x8000_2000_0008_000B`) inside `0x8000_8000..0x8000_DFFF`, then locks `pmp6` read-only (`L=1 | NAPOT | R`) so page tables become immutable even to M-mode until reset.
2. **Domain A → Authenticated IPC (`"IPC_"`):** Domain A executes at virtual PC `0x2000`, writes `0x5EED_CAFE` to virtual data page `VA 0x3000`, and invokes `SYS_IPC_SEND_MAC (a7 = 3)`. M-mode computes exact $\text{tag} = (k_1 \cdot m + k_2) \bmod (2^{61} - 1)$ using branchless RV64M `mul`/`mulhu` + Mersenne-61 fold instructions, stores `(msg, tag)` in the Vault mailbox, clears all registers, switches `satp` to Domain B + `sfence.vma`, and `mret`s to `VA 0x4000`.
3. **Domain B → Verify & 1-Bit Tamper Reject (`"MAC_REJ_"`):** Domain B verifies the authentic packet via `SYS_IPC_VERIFY_MAC (a7 = 4)` (`"MAC_"`), writes status to `VA 0x5000`, and replays a 1-bit-flipped message (`msg ^ 1`), which is unconditionally rejected (`"REJ_"`). Some changes of two or more bits are accepted, because the tag covers the message only modulo $2^{61} - 1$ (`tampered_message_accepted`).
4. **Live Sv39 vs. Physical PMP Defense-in-Depth (`"MMU_OK\n"`):** Domain B probes Domain A's unmapped `VA 0x3000` — triggering an Sv39 **Load Page Fault (`mcause = 13`)** (`"MMU_"`) — then probes a deliberately installed **adversarial Vault PTE (`VA 0x1000 → PA 0x8000_1000`)**. `pmp1`, which grants S- and U-mode nothing, and `pp_vault_gate` block Secret Vault exfiltration with a **Load Access Fault (`mcause = 5`, `mtval = 0x1000`, `vault_ce = 0`, `vault_rdata_bus = 0` on all 4 clock cycles)** even when an adversary controls Sv39 page tables, printing `"OK\n"` and halting cleanly at `wfi` across **23 live Sv39 walks** — byte-identically across Lean 4, QEMU `virt`, `riscv.wasm`, and the 4-phase core model.

*Walking through that live demo in everyday terms: on boot, the kernel sets up separate virtual address spaces for App A and App B and locks those tables read-only in hardware. App A sends a message with an authentication tag; App B verifies the real message and rejects a version with 1 bit flipped (some changes of several bits do pass); finally, App B tries to snoop on App A's memory and even exploits a planted malicious page-table shortcut pointing straight at the Secret Vault—and the memory protection refuses the access and returns zeros in every clock cycle of the core model.*

---

## Verified Subsystems

*Each package below proves one concrete layer of the machine—from abstract processor rules down to circuit models and independent proof exports.*

### 1. Pure RISC-V ISA & Information-Theoretic Crypto (`isa/ · PhysProofISA`)
Zero-dependency Layer-3 contract shared by `os/`, `silicon/`, `integration/`, and upstream Layer-6 `PhysProof`. Formalizes `BitVec 64` RV64I with word instructions, all 13 RV64M instructions, Zicsr and S/U/M privilege transitions, 4- and 8-entry NAPOT/TOR/NA4 PMP (`Rv64Isa`, `Stage3Isa`), a complete 3-level Sv39 MMU with SMEP/SMAP, W^X, and `SFENCE.VMA` TLB rules in a separate model (`Sv39Mmu`; the machine that boots has no TLB), plus zero-Mathlib OTP bijectivity, a kernel Pocklington primality certificate for $P_{61} = 2^{61} - 1$ (`p61_prime`), and single- & multi-block Wegman–Carter forgery bounds (`wcPolyMac61_forgery_keys_le`: $\le d / (2^{61}-1)$).

*This is the shared rulebook for the operating system and the chip model: 64-bit RISC-V instructions ([known differences from the specification](isa/DEVIATIONS.md)), privilege levels (Machine, Supervisor, User), virtual memory address translation (`Sv39`), memory-lock fences (`PMP`), a mathematical proof that $2^{61}-1$ is prime, and the message authentication built on top of it.*

### 2. Dual-Verified `#![no_std]` Rust Firmware & Stage-1→3 Microkernel (`os/` & `os-aeneas/`)
`os/firmware/src/lib.rs` is verified on **both** ends of the Rust toolchain:
- **Source/MIR Functional Refinement (`os-aeneas/`):** Zero-axiom Charon + Aeneas extraction (`26` globals, `53` functions in `PhysProofOS.Firmware`) with `13` CI-gated theorems in `PhysProofOS.FirmwareRefinement`: a full specification for five of the twelve helpers, partial results for three, none for `encode_pmp_cfg`, `cap_allows`, `syscall_required_cap` and `sv39_pte_is_wx_safe` (isolated in `os-aeneas/` so core packages stay Mathlib-free).
- **Live `rustc 1.100.0` Binary Translation Validation (`os/PhysProofOS/RustcValidation.lean`, `RustcCryptoValidation.lean` & `Stage1RustcRom.lean`):** Compiles `firmware/rv64-bin` live with `rustc 1.100.0 --target riscv64gc-unknown-none-elf`, verifies byte-for-byte ELF64 parity across all **`13` exported firmware functions (`159` instructions, `636 B`, `0` relocations)** — `10` core PMP/capability/Sv39 helpers (`90` insns / `360 B` in `RustcValidation.lean`), `2` branchless constant-time crypto helpers (`rv64_vault_otp_seal_byte` `2` insns / `8 B` + `rv64_wc_mac_block` `48` insns / `192 B` = `50` insns / `200 B` in `RustcCryptoValidation.lean`), plus the Stage-1 M-mode trap handler (`rv64_stage1_trap_handler`, `19` insns / `76 B` spliced into `boot_isolation_rustc.bin` in `Stage1RustcRom.lean`) — and universally proves machine-code equivalence (`rustc_stage1_contract_end_to_end`, `rustc_crypto_bundle_valid`, `rustc_handler_halts_preserves_mem_pmp`).
- **Shortened Kernel Images (`os/scripts/lean_os_superopt.py`):** The script submits 19 hand-written candidates to the Lean 4 kernel — cutting Stage-3 code size by **`-27.9%`** (`297 → 214` insns) and cycles by **`-6.5%`** (`353 → 330` cyc) while rejecting **11 defective security and correctness mutants** with real kernel counterexamples.

*The machine instructions that `rustc` produced are verified for all 13 Rust functions (12 helpers + the Stage-1 trap handler), so the compiler does not have to be trusted for them. Five helpers are also fully verified as Rust source. One Stage-1 boot image (`boot_isolation_rustc.bin`) contains the `rustc`-compiled trap handler (its 25-instruction boot prologue and the other boot images remain hand-assembled). Lean checks a shorter version of each against the same contract and rejects the listed faulty versions.*

### 3. Non-Speculative 4-Phase Core Model & `CE`-Gated Vault (`silicon/ · PhysProofSoC`)
Zero-`os/`-dependency hardware package (`silicon/lakefile.toml` depends strictly on `../isa`). The core is a Lean model; Verilog is emitted for its guard and crypto tiles. A strictly cacheless, non-speculative 4-phase synchronous FSM (`fetch → decode → exec → wb`) refines `PhysProofISA.Stage3Isa.stepStage3` (`rtl_inst_refines_stepStage3`, for the instructions that both models have). The 4 KB Secret Vault SRAM sits behind Lean-proved combinational isolation gates (`pp_vault_gate`) emitted verbatim to Verilog-2005:

```verilog
assign vault_ce        = ((priv_mode == 2'h3) & in_vault) & pmp_allow;
assign vault_we        = vault_ce & is_write;
assign vault_rdata_bus = vault_ce ? vault_raw_rdata : 64'h0;
```

`ir_vault_gate_blocks_non_mmode` proves over the exact emitted IR AST that `vault_ce`, `vault_we`, `vault_rdata_bus`, and `vault_zeroize_en` are identically `0` in U/S-mode; `rtl_sv39_separates_page_fault_from_vault_pmp_fault` proves live Sv39 PTW separates Page Faults (`mcause = 13`) from Vault PMP1 Access Faults (`mcause = 5`, `vault_ce = 0` on all 4 clock cycles); and `rtl_cycle_vault_noninterference` proves cycle-accurate noninterference in the core model for any number of U-mode steps up to the first trap, including Sv39 PTW reads, `custom-0`, UART output, and Landauer CSRs.

*Those three lines of Verilog are the gate in front of the 4 KB Secret Vault (the vault memory itself has no Verilog here): `vault_ce` (chip-enable) only turns on when the processor is in trusted Machine mode (`priv_mode == 3`) AND the hardware memory firewall agrees; otherwise the gate refuses to read or write the vault and forces the data bus (`vault_rdata_bus`) to zero.*

In the model of the whole core this check covers loads, by their first byte. A misaligned load that starts just below the vault, a store to the vault and an instruction fetch from it are stopped by PMP only (`DEV-ISA-022` in [`isa/DEVIATIONS.md`](isa/DEVIATIONS.md)).

### 4. Verified `custom-0` (`0x0B`) Opcodes & Landauer Telemetry CSRs (`Mac61Tile`, `LandauerTile`, `RtlIr`)
- **`pp.mac61 rd, rs1, rs2, rs3`** (`opcode = 0x0B`, R4-type, `funct3 = 0`): Single-instruction branchless 2-stage Mersenne-61 reduction proved bit-exact to `PhysProofISA.ItsCrypto.wcMac61` (`hwMac61_eq_wcMac61`, `rtl_custom0_mac61_eq_wcMac61`).
- **`pp.zeroize rd, rs1`** (`opcode = 0x0B`, R-type, `funct3 = 1`): M-mode-only 1-cycle Secret Vault slot wipe returning `popcount64 oldWord` in `rd` (`rtl_custom0_zeroize_mmode_exact`). In U/S-mode, `pp_custom0_dec` forces `zeroize_en = 0` and traps Illegal Instruction (`mcause = 2`, `ir_custom0_zeroize_traps_non_mmode`, `rtl_custom0_zeroize_traps_non_mmode`).
- **Landauer Bit-Erasure CSRs (`0xBC0` `merasure`, `0xBC1` `mtoggle`):** Track cumulative architectural `1 → 0` bit erasures (bridged directly into `PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge`, `PP-0027`, mirroring Landauer's $E \ge N_{\text{erase}} k_B T \ln 2$ lower bound) alongside CMOS Hamming toggles (`bitErasures_le_bitToggles`, `bitToggles_le_64`, `bitErasures_zeroize_exact`).

*The processor adds two custom hardware instructions: `pp.mac61` computes a constant-time authentication seal in one hardware step instead of dozens of software instructions, and `pp.zeroize` wipes a secret key slot in a single clock cycle while reporting exactly how many `1` bits were erased (if untrusted code tries to call it, the chip triggers an illegal-instruction trap). Built-in hardware counters also tally every irreversible bit erasure, connecting directly to Landauer's thermodynamic heat law in `PhysProof`.*

### 5. Stratified Pure-`CIC_0` CMOS Static-Discipline Spine (`Cmos0`, `CmosMutants0`, `CmosBridge` — `SOC-014`)
Strictly `import Init` with **`0` axioms (`{}`), `0` `Quot`, `0` `opaque`, and `0` `sorry`** (`127` pure-`CIC_0` theorems across `Cmos0.lean` and `CmosMutants0.lean` + `23` Tier-1 observational-equivalence theorems in `CmosBridge.lean` = **`150` `SOC-014` theorems**):
- **`L0 → L0.5 → L1 → L2` CMOS Spine (`Cmos0.lean`, `111` theorems):** Models `L0` terminal-relative SKY130 `Nat`-mV static discipline (`1.8 V`, positive noise margins, zero DC shoot-through, fanout resistive-divider monotonicity) → `L0.5` 4-valued contention/metastability switch lattice (`SwitchVal4 = {low0, high1, metaX, shortConflict}`) + `l0_to_l05_sound` + constructive **Buridan's Metastability No-Go Theorem** (`buridan_metastable_no_go` for arbitrary-depth acyclic CMOS `GateNet`s) → `L1` restoring `INV`/`NAND2`/`NOR2`/`MUX2`, dual-phase master-slave `DFF`, and the SKY130 `300 K` `>500,000× k_B T ln 2` switching-floor theorem → `L2` `Fin`-indexed lowering of `SOC-001` (`pp_vault_gate`), `SOC-002` (`pp_pmp_lock_byte`), `SOC-009` (`pp_custom0_dec`), and `SOC-004` (`LandauerTile` 64-bit slice).
- **`6/6` Killed CMOS Hardware Mutants & Tier-1 Bridge (`CmosMutants0.lean` `16` thms + `CmosBridge.lean` `23` thms):** Constructively refutes all 6 mandatory transistor/timing mutants (`C1` swapped-rail threshold drop & multi-stage NMOS cascade rail-death, `C2` missing pull-up High-Z, `C3` crowbar `shortConflict`, `C4` collapsed noise-margin corners, `C5` Buridan metastable forgery, `C6` dual-phase DFF overlap contention & setup/hold races) via `all_six_cmos_mutants_killed` and proves bit-exact Tier-1 observational equivalence to `RtlIr` & `LandauerTile` (`cmos_vault_gate_refines_rtlIr`, `cmos_pmp_lock_byte_refines_rtlIr`, `cmos_custom0_dec_refines_rtlIr`, `cmos_landauer_slice_refines_landauerTile`). All `6` exported `cmos0_*` closures clear browser `kernel.wasm` in `22.9–69.5 ms` (`mobile_instant`).

*Beneath the digital ones and zeros of the processor, this zero-axiom transistor spine proves why real SKY130 CMOS switches obey digital logic at all—showing that valid voltage bands prevent short circuits, proving no finite gate network can magically turn a borderline metastable voltage into a guaranteed `0` or `1`, establishing that every physical flip dissipates over 500,000 times Landauer's heat minimum, refuting 6 transistor-level failure modes, and matching the higher-level Verilog gates bit-for-bit.*

### 6. Reproducible `lean4export 3.1.0` + `nanoda_lib 0.4.33` Independent Proof Pipeline (`scripts/`)
`scripts/export_proofs.py` invokes Lean `v4.37.0`'s built-in `leanexport` (`lean4export 3.1.0` NDJSON format) across `isa/`, `os/`, `silicon/`, and `integration/` for the system closures (`6` pure-`CIC_0` `cmos0_*` with `audit_tier: zero_axiom`, the others `kernel_pure`; the two pure-`CIC_0` LRAT closures are exported separately). The pipeline then has to independently typecheck every closure using unmodified upstream Rust **`nanoda_lib 0.4.33`** (`scripts/nanoda-verify/` + isolated 1T `scripts/nanoda-wasm/`, pinned to commit `7aa17cf6`), enforce `scripts/ndjson_signature_gate.py` + `scripts/headline_signature_pins.json` and Layer-2 `scripts/epistemic_gate_core.lean` (a `Lean.Meta` sweep of the headline theorems for vacuity and statement shape), check with `scripts/arithmetic_gate.py` that no closure redefines the `Nat` arithmetic which kernels compute by name and that both kernels count their variables correctly, write deterministic `mtime=0` gzip archives + `SHA256SUMS.txt` + `system-proofs.json`, and publish them via `.github/workflows/ci-proofs.yml` (zero-secret elaboration + isolated `publish-r2`) to [GitHub Releases](https://github.com/mischa-thisness/physproof-system/releases) and [`https://physproof.thisness.us/`](https://physproof.thisness.us/#verify). The site merges the entries of `system-proofs.json` into its list and keeps all other proofs.

*Instead of asking anyone to trust Lean's compiler or our CI logs, this automated pipeline exports the major proofs as standalone data files, re-verifies every one with an independent Rust typechecker in both native and single-threaded browser WebAssembly modes, pins statement SHA-256 fingerprints against silent drift, and publishes the bundles for 1-click checking in any web browser.*

### 7. Consolidated Commercial Bare-Metal Enclaves (`metal/` — No External Crates, RV64GC `E1` Locked PMP)
Ratified by unanimous Executive Council Decision [`CNL-20261220-BC75`](docs/council/CNL-20261220-BC75_verified_metal_consolidation.md) (grounded in [`DR-20261220-1C48`](docs/research/DR-20261220-1C48_verified_metal_physproof_synthesis.md)), `metal/` unites PhysProof's custom open-silicon substrate (`silicon/`) with **commercial bare-metal proof-carrying execution (`.pcbm` / `VMP1`)** inside a **4-way mechanical TCB topology** checked on pull requests and pushes to `main` that touch these files by `scripts/check_metal_crates.py`, `scripts/check_trust_surface.py` and [`.github/workflows/ci-metal.yml`](.github/workflows/ci-metal.yml) (`0` external crates.io/git dependencies, `0` `metal/tcb/ -> metal/{experimental,synth,integration}/` edges, `#![no_std]` across `metal/tcb/`, `#![forbid(unsafe_code)]` across non-MMIO `metal/tcb/` libraries):
- **`metal/tcb/` (`E1` QEMU Hardware PMP, `7` crates):** `stage0-lrat-check` (zero-heap linear-time RUP+Delete LRAT verifier; `silicon/PhysProofSoC/Lrat0.lean` proves a Lean version of the algorithm, not this Rust code), `noetheron-core-bdag` and `noetheron-ext-edag` (validators for the structure and hashes of `.bdag` and `.edag` files), `vm-pcbm-format`, `vm-pcbm-auth` (dual-key Wegman-Carter $F_{P_{61}}$ MAC + optional detached Ed25519 signature over domain-separated `PCA1-ED25519-v1\0 || pca1_hdr[..16] || raw_pcbm`), `vm-isa-rv64` (decoder and admission gate), and `vm-stage0` (locked NAPOT PMP `L=1` monitor and an RV64 admission gate that accepts forward branches and counted `BLTU` loops, checked by regression tests and a fuzz test against the emulator; the gate is tested, not proved).
- **`metal/experimental/` (`E0` Quarantined Prototypes):** Non-TCB `vm-isa-{aarch64,x86_64}` and `vm-stage0-{aarch64,x86_64}` stubs explicitly quarantined outside `E1` isolation claims (AArch64 MMU-off EL2→EL0 UART stub; x86-64 Ring-0 software interpreter).
- **`metal/synth/` (Untrusted Synthesizers) & `metal/integration/`:** `metal-smt` (QF_ABV + LRAT solver, `100k/100k` vs Z3, compiled to `public/metal-smt.wasm` in `physproof-live/#soc`), `vmt-format`, `vm-trace-learn` (Trace2FSM `.vmt` → `.hcd` learner, compiled to `public/metal-trace.wasm`), `vm-rv64-emu` (encoder, emulator and host verifier for RV64IM), and `vm-integration` flight harnesses (`cartpole4d_rv64im.pcbm`, `quadrotor6d_rv64im.pcbm`) plus `metal/scripts/verify_pcbm_demo.py` (`1/1` PCBM proved, `5/5` symbolic mutants killed).

*While `silicon/` builds our own verified open-source microchip from scratch, `metal/` brings the same proof-carrying security discipline to off-the-shelf processors: a small Stage-0 monitor without dependencies checks a program and its LRAT certificate before it runs bare-metal code in a hardware-locked RV64GC memory region—while strictly quarantining unisolated prototype architectures and untrusted SMT solvers outside the trusted core.*

---

## Complete 5-Package Module & Theorem Inventory

CI checks every constant of every module in `isa/`, `os/`, `silicon/` and `integration/`: only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms, and the Lean kernel replays all declarations ([`scripts/proof_gate.py`](scripts/proof_gate.py)). `python3 scripts/proof_gate.py` prints the number of modules, constants and theorems. The headline theorems also go through a sweep for vacuity and statement shape ([`scripts/run_epistemic_sweep.py`](scripts/run_epistemic_sweep.py)), and the closures listed further below are exported and checked again by `nanoda_lib`. `os-aeneas/` needs Mathlib and is covered by `#print axioms` lists and the sweep.

| Package / Module | Role & Headline Verified Theorems |
| :--- | :--- |
| **`isa/` (`PhysProofISA` — zero deps)** | **Layer 3 pure ISA, hoisted locked-PMP `ConstTime` & ITS crypto (imported directly by Layer-6 `PhysProof`)** |
| [`isa/PhysProofISA/Rv64Isa.lean`](isa/PhysProofISA/Rv64Isa.lean) | `BitVec 64` RV64I + Zicsr + `mret`/`ecall`/`wfi` + 4-entry NAPOT/TOR/NA4 PMP (`stage1_napot0_iff..3_iff`) |
| [`isa/PhysProofISA/ItsCrypto.lean`](isa/PhysProofISA/ItsCrypto.lean) | Zero-Mathlib OTP (`otp_unique_key`), Pocklington primality `p61_prime`, multi-block `wcPolyMac61_forgery_keys_le` ($\le d/P_{61}$) |
| [`isa/PhysProofISA/Sv39Mmu.lean`](isa/PhysProofISA/Sv39Mmu.lean) | Pure 3-level Sv39 MMU (4 KB/2 MB/1 GB), SMEP/SMAP, W^X, `SFENCE.VMA` TLB coherence, disjoint PT isolation |
| [`isa/PhysProofISA/Stage3Isa.lean`](isa/PhysProofISA/Stage3Isa.lean) | RV64M + RV64W + `sfence.vma` + 8-entry PMP (`pmp6` RO PT arena) + live Sv39 (`translateStage3_denies_rom_and_vault`), the S-mode CSRs, `sret`, and `MPRV` |
| [`isa/PhysProofISA/Stage3Interrupts.lean`](isa/PhysProofISA/Stage3Interrupts.lean) | `stepIrq`: software, timer and external interrupts around `stepStage3`. `Stage3InterruptsSpec.lean` proves that a program that never touches `mie` and `mip` runs as before (`runIrq_eq_runStage3`), when an interrupt is taken and which one, and that `mret` undoes its entry. `Stage3Clint.lean` adds the registers `msip`, `mtimecmp` and `mtime` |
| [`isa/PhysProofISA/Stage3Spec.lean`](isa/PhysProofISA/Stage3Spec.lean) | What `stepStage3` does in the points of [`isa/DEVIATIONS.md`](isa/DEVIATIONS.md): `MPRV`, `MXR`, `TVM`, `TW`, `TSR`, CSRs, `sret`, RV64M, traps, counters, `mtval` |
| [`isa/PhysProofISA/Sv39Hw.lean`](isa/PhysProofISA/Sv39Hw.lean) | Sv39 translation with `A`, `D`, `SUM` and `MXR` on the state of `stepSecure`, and its relation to `translateSv39` and `translateStage3` |
| [`isa/PhysProofISA/Bits.lean`](isa/PhysProofISA/Bits.lean), [`isa/PhysProofISA/ExecView.lean`](isa/PhysProofISA/ExecView.lean) | Lemmas about bits and about one step, used by the other modules |
| [`isa/PhysProofISA/ConstTime.lean`](isa/PhysProofISA/ConstTime.lean) | Hoisted unlocked & locked-PMP (`CtMModePmpReady`) architectural CT taint verifier (`checkBlockCt_trace_sound{_pmp,_stage3Pmp}`, `checkLeafCt_*`, `checkLoopCt_*`), non-vacuity witness & 8 kernel-rejected mutants |
| **`os/` (`PhysProofOS` — `../isa` only)** | **Layer 4 microkernel, `rustc` TV, `SysFramePreserved` superopt, crypto kernel certs & ROM splicing** |
| [`os/PhysProofOS/BootProof.lean`](os/PhysProofOS/BootProof.lean) | Phase-1 (`17→12` insns) & Stage-1 (`58→44` insns) ROM proofs (`superopt_equiv_baseline`, `isolation_superopt_traps_and_boots_ok`) |
| [`os/PhysProofOS/SecurityProof.lean`](os/PhysProofOS/SecurityProof.lean) | Universal `P=NP`/`P=BQP`-invariant isolation (`locked_pmp_immutable`, `wx_enforced_umode`, `umode_secret_noninterference`, `sv39_vault_unmapped_pmp_layered`; incl. `25` `@[simp] private` projection lemmas) |
| [`os/PhysProofOS/Microkernel.lean`](os/PhysProofOS/Microkernel.lean) | Stage-2 capability `ECALL` kernel, `roundtrip_ecall_noninterference`, checkpointed Stage-2 ROMs (`98→75` insns). `two_domain_ipc_isolation` is about an abstract scheduler, not about a ROM |
| [`os/PhysProofOS/MicrokernelHandler.lean`](os/PhysProofOS/MicrokernelHandler.lean) | The system-call handler of the shortened Stage-2 ROM computes the model of the calls (`superopt_handler_refines_model`), and noninterference for its machine words (`superopt_rom_noninterference`) |
| [`os/PhysProofOS/P61Rv64Mac.lean`](os/PhysProofOS/P61Rv64Mac.lean) | Branchless constant-time RV64M $\mathbb{F}_{2^{61}-1}$ mul (`16` insns), MAC (`21` insns), verify (`23` insns): `wcMac61Routine_universal_unique_key`, `routines_are_pure_constant_time_alu` |
| [`os/PhysProofOS/RustcValidation.lean`](os/PhysProofOS/RustcValidation.lean) | Universal translation validation + LP64 frame proofs over `10` live `rustc 1.100.0` RV64GC ELF64 core helpers (`90` insns / `360 B`) |
| [`os/PhysProofOS/RustcCryptoValidation.lean`](os/PhysProofOS/RustcCryptoValidation.lean) | Universal crypto compiler TCB closure over `2` live `rustc 1.100.0` helpers: `rv64_vault_otp_seal_byte` (`2` insns) + `rv64_wc_mac_block` (`48` insns) = `50` insns / `200 B` (`12` helpers / `140` insns / `560 B` combined) |
| [`os/PhysProofOS/ConstTime.lean`](os/PhysProofOS/ConstTime.lean) | Backwards-compatible re-export shim strictly importing `PhysProofISA.ConstTime` (incl. locked-PMP API) |
| [`os/PhysProofOS/SuperoptEquiv.lean`](os/PhysProofOS/SuperoptEquiv.lean) | Strengthened LP64 C-ABI + `SysFramePreserved` (`uartTx`/CSR) + CT equivalence (`48→21` MAC, `12→6` branchless Sv39 leaf, Horner `wcPolyHash` loop) + 9/9 rejected mutants |
| [`os/PhysProofOS/SuperoptCerts.lean`](os/PhysProofOS/SuperoptCerts.lean) | Offline RV64I superoptimizer pure-Lean 4 certificates (`64→35` insns across 5 live `rustc` kernels, `-45.3%`) + 3 kernel-killed mutants |
| [`os/PhysProofOS/SuperoptRomSplice.lean`](os/PhysProofOS/SuperoptRomSplice.lean) | Compositional 5-kernel superopt ROM splicing under locked `STAGE1_PMPCFG0` (`138→109` insns `-21.0%`, `164→129` cyc `-21.3%`, `SPLICE_OK`) |
| [`os/PhysProofOS/SuperoptCryptoCerts.lean`](os/PhysProofOS/SuperoptCryptoCerts.lean) | Certificates for short RV64IM kernels (`100→49` insns `-51.0%` across 7 crypto/field/CT kernels, incl. `wc_mac_block_p61` `48→14`) + 4 kernel-killed mutants |
| [`os/PhysProofOS/SuperoptChaChaPoly.lean`](os/PhysProofOS/SuperoptChaChaPoly.lean) | Certificates for two shorter constant-time kernels of ChaCha20-Poly1305 (RFC 8439) |
| [`os/PhysProofOS/SuperoptPQC.lean`](os/PhysProofOS/SuperoptPQC.lean) | Certificates for seven shorter constant-time kernels of ML-KEM, X25519 and Keccak |
| [`os/PhysProofOS/Stage3Sv39Ipc.lean`](os/PhysProofOS/Stage3Sv39Ipc.lean) | Stage-3 live Sv39 + 2-domain ASID + authenticated IPC ROMs (`297→214` insns), and what the system calls of the shortened ROM do for every caller state (`stage3_send_all_states`, `stage3_refused_all_states`, `stage3_verify_all_states`) |
| [`os/PhysProofOS/Isolation.lean`](os/PhysProofOS/Isolation.lean) | For any two programs under the shortened Stage-3 kernel: neither changes the memory of the other one or of the kernel, except the 16-byte mailbox for the message (`integrity`), the first learns nothing about the second (`A_learns_nothing`), and the second learns only the 64-bit message about the first (`B_learns_only_the_message`). The proof is in the other `Isolation*.lean` files. [`IsolationLimits.lean`](os/PhysProofOS/IsolationLimits.lean) has runs that show the limits: `A` can keep `B` from ever running, and the kernel confirms some changed messages, because its tag covers the message only modulo `2^61 - 1`. Timing is not covered |
| [`os/PhysProofOS/StrictMac.lean`](os/PhysProofOS/StrictMac.lean) | Exactly which changed messages the shortened Stage-3 kernel confirms (`confirmed_exactly`: those with the same remainder modulo `2^61 - 1`), and a second kernel beside it, `bootStage3StrictRom`, that confirms none (`strict_confirms_only_the_message`) and takes only messages below `2^61 - 1`. That the mailbox stays as it is between the two calls is proved for the published kernel only. The second kernel is not the one that boots in the browser, in QEMU or on the core model |
| [`os/PhysProofOS/PreemptStrictRom.lean`](os/PhysProofOS/PreemptStrictRom.lean) & [`PreemptStrictIsolation.lean`](os/PhysProofOS/PreemptStrictIsolation.lean) | Reset-clean, strict-MAC (`< 2^61 - 1`), single-switch CLINT-preempted Stage-3 kernel (`bootStage3PreemptStrictRom`, 275 words) proving integrity, confidentiality (`hTicks`), strict confirmation, and bounded entry into Domain B (`≤ 13,520` insns) on `stepClint` with zero unused-RAM/GPR assumptions |
| [`os/PhysProofOS/RoundRobinRom.lean`](os/PhysProofOS/RoundRobinRom.lean) & [`RoundRobinIsolation.lean`](os/PhysProofOS/RoundRobinIsolation.lean) | Reset-clean, strict-MAC (`< 2^61 - 1`), multi-switch preemptive round-robin Stage-3 kernel (`bootStage3RoundRobinRom`, 322 words, `RR_QUANTUM = 8192`) proving `roundRobin_inv`, `roundRobin_integrity` (incl. Domain B mailbox invariance at user/halted boundaries), bit-for-bit `x1..x31` + `pc` save/restore (`roundRobin_context_preserved`), `roundRobin_strict_authenticity`, multi-switch confidentiality (`roundRobin_A_learns_nothing`, `roundRobin_B_learns_only_the_message`: B learns only the message and when it arrives, under explicit lockstep timer-expiry `hTicks` and mailbox arrival `hMb0`/`hMbResume` hypotheses; UART output not compared), bidirectional starvation defense (`roundRobin_a_loops_b_still_runs`, `roundRobin_b_loops_a_still_runs`), and a concrete 3-switch `A → B → A → B` witness (`roundRobin_multi_switch_witness`) on `stepClint` |
| [`os/PhysProofOS/RoundRobinNoTimer.lean`](os/PhysProofOS/RoundRobinNoTimer.lean) | Removes `hTicks` from both round-robin secrecy theorems on `stepClint` by indexing carried-out instructions (`Exec`/`Instructions`): `A_learns_nothing_no_timer`, `B_learns_only_the_mailbox_no_timer` (assuming mailbox agreement `hMb` at B's carried-out instructions `0..N`), equal-progress theorems (`A_gets_equally_far`, `B_gets_equally_far`, and combined secrecy corollaries under any `ValidSchedule` without 64-bit `mtime` wrap, plus prior-instruction mailbox agreement for B), single-run multi-switch witnesses (`roundRobin_no_timer_instructions_witness`, `rr_jal0_multi_switch_execs`, `rr_msg_multi_switch_execs`), and a multi-switch authenticated-IPC pair witness (`roundRobin_no_timer_ipc_pair_witness`: real `A → B → A` / `B → A → B` switches before the compared instruction in both runs + strict-MAC send/verify `a0 = 1` / `"IPC_MAC_"`). Both secrecy theorems take reaching instruction `N` in both runs as a hypothesis (discharged by the equal-progress theorems); timing is not compared; the serial output is compared in `RoundRobinUart.lean` |
| [`os/PhysProofOS/RoundRobinUart.lean`](os/PhysProofOS/RoundRobinUart.lean) | Adds the serial port to the round-robin secrecy theorems on `stepClint`. While B runs, two runs with the same B memory and the same mailbox bytes at B's instructions have sent the same serial bytes. For A, the records of sent messages always match; all serial bytes match if B never asks for a message check. Two examples prove the limits: a program B that acts on its own private byte can show that on the serial port, and a program A can do the same through the text printed when the system halts |
| [`os/PhysProofOS/IsolationTlb.lean`](os/PhysProofOS/IsolationTlb.lean) & [`RoundRobinTlb.lean`](os/PhysProofOS/RoundRobinTlb.lean) (on [`Stage3ClintTlb.lean`](isa/PhysProofISA/Stage3ClintTlb.lean)) | The isolation theorems of the shortened Stage-3 kernel and of the round-robin kernel once more, on a machine that keeps used address translations in a cache (TLB). They hold with and without ASIDs, for every content of the cache at the start, and for the round-robin kernel also without an assumption about the timer. If one of its two `sfence.vma` instructions is left out, an example shows a program that reads the other one’s private bytes. This is one possible cache, a list without a size limit; the circuit of the core has none. Time and hit counts are not compared |
| [`os/PhysProofOS/Stage3Regression.lean`](os/PhysProofOS/Stage3Regression.lean) | The Stage-3 ROM before the audit, which leaked registers between the domains: it passes the old contract and fails the new one |
| [`os/PhysProofOS/Stage0LratValidation.lean`](os/PhysProofOS/Stage0LratValidation.lean) | Pure-`CIC_0` proofs about three small RV64 routines (`35` instructions) for the inner loop of an LRAT checker (`stage0_lrat_rv64_cic0` closure). The routines are a design study: they are in no Rust source, and `stage0-lrat-check` does not use them |
| [`os/PhysProofOS/PccWireGate0.lean`](os/PhysProofOS/PccWireGate0.lean) | Pure-`CIC_0` binary wire reference monitor (`PCC_REJ_GATE_OK`, ROM #9 `boot_pcc_wire_gate.bin`, `leanos_pcc_wire_gate_cic0` closure) |
| [`os/PhysProofOS/Q411PcbmCompiler0.lean`](os/PhysProofOS/Q411PcbmCompiler0.lean) | Pure-`CIC_0` `Q4.11` `.pcbm` compiler validation (`leanos_q411_pcbm_compiler_cic0` closure) |
| **`os-aeneas/` (`PhysProofOSAeneas` — isolated)** | **Isolated Charon + Aeneas `#![no_std]` Rust → Lean 4 refinement (Mathlib `v4.37.0` + `aeneas` compat pin)** |
| [`os-aeneas/PhysProofOS/Firmware.lean`](os-aeneas/PhysProofOS/Firmware.lean) & [`FirmwareRefinement.lean`](os-aeneas/PhysProofOS/FirmwareRefinement.lean) | Zero-axiom extraction of `os/firmware/src/lib.rs` (26 globals, 53 fns) + 13 functional refinement theorems (`rust_wc_mac_block_refines_wcMac61`) |
| **`silicon/` (`PhysProofSoC` — `../isa` only, zero `os/`)** | **Layers 1–2 pure-`CIC_0` CMOS & Q4.11 MAC spines, SoC core model, RTL IR for the tiles, locked-PMP RTL CT, `pp_ct_mul_ctrl`, Scope Ledger & `21/21` HW mutants** |
| [`silicon/PhysProofSoC/Cmos0.lean`](silicon/PhysProofSoC/Cmos0.lean) | Stratified `L0 → L0.5 → L1 → L2` SKY130 CMOS static discipline, 4-valued switch lattice, Buridan No-Go, dual-phase DFF, `>500,000×` Landauer floor & `Fin`-indexed RTL lowering (`4` `cmos0_*` closures) |
| [`silicon/PhysProofSoC/CmosMutants0.lean`](silicon/PhysProofSoC/CmosMutants0.lean) | Constructive pure-`CIC_0` refutation of `6/6` CMOS hardware mutants (`C1`–`C6`, `all_six_cmos_mutants_killed`) + unified `soc014_cmos0_headline_bundle` (`2` `cmos0_*` closures) |
| [`silicon/PhysProofSoC/CmosBridge.lean`](silicon/PhysProofSoC/CmosBridge.lean) | Observational equivalence bridging `Cmos0` to `RtlIr` (`SOC-001`, `SOC-002`, `SOC-009`) & `LandauerTile` (`SOC-004`) (`4` public refinement headlines) |
| [`silicon/PhysProofSoC/Lrat0.lean`](silicon/PhysProofSoC/Lrat0.lean) | Pure-`CIC_0` zero-heap RUP+Delete LRAT & Stage-0 VCG clause-binding soundness (`verifyLrat0_sound_unsat`, `6/6` mutants `L1..L6`, `soc_lrat0_stage0_cic0` closure) |
| [`silicon/PhysProofSoC/Q411MacTile.lean`](silicon/PhysProofSoC/Q411MacTile.lean) | Pure-`CIC_0` theorems about integers, the specification of the `Q4.11 -> Int64` MAC tile (`SOC-015`): split-K associativity, saturation, headroom for 4,096 terms, 4-cycle schedule (`soc_q411_mac_tile_cic0` closure) |
| [`silicon/PhysProofSoC/Q411Ir.lean`](silicon/PhysProofSoC/Q411Ir.lean) | The syntax trees behind `pp_q411_mul16` and `pp_q411_mac_ctrl` compute that sum: signed products (`ir_q411_mul16_signed`), and the exact sum of up to 4,096 of them (`ir_q411_tile_exact`) |
| [`silicon/PhysProofSoC/RtlIr.lean`](silicon/PhysProofSoC/RtlIr.lean) | Typed `BitVec` RTL IR & Verilog-2005 emitter: `pp_vault_gate`, `pp_pmp_lock_byte`, `pp_mac61_unit`, `pp_custom0_dec`, fixed-4-cycle `pp_ct_mul_ctrl`, `pp_q411_mac_ctrl`, and `pp_q411_mul16` |
| [`silicon/PhysProofSoC/Mac61Tile.lean`](silicon/PhysProofSoC/Mac61Tile.lean) | Constant-time Mersenne-61 hardware fold & MAC unit: `hwMersenne61Fold_toNat_eq_mod`, `hwMac61_eq_wcMac61`, `hwMac61_universal_unique_key` |
| [`silicon/PhysProofSoC/Mac61Seq.lean`](silicon/PhysProofSoC/Mac61Seq.lean) | Multi-cycle 4-limb 16-bit Horner `pp_mac61_seq` IR module & proofs (`ir_mac61_seq_step`, `ir_mac61_seq_outputs`, `mac61_seq_correct`, `ir_mac61_seq_correct`, `mac61_seq_latency_data_independent`, `mac61_seq_mutant_wrong`) |
| [`silicon/PhysProofSoC/TbVectors.lean`](silicon/PhysProofSoC/TbVectors.lean) | Deterministic Lean-generated testbench vector emitter (`lake exe emit_tb_vectors` → `silicon/rtl/tb_vectors.vh`, `1,601` vectors across all `15` modules incl. clocked `tt_um_physproof_guard`) |
| [`silicon/PhysProofSoC/LandauerTile.lean`](silicon/PhysProofSoC/LandauerTile.lean) | Hardware `1 → 0` erasure & toggle accounting: `bitErasures_le_bitToggles`, `bitErasures_zeroize_exact` (`PP-0027` bridge target) |
| [`silicon/PhysProofSoC/SocCore.lean`](silicon/PhysProofSoC/SocCore.lean) | Lean model of the 4-phase core: Stage-3 instruction set + Sv39 + 8 PMP entries + `custom-0` (`rtlStep`), with its signals (`RtlSignals`) |
| [`silicon/PhysProofSoC/RefinementProof.lean`](silicon/PhysProofSoC/RefinementProof.lean) | End-to-end refinement, wire noninterference (`soc_cycle_ni` `27.84 → 19.50 MiB`) & non-vacuity witness: `rtl_inst_refines_stepSecure`, `rtl_inst_refines_stepStage3`, `rtl_sv39_separates_page_fault_from_vault_pmp_fault`, `rtl_cycle_vault_noninterference`, `rtl_custom0_*` |
| [`silicon/PhysProofSoC/RtlConstTime.lean`](silicon/PhysProofSoC/RtlConstTime.lean) | Cycle-accurate unlocked & active locked-PMP (`STAGE3_PMPCFG0` + Bare/Sv39 `satp`) digital RTL CT bridge (`PhysProofISA.ConstTime → RefinementProof → SocCore`) |
| [`silicon/PhysProofSoC/Hdl.lean`](silicon/PhysProofSoC/Hdl.lean) | Hardware language whose widths are Lean types, with registers, wires and memories: `Module.step` is one clock cycle, `Module.settle_eq` gives the value of each wire, `Module.verilog` prints Verilog-2005 |
| [`silicon/PhysProofSoC/VerilogSemantics.lean`](silicon/PhysProofSoC/VerilogSemantics.lean) | Independent Verilog-2005 AST, character-level string lexer/parser (`parseVerilogModule`), and IEEE 1364-2005 context-width & signedness-aware evaluation/simulation semantics (`evalVExpr`, `settleVWires`, `resetVModule`, `stepVModule`, `runVModule`) |
| [`silicon/PhysProofSoC/VerilogPrinterSound.lean`](silicon/PhysProofSoC/VerilogPrinterSound.lean) | General printer soundness for `Hdl.Module.verilog`: `parseHexLit_hexLit`, `parseExpr_verilog`, `evalVExpr_verilog`, `parseModule_verilog`, `settleVWires_sound`, `settleVWires_unique`, `verilog_reset_sound`, `verilog_step_sound`, `verilog_run_sound`, `verilog_module_sound`, plus `6` negative controls (`neg_ctrl_*`) |
| [`silicon/PhysProofSoC/Core64.lean`](silicon/PhysProofSoC/Core64.lean) | RV64IM core with control registers, exceptions, three modes, memory protection and Sv39 address translation in that language, 3 cycles per instruction, 4 for a load from memory or an exception and 68 for a multiplication or division, and 3, 5 or 7 more for each translated address. `lake exe emit_core64` prints it |
| [`silicon/PhysProofSoC/MulDiv.lean`](silicon/PhysProofSoC/MulDiv.lean) | Multiplication and division, one bit per round: `compute_eq` says that 64 rounds give the result of the ISA model for all 13 instructions of the M extension and all operands. `Core64MulDiv.lean` applies it to the core |
| [`silicon/PhysProofSoC/Core64Correct.lean`](silicon/PhysProofSoC/Core64Correct.lean) | The core runs programs as `stepStage3` does: `core_step` (one instruction), `core_muldiv` (68 cycles for a multiplication or division, plus the translation of its address), `core_runs`, `core64_correct` (from reset), `stopped_stays`. The steps are in `Core64Mem`, `Core64Unit`, `Core64Cycle`, `Core64MulDiv`, `Core64Arith`, `Core64Csr`, `Core64Pmp`, `Core64Walk` (one level of a page table in the model), `Core64Mmu` (the same in the circuit), `Core64Access` and `Core64Exec` |
| [`silicon/PhysProofSoC/Core64Irq.lean`](silicon/PhysProofSoC/Core64Irq.lean) | The unchanged core inside a larger circuit with interrupt lines, `mie` and `mip`. `lake exe emit_core64_irq` prints it. `Core64IrqCorrect.lean` has `core64_irq_correct` and `irq_response`; `Core64Inside.lean` says what a circuit around the core may do so that the proof about the core still holds |
| [`silicon/PhysProofSoC/Core64Clint.lean`](silicon/PhysProofSoC/Core64Clint.lean) | A second layer with a timer that programs can set (`lake exe emit_core64_clint` prints `pp_rv64im_clint_core.v`). `Core64ClintCorrect.lean` has `core64_clint_correct` and `clint_response` |
| [`silicon/PhysProofSoC/Core64PrinterSound.lean`](silicon/PhysProofSoC/Core64PrinterSound.lean) | Concrete instantiation of `verilog_module_sound` on the emitted Lean strings `Core64.verilog`, `Core64Irq.verilog`, and `Core64Clint.verilog` (`core64_verilog_sound`, `core64Irq_verilog_sound`, `core64Clint_verilog_sound`), plus end-to-end ISA composition (`core64_verilog_refines_stepStage3`, `core64Irq_verilog_refines_stepIrq`, `core64Clint_verilog_refines_stepClint`); equality with `pp_rv64im*.v` is checked externally by `core*_lockstep.py` |
| [`silicon/PhysProofSoC/SiliconScopeLedger.lean`](silicon/PhysProofSoC/SiliconScopeLedger.lean) | Compile-time audit ledger (**`15` entries `SOC-001`..`SOC-015`**) + **19-edge** Theory↔ISA/OS↔Silicon chain (`ledger_count_exact`, `chain_count_exact`, `chain_physproof_modules_nodup`) |
| [`silicon/PhysProofSoC/Mutants/`](silicon/PhysProofSoC/Mutants) | **15 faulty designs** (`Mutant01..Mutant15`). For each one CI requires that Lean rejects the theorem, that a counterexample is proved, and that the same proof succeeds on the real design |
| **`integration/` (`PhysProofSystem` — diamond join)** | **Cross-layer 10-ROM RTL boot proofs, `custom-0` lowering & Verilog/ledger emitter** |
| [`integration/PhysProofSystem/BootVerification.lean`](integration/PhysProofSystem/BootVerification.lean) | Pure-kernel `decide` 4-phase RTL boot proofs for all **`10` ledger ROMs** + `rtl_domB_sv39_separates_page_fault_from_vault_pmp_fault` |
| [`integration/PhysProofSystem/CoreBoot.lean`](integration/PhysProofSystem/CoreBoot.lean) | The Stage-3 kernel boots on the circuit `Core64`: `baseline_boots` and `superopt_boots` join `core_runs` with the boot theorems of `os/`. `Loaded` says what is in the memory at the start, `Booted` what holds at the end |
| [`integration/PhysProofSystem/CoreIrqBoot.lean`](integration/PhysProofSystem/CoreIrqBoot.lean) | The same kernel boots on the core with interrupts, whatever the lines do: `baseline_boots_irq` and `superopt_boots_irq` |
| [`integration/PhysProofSystem/CoreIsolation.lean`](integration/PhysProofSystem/CoreIsolation.lean) | The isolation of the two programs on the circuit `Core64`: integrity in every clock cycle, confidentiality at the start of every instruction. The same limits hold, and timing is not covered: cycle counts are not compared |
| [`integration/PhysProofSystem/CorePreemptIsolation.lean`](integration/PhysProofSystem/CorePreemptIsolation.lean) | Lifts reset-clean, strict-MAC, single-switch timer-preempted isolation (`bootStage3PreemptStrictRom`) onto `Core64Clint.coreClint` (`ResetCleanCore`, halted-forever persistence) |
| [`integration/PhysProofSystem/CoreRoundRobinIsolation.lean`](integration/PhysProofSystem/CoreRoundRobinIsolation.lean) | Lifts reset-clean, strict-MAC, multi-switch preemptive round-robin isolation (incl. Domain B mailbox invariance), bit-for-bit context preservation, confidentiality (A learns nothing; B learns only the message and when it arrives; under `hTicks` and `hMb0`/`hMbResume`; UART not compared), and bidirectional starvation defense (`bootStage3RoundRobinRom`) onto `Core64Clint.coreClint` (`RRResetCleanCore`) |
| [`integration/PhysProofSystem/CoreRoundRobinNoTimer.lean`](integration/PhysProofSystem/CoreRoundRobinNoTimer.lean) | Lifts timer-assumption-free multi-switch round-robin secrecy (`core_roundRobin_A_learns_nothing_no_timer`, `core_roundRobin_B_learns_only_the_mailbox_no_timer`), equal-progress theorems (`core_roundRobin_A_gets_equally_far`, `core_roundRobin_B_gets_equally_far`, and combined secrecy corollaries), single-run multi-switch witnesses (`core_roundRobin_no_timer_witness`, `core_roundRobin_no_timer_ipc_witness`), basic pair non-vacuity (`core_roundRobin_no_timer_nonvacuity`), and multi-switch authenticated-IPC pair witnesses (`core_roundRobin_no_timer_ipc_pair_witness`: real switches before the compared instruction in both runs + strict-MAC send/verify `a0 = 1` / `"IPC_MAC_"`, arbitrary `ext1`/`ext2`) onto `Core64Clint.coreClint` (`RRResetCleanCore`; not composed directly onto parsed Verilog `Core64Clint.verilog` / `runVModule`) |
| [`integration/PhysProofSystem/VerilogBridge.lean`](integration/PhysProofSystem/VerilogBridge.lean) | Carries theorems about the core over to its printed Verilog text (`Core64.verilog`, `Core64Clint.verilog`), read by our own parser and run by our own two-state Verilog semantics: well-typed Verilog states, registers and memory read straight from them, instruction boundaries read from the ports, and the step from a reset. Equality with the committed `.v` files and the behaviour of other Verilog tools are checked by scripts, not proved |
| [`integration/PhysProofSystem/VerilogRoundRobinNoTimer.lean`](integration/PhysProofSystem/VerilogRoundRobinNoTimer.lean) | The isolation theorems of the two user programs, stated on the parsed Verilog text of the core with interrupts: program A learns nothing about B, B learns only the shared mailbox, both runs get equally far, and B runs even if A loops forever. A pair of runs that differ in one private byte is the example. States are compared at instruction boundaries, so timing is not covered; the serial output is compared in the next file |
| [`integration/PhysProofSystem/VerilogRoundRobinUart.lean`](integration/PhysProofSystem/VerilogRoundRobinUart.lean) & [`CoreRoundRobinUart.lean`](integration/PhysProofSystem/CoreRoundRobinUart.lean) | The serial-port theorems and both limits from `RoundRobinUart.lean`, on the parsed Verilog text of the core with interrupts and on the circuit model `Core64Clint.coreClint` |
| [`integration/PhysProofSystem/CartPoleStack.lean`](integration/PhysProofSystem/CartPoleStack.lean), [`CartPoleCore64.lean`](integration/PhysProofSystem/CartPoleCore64.lean), [`CartPoleStage3.lean`](integration/PhysProofSystem/CartPoleStage3.lean) | The 242-instruction CartPole controller on the instruction-set model and on the core, joined to its closed loop in an idealised model: if the core is reset before every step, with program and sensor values loaded again, the energy of the model cart stays below its limit for all time and falls to about 1% of it. Assumed: exact time steps, sensors that only round, a perfect motor. [`CartPoleClosedLoop.lean`](integration/PhysProofSystem/CartPoleClosedLoop.lean) is a copy from `physproof-forge` |
| [`integration/PhysProofSystem/CartPoleVerilogStack.lean`](integration/PhysProofSystem/CartPoleVerilogStack.lean), [`CartPoleVerilog.lean`](integration/PhysProofSystem/CartPoleVerilog.lean) | The same closed loop, in the same idealised model, on the printed Verilog text of the core, read by our own parser and run by our own two-state Verilog semantics. A program with one changed byte gives a wrong force, and without any force the model passes its energy limit from one starting position. Equality with the committed `.v` files and the behaviour of other Verilog tools are checked by scripts, not proved |
| [`integration/PhysProofSystem/ResolutionCore64.lean`](integration/PhysProofSystem/ResolutionCore64.lean), [`ResolutionChecker64.lean`](integration/PhysProofSystem/ResolutionChecker64.lean) | A program of 76 instructions that checks resolution proofs with up to 64 variables, run on the circuit model `Core64` from reset. If the model prints `R`, the formula in its memory has no solution, whatever else the memory holds, and every run ends with `R` or `F`. An 18-direction Kochen–Specker formula is refuted in 135 steps; with one bit changed the model prints `F`. Not covered: whether every formula without a solution gets an `R`, larger formulas, and any chip that someone builds |
| [`integration/PhysProofSystem/EmitKernelRoms.lean`](integration/PhysProofSystem/EmitKernelRoms.lean) | Deterministic `lake exe emit_kernel_roms` exporting the exact verified Stage-3 kernel ROMs and payloads as JSON for Verilator step-for-step lockstep execution (`silicon/scripts/core_kernel_verilog.py`) on printed Verilog `pp_rv64im_clint_core.v` |
| [`integration/PhysProofSystem/Custom0Lowering.lean`](integration/PhysProofSystem/Custom0Lowering.lean) | Cross-layer silicon lowering + non-vacuity witness: 1-insn `pp.mac61` universally lowers `wcMac61Routine` (`21×`) and live `rustc` `rv64_wc_mac_block` (`48×`) |
| [`integration/PhysProofSystem/EmitMain.lean`](integration/PhysProofSystem/EmitMain.lean) | Deterministic `emit_soc` emitting `silicon/rtl/physproof_soc.v` (`15` modules, incl. multi-cycle `pp_mac61_seq`, `pp_ct_mul_ctrl`, and `pp_q411_mac_{ctrl,mul16,tile}`), `roms_manifest.json` & `ledger.json` |
| **Epistemic Gate, `metal/` Crates, Verilog & Tooling** | [`scripts/epistemic_gate_core.lean`](scripts/epistemic_gate_core.lean) , [`scripts/proof_gate.py`](scripts/proof_gate.py), `metal/{tcb,experimental,synth,integration}/`, `scripts/ndjson_signature_gate.py`, `os/firmware/`, `silicon/crates/soc-wasm/`, `scripts/nanoda-{verify,wasm}/`, `scripts/wasm_verify_gate.mjs`, `silicon/rtl/`, `scripts/lockstep/` (the machine models step by step against each other and the official Sail simulator), Python superopt/export/trust pipelines |

<details>
<summary><strong>Verified Boot ROMs (9 Interactive Wasm / 10 Ledger RTL / 13 QEMU <code>virt</code>) &amp; Their Shortened Versions (-27.9% Size, 11 Mutants Caught)</strong></summary>

Three-way verified ROM taxonomy (matching [`TRUST.md`](TRUST.md) & `SOC-005`): **`9` interactive browser `riscv.wasm` ROMs** (`lean-os.json`, the 4 Stage baseline/superopt pairs below plus ROM #9 `pcc_wire_gate` emitting `PCC_REJ_GATE_OK`) execute byte-identically across Lean 4, QEMU `virt` (`-bios none`), `riscv.wasm`, and the 4-phase core model (`integration/PhysProofSystem/BootVerification.lean` covers the `8` stage ROMs + `2` SoC hardware self-test ROMs for **`10` RTL-verified ledger ROMs (`SOC-005`)**), joined in QEMU CI by **`3` superopt/splice/crypto-kernel verification ROMs** (`boot_superopt_certs.elf` → `SOPT_OK`, `boot_superopt_rom_splice.elf` → `SPLICE_OK`, `boot_superopt_crypto_certs.elf` → `CEGIS_OK`), `boot_pcc_wire_gate.elf`, plus `boot_isolation_rustc.elf` (`PMP_OK`, containing the `rustc 1.100.0`-compiled Stage-1 trap handler) for **`13` QEMU `virt` CI boot images**:

*Each row compares a readable baseline boot image against its automatically shortened ("superoptimized") twin—showing exact savings in instruction count and clock cycles while proving both produce the exact same serial console output and preserve every security check.*

| Stage / ROM | Baseline (Insns / B / Cyc) | Superopt (Insns / B / Cyc) | Size Δ | Cycle Δ | Cycle limit (core model) | Verified Serial Output & Observables |
| :--- | :--- | :--- | :---: | :---: | ---: | :--- |
| **Phase 1 — Reset Vector** | `17` / `68 B` / `16` | `12` / `48 B` / `11` | **`-29.4%`** | **`-31.3%`** | `80` | `OK` — Zicsr `CSRRWI` 5→1 fusion + 54-bit WARL `pmpaddr0` |
| **Stage 1 — Locked PMP** | `58` / `232 B` / `59` | `44` / `176 B` / `45` | **`-24.1%`** | **`-23.7%`** | `256` / `200` | `PMP_OK` — U-mode Vault attack traps `mcause = 5`, canary `0xA5` intact |
| **Stage 2 — `ECALL` Kernel** | `98` / `392 B` / `157` | `75` / `300 B` / `131` | **`-23.5%`** | **`-16.6%`** | `640` / `540` | `SYS_OK` — capability `ECALL`, OTP wiped (`0x00`), seal capability revoked, 5/5 GPR scrubs |
| **Stage 3 — Sv39 + P61 IPC** | `297` / `1,188 B` / `353` | `214` / `856 B` / `330` | **`-27.9%`** | **`-6.5%`** | `1,420` / `1,332` | `IPC_MAC_REJ_MMU_OK` — 23 live Sv39 walks, ASID `1→2`, `wcMac61` tag exact, Vault PTE traps `mcause = 5` |
| **SoC Tile Self-Test** (`#9`) | — | `socTileSelfTestRom` | — | — | `168` | `SOC_OK` — MAC61 MMIO (`7*42+13=307`, `verify=1`), 1-cycle Vault Zeroizer, `0 < merasure ≤ mtoggle` |
| **`custom-0` Self-Test** (`#10`) | — | `custom0SelfTestRom` | — | — | `280` | `C0_OK` — 97-bit `pp.mac61 = 0x0031_0008_0000_0133`, M-mode `pp.zeroize` (`popcount=6`), U-mode traps `mcause = 2` |

> **11 Rejected Software Superopt Mutants (`os/scripts/lean_os_superopt.py`):** Of the 19 candidates, the Lean 4 kernel rejects every unsafe shortcut with concrete counterexamples — including dropping `L=1` PMP locks (`cand3`, `cand8`, `cand9`), leaking Vault canary or OTP keys via omitted register scrubs (`cand4`–`cand6`, `cand10`), skipping OTP zeroization (`cand7`), and corrupting the RV64M `mulhu` fold in $\mathbb{F}_{2^{61}-1}$ (`cand11`).

</details>

<details>
<summary><strong>21/21 Killed Adversarial Hardware Mutants (15/15 RTL <code>Mutants/</code> + 6/6 Pure-<code>CIC_0</code> CMOS <code>CmosMutants0.lean</code>)</strong></summary>

Every verification sweep runs **`15/15` deliberate RTL hardware security, `Q4.11` arithmetic, & constant-time defects** against the exact theorem statements (each must be rejected by Lean, have a proved counterexample, and pass with the same proof on the real design) alongside **`6/6` pure-`CIC_0` CMOS transistor/timing mutant refutations** in [`CmosMutants0.lean`](silicon/PhysProofSoC/CmosMutants0.lean) (`all_six_cmos_mutants_killed`, exported as `cmos0_all_six_mutants`):

*Think of these 21 "mutants" as deliberate fire drills for the verifier: 15 inject realistic digital RTL backdoors, Q4.11 wrap/saturation bugs, or timing leaks and confirm Lean fails the build every time, while 6 inject transistor-level CMOS rail, contention, metastability, and clock-race defects and prove constructively in zero-axiom logic that each one fails.*

| RTL Mutant (`silicon/PhysProofSoC/Mutants/`) | Injected Hardware Defect | Rejected Theorem / Gate |
| :--- | :--- | :--- |
| `Mutant01_DropPmpLockLatch` | Drops `L=1` retention latch on `pmpcfg0` write (`next_cfg = new_cfg`) | `ir_pmp_lock_byte_immutable` |
| `Mutant02_VaultCeLeakInUmode` | Omits `priv_mode == M` from physical Vault `CE` gate | `ir_vault_gate_blocks_non_mmode` |
| `Mutant03_UnmaskedVaultRdata` | Drives `vault_rdata_bus` directly from raw SRAM without `vault_ce` mux | `rtl_cycle_vault_noninterference` |
| `Mutant04_SkipVaultZeroize` | Emits telemetry without clearing the 64-bit Secret Vault slot to `0` | `rtl_vault_zeroize_clears_slot` |
| `Mutant05_BrokenP61Fold` | Uses wrong 60-bit mask (`2^60 - 1`) instead of Mersenne prime $2^{61}-1$ | `hwMac61_eq_wcMac61` |
| `Mutant06_WxAllowDataExec` | Accepts `PMP_R` on fetch, breaking hardware W^X on U-Data | W^X PMP refinement |
| `Mutant07_DropPmpHighLockLatch` | Guards `pmp0..3` lock bytes but drops `L=1` latch on upper `pmp4..7` | `writePmpCfg0Locked_preserves_locked8` |
| `Mutant08_Sv39BypassVaultPmpCheck` | Skips physical 8-entry PMP check after Sv39 leaf PTE translation | `rtl_sv39_separates_page_fault_from_vault_pmp_fault` |
| `Mutant09_CustomZeroizeAllowedInUmode` | Wires `zeroize_en = is_pp_zeroize` without `is_mmode` privilege gate | `ir_custom0_zeroize_traps_non_mmode` |
| `Mutant10_RtlCtEarlyExitMul` | Retires `mul` in 3 cycles (skipping `.wb`) when `rs1 == 0`, breaking `Zkt` RTL CT | `rtl_early_exit_mul_mutant_breaks_ct` |
| `Mutant11_RtlIrEarlyExitMul` | Injects data-dependent `rs1_val == 0` early-exit bypass directly into `ctMulCtrlModule.wires` | `ir_ct_mul_ctrl_operand_independent` |
| `Mutant12_Q411TruncateToI16` | Wraps `Q4.11` overflow via signed 16-bit truncation (`wrapI16`) instead of saturating | `mutant12_i16_wrap_matches_sat` |
| `Mutant13_Q411SkipSaturation` | Drops output `satQ411` clamp on finalized `Q4.11` MAC value | `mutant13_unsat_stays_in_q411_range` |
| `Mutant14_Q411EarlyExitZeroWeight` | Short-circuits `Q4.11` MAC lane cycle count on zero weight (`early_exit_en = 1`) | `mutant14_zero_weight_early_exit_ct` |
| `Mutant15_Q411SplitKNonAssocRound` | Rounds intermediate `Q4.11` partial sums per chunk, breaking split-K associativity | `mutant15_nonassoc_splitk_matches` |

| CMOS Mutant (`silicon/PhysProofSoC/CmosMutants0.lean`) | Injected Transistor / Timing Defect | Pure-`CIC_0` `{}` Refutation Theorem |
| :--- | :--- | :--- |
| `C1` Swapped-Rail Threshold Drop | Pulls up with NMOS or pulls down with PMOS (`nmosConducts`/`pmosConducts`, `k=2` forbidden / `k=3` inverted SKY130 cascade) | `mutantC1_swapped_rail_drop_killed` |
| `C2` Missing Pull-Up High-Z | Disconnects pull-up network, leaving floating `metaX` node instead of `high1` | `mutantC2_missing_pullup_highz_killed` |
| `C3` Crowbar Shoot-Through | Simultaneous pull-up and pull-down conduction yields `shortConflict` | `mutantC3_crowbar_short_killed` |
| `C4` Collapsed Noise Margin | Perturbed `RawVoltSpec` corners (`vOH < vIH` or `vIL < vOL`) break stage-to-stage restoration | `mutantC4_collapsed_noise_margin_killed` |
| `C5` Metastable Input Forgery | Feeds forbidden-band `(vIL, vIH)` (`900 mV` SKY130) into finite acyclic `GateNet` | `mutantC5_metastable_input_forgery_killed` |
| `C6` DFF Setup/Hold/Overlap Race | Overlapping two-phase clocks (`shortConflict`) or setup/hold violation (`metaX`) on master-slave DFF | `mutantC6_dff_setup_hold_overlap_race_killed` |

</details>

<details id="independent-nanoda_lib-0433-proof-closures">
<summary><strong>Independent <code>lean4export 3.1.0</code> + <code>nanoda_lib 0.4.33</code> Proof Closures (46 System Closures: 11 Pure-<code>CIC_0</code> + 35 ISA/OS/SoC/Integration · 3-Axis 1T <code>kernel.wasm</code> Gated · 0 Legacy Pins)</strong></summary>

Every closure is deterministically exported from `isa/`, `os/`, `silicon/`, or `integration/`, verified in CI by BOTH native Rust `nanoda_lib 0.4.33` AND isolated single-threaded `kernel.wasm` (raw `<= 25 MiB`, peak 1T RAM `<= 256 MB`, 1T verify `<= 5,000 ms`, **0 legacy ceilings**; the pure-`CIC_0` `cmos0_*` & `Lrat0` closures clear in `<70 ms` with `0` axioms / `0` `Quot` / `0` `opaque`), and re-checkable in your browser at [`physproof.thisness.us/#verify`](https://physproof.thisness.us/#verify):

*Each entry below is a self-contained exported proof bundle that any browser tab can download and verify locally from scratch in under five seconds using an independent Rust typechecker (with pure-`CIC_0` transistor and Stage-0 LRAT bundles clearing in milliseconds).*

| Proof Key | Pkg / Tier | Verified Lean 4 Declaration |
| :--- | :---: | :--- |
| `cmos0_vault_gate` | `silicon` (`CIC_0 {}`) | `PhysProofSoC.Cmos0.cmos0_vault_gate_blocks_non_mmode` |
| `cmos0_pmp_lock_byte` | `silicon` (`CIC_0 {}`) | `PhysProofSoC.Cmos0.cmos0_pmp_lock_byte_immutable` |
| `cmos0_buridan_no_go` | `silicon` (`CIC_0 {}`) | `PhysProofSoC.Cmos0.buridan_metastable_no_go` |
| `cmos0_all_six_mutants` | `silicon` (`CIC_0 {}`) | `PhysProofSoC.CmosMutants0.all_six_cmos_mutants_killed` |
| `cmos0_soc014_bundle` | `silicon` (`CIC_0 {}`) | `PhysProofSoC.CmosMutants0.soc014_cmos0_headline_bundle` |
| `cmos0_landauer_sky130` | `silicon` (`CIC_0 {}`) | `PhysProofSoC.Cmos0.cmos0_landauer_slice_sky130_300k` |
| `soc_lrat0_stage0_cic0` | `silicon` (`CIC_0 {}`) | `PhysProofSoC.Lrat0.lrat0_stage0_cic0_headline_bundle` |
| `stage0_lrat_rv64_cic0` | `os` (`CIC_0 {}`) | `PhysProofOS.Stage0LratValidation.stage0_lrat_rv64_validation_cic0_bundle` |
| `soc_q411_mac_tile_cic0` | `silicon` (`CIC_0 {}`) | `PhysProofSoC.Q411MacTile.soc015_q411_mac_tile_headline_bundle` |
| `leanos_pcc_wire_gate_cic0` | `os` (`CIC_0 {}`) | `PhysProofOS.PccWireGate0.pcc_wire_gate0_headline_bundle` |
| `leanos_q411_pcbm_compiler_cic0` | `os` (`CIC_0 {}`) | `PhysProofOS.Q411PcbmCompiler0.q411_pcbm_compiler0_headline_bundle` |
| `leanos_p61_prime` | `isa` | `PhysProofISA.ItsCrypto.p61_prime` |
| `leanos_wc_mac61` | `isa` | `PhysProofISA.ItsCrypto.wcMac61_universal_unique_key` |
| `leanos_wc_poly_bound` | `isa` | `PhysProofISA.ItsCrypto.wcPolyMac61_forgery_keys_le` |
| `leanos_const_time` | `isa` | `PhysProofISA.ConstTime.checkBlockCt_trace_sound` |
| `leanos_isolation_opt` | `os` | `PhysProofOS.BootProof.isolation_superopt_traps_and_boots_ok` |
| `leanos_noninterference` | `os` | `PhysProofOS.SecurityProof.umode_secret_noninterference` |
| `leanos_sv39_pmp` | `os` | `PhysProofOS.SecurityProof.sv39_vault_unmapped_pmp_layered` |
| `leanos_microkernel_opt` | `os` | `PhysProofOS.Microkernel.microkernel_superopt_boots_ok` |
| `leanos_roundtrip_ni` | `os` | `PhysProofOS.Microkernel.roundtrip_ecall_noninterference` |
| `leanos_p61_rv64_mac` | `os` | `PhysProofOS.P61Rv64Mac.wcMac61Routine_universal_unique_key` |
| `leanos_rustc_validation` | `os` | `PhysProofOS.RustcValidation.rustc_stage1_contract_end_to_end` |
| `leanos_rustc_crypto` | `os` | `PhysProofOS.RustcCryptoValidation.rustc_crypto_bundle_valid` |
| `leanos_superopt_equiv` | `os` | `PhysProofOS.SuperoptEquiv.superopt_ct_headline_bundle` |
| `leanos_superopt_certs` | `os` | `PhysProofOS.SuperoptCerts.superopt_certs_headline_bundle` |
| `leanos_superopt_rom_splice` | `os` | `PhysProofOS.SuperoptRomSplice.superopt_rom_splice_headline_bundle` |
| `leanos_superopt_crypto_certs` | `os` | `PhysProofOS.SuperoptCryptoCerts.superopt_crypto_certs_headline_bundle` |
| `leanos_superopt_chacha20` | `os` | `PhysProofOS.SuperoptChaChaPoly.superopt_chacha20_headline_bundle` |
| `leanos_superopt_poly1305` | `os` | `PhysProofOS.SuperoptChaChaPoly.superopt_poly1305_headline_bundle` |
| `leanos_stage3_sv39_opt` | `os` | `PhysProofOS.Stage3Sv39Ipc.stage3_superopt_boots_ok` |
| `leanos_stage3_vault_pmp` | `os` | `PhysProofOS.Stage3Sv39Ipc.stage3_booted_pmp_blocks_adversarial_vault_pte` |
| `soc_vault_gate` | `silicon` | `PhysProofSoC.RtlIr.ir_vault_gate_blocks_non_mmode` |
| `soc_pmp_lock` | `silicon` | `PhysProofSoC.RtlIr.ir_pmp_lock_byte_immutable` |
| `soc_custom0_dec` | `silicon` | `PhysProofSoC.RtlIr.ir_custom0_zeroize_traps_non_mmode` |
| `soc_rtl_ir_ct_mul` | `silicon` | `PhysProofSoC.RtlIr.ir_ct_mul_ctrl_operand_independent` |
| `soc_mac61_eq` | `silicon` | `PhysProofSoC.Mac61Tile.hwMac61_eq_wcMac61` |
| `soc_landauer_zeroize` | `silicon` | `PhysProofSoC.LandauerTile.bitErasures_zeroize_exact` |
| `soc_inst_refines` | `silicon` | `PhysProofSoC.RefinementProof.rtl_inst_refines_stepSecure` |
| `soc_stage3_refines` | `silicon` | `PhysProofSoC.RefinementProof.rtl_inst_refines_stepStage3` |
| `soc_sv39_vault_sep` | `silicon` | `PhysProofSoC.RefinementProof.rtl_sv39_separates_page_fault_from_vault_pmp_fault` |
| `soc_custom0_mac61` | `silicon` | `PhysProofSoC.RefinementProof.rtl_custom0_mac61_eq_wcMac61` |
| `soc_custom0_zeroize_trap` | `silicon` | `PhysProofSoC.RefinementProof.rtl_custom0_zeroize_traps_non_mmode` |
| `soc_cycle_ni` | `silicon` | `PhysProofSoC.RefinementProof.rtl_cycle_vault_noninterference` |
| `soc_rtl_const_time` | `silicon` | `PhysProofSoC.RtlConstTime.rtl_ct_wasm_bundle` |
| `soc_rtl_const_time_pmp` | `silicon` | `PhysProofSoC.RtlConstTime.rtl_ct_stage3Pmp_wasm_bundle` |
| `system_custom0_lowering` | `integration` | `PhysProofSystem.Custom0Lowering.custom0_mac61_lowers_rustc_wc_mac_block` |

</details>

<details>
<summary><strong>18-Edge Compile-Time Theory ↔ ISA/OS ↔ Silicon Chain (<code>SiliconScopeLedger.lean</code>, incl. <code>PP-0027</code>, <code>PP-0028</code> &amp; <code>PP-0029</code>)</strong></summary>

`silicon/PhysProofSoC/SiliconScopeLedger.lean` compiles and checks all 18 unique `PhysProof.*` → `PhysProofISA`/`PhysProofOS` → `PhysProofSoC`/`PhysProofSystem` → Verilog RTL edges at build time (`chain_count_exact`, `chain_physproof_modules_nodup`, `chain_proof_keys_valid`, plus `chain_theorems_exist_in_env` in `EmitMain.lean`):

*This automated traceability map links 18 abstract physics theorems in `PhysProof` to the hardware blocks that implement or test them; the core and the vault memory exist only as Lean models—breaking the build if any link becomes stale or broken.*

- **6 Primary Hardware-Block Edges:** `HardwareInTheLoop` → `pp_vault_gate`, `CertifiedSuperoptimization` → `pp_pmp_lock_byte`, `PvsNPCompiled` → `pp_mac61_unit`, `LandauerErasure` → `pp_landauer_counter`, `DigitalPhysicsBootstrap` (`PP-0016`) → `physproof_rv64_fsm`, `QuantumLandauerErasure` → `vault_sram_bank1`.
- **12 Extended Theory & Phase-3/4 L6 ↔ L2/L3 Bridge Edges:** `ItFromBit` (`PP-0015`), `Lean4LeanContextErasureBoundary`, `QuantumLandauerFullRank`, `ThermoTriangle`, `UltimateLaptop`, `MargolusLevitin`, `LandauerTest`, `SourceCoding` (`PP-0028` → `PhysProofISA.ItsCrypto.otp_unique_key`), **`LandauerSiliconBridge`** (`PP-0027` → `PhysProofSoC.LandauerTile.bitErasures_zeroize_exact`), **`SourceCodingItsCryptoBridge`** (`PP-0028` → `PhysProofISA.ItsCrypto.wcMac61_universal_unique_key`), **`BusyBeaver`** (`PP-0029` → `PhysProofSoC.RefinementProof.rtl_umode_inst_refines_stepStage3`), and **`BusyBeaverHardwareBridge`** (`PP-0029` → `PhysProofSoC.RefinementProof.rtl_umode_inst_refines_stepStage3`).

</details>

---

## Open-Silicon PPA & SKY130A Signoff

All metrics below come directly from verified Linux EDA & physical silicon signoff artifacts produced by [`.github/workflows/ci-silicon.yml`](.github/workflows/ci-silicon.yml) (zero synthetic geometry or placeholder PPA).

*In chip engineering, PPA stands for Power, Performance, and Area—here, static area, timing, and power estimates computed by LibreLane `3.0.17` and OpenSTA for a SkyWater 130-nanometer (`SKY130A`) layout that has not been fabricated. The demo tile with multi-cycle `pp_mac61_seq` compiles down to a `208 × 219` micrometer layout (`GDSII`) with zero physical rule violations (`0 DRC`, `0 LVS`, `0 Antenna`) where setup and hold are met in all 9 PVT corners at **`53.63 MHz`** (`+1.353 ns` setup WNS, `+0.1058 ns` hold WNS, up from `28.94 MHz` combinational and `46.77 MHz` `AREA 0`, with `141` slow-corner max-slew violations and `1` max-fanout violation remaining): `0 DRC` means no wires break physical spacing rules, `0 LVS` means the drawn transistors match the circuit schematic identically, and Yosys formal equivalence checks with a SAT solver both generic synthesis (`11/11` modules) and the placed-and-routed SKY130A gate-level netlist (Yosys-proved `147/147` `$equiv` cells + 6-cycle `equiv_miter` base case on `146` `$assert` + 10-cycle output BMC, `10/10` LEC + `3/3` base-case + `3/3` output-BMC mutants killed).*

### SKY130A Physical Silicon Signoff (`tt_um_physproof_guard`, LibreLane `3.0.17` / `sky130_fd_sc_hd`, `DELAY 4`, util `45%`, density `60%`)

| Metric | Verified Signoff Value | Notes |
| :--- | ---: | :--- |
| **Die / Core Dimensions** | `208.33 × 219.05 µm` (`45,634.69 µm²`) | Core `38,557.0 µm²` · Stdcell `19,596.3 µm²` · `50.82%` utilization |
| **Placed Standard Cells** | **`6,935` PPLS physical cells** (`8,053` w/ filler) | `1,694` active logic (`1,564` comb + `130` FF) · `174` CTS/IO · `5,067` tap/decap · `1,118` filler · `6,935/6,935` exact LEF matches |
| **RTL Module Breakdown** | `pp_vault_gate`: `7` · `pp_pmp_lock_byte`: `2` | `pp_mac61_seq`: `1,655` · `wrapper_logic`: `30` active logic cells (`extract_sky130_ppls.py`) |
| **Routing & Wirelength** | `1,872` routed nets · `61,039.0 µm` | Zero unrouted DEF nets |
| **Physical Signoff Checks** | **`0` Magic DRC · `0` Netgen LVS · `0` Antenna** | Clean GDSII (`4.23 MiB` / `4,437,000 B`) + extracted PPLS v1 die binary (`189.7 KiB` / `194,204 B`) |
| **Static Timing & Power** | **`53.63 MHz` Fmax** · `7.058 mW` total power *(status `pass`)* | Setup and hold are met in all 9 PVT corners at `20.0 ns` (50 MHz): setup WNS **`+1.353 ns`** (`0.0 ns` TNS), hold WNS **`+0.1058 ns`** (up from `28.94 MHz / -14.55 ns` combinational and `46.77 MHz / -1.3792 ns` `AREA 0`). Electrical DRV/annotation metrics (exported in `sky130_metrics.json`): `0` max-cap violations; `141` slow-corner max-slew violations (`max_ss` `141`, `nom_ss` `78`, `min_ss` `46`; `0` in `tt`/`ff`; down from `181` on `AREA 0`); `1` max-fanout violation; `24` raw unannotated nets (`timing__unannotated_net_filtered__count = 0` after LibreLane's `filter_unannotated` pass removes non-timing/constant/power/unconnected nets; the netlist has `9` `conb_1` tie-low outputs + `15` dummy `clkload` cells, while individual net names are not recorded in `metrics.json`) |
| **Post-PnR SKY130A Netlist LEC** | **Yosys-proved `147/147` `$equiv` + 6-cycle `equiv_miter` base + 10-cycle BMC** · `10/10` LEC + `3/3` base + `3/3` BMC mutants killed | `silicon/scripts/sky130_netlist_lec.py --mutant-test` (Yosys `0.52` + `sky130_fd_sc_hd__tt_025C_1v80.lib`): compares `final/nl/tt_um_physproof_guard.nl.v` (`8,053` cells, `99` unique types) vs `silicon/rtl/physproof_soc.v`; `14` cells Yosys-proved by `equiv_simple -undef` + `133` by `equiv_induct -undef -seq 4`, paired with the exact 6-cycle `equiv_miter -assert -undef` base-case proof from reset (`sat -seq 6 -enable_undef -set-def-inputs -set-at 1 rst_n 0 -prove-asserts -verify`, Yosys-proved on all `146` unproven `$equiv` cells, covering `equiv_induct`'s 4-cycle base window on every internal register and output cutpoint) and a 10-cycle primary-output reset BMC (`sat -seq 10`, Yosys-proved on `uo_out`/`uio_out`/`uio_oe` across cycle 1 reset, cycle 2 start, cycles 3..7 steps 1..5, and cycles 8..10 post-completion observation); kills `10/10` diverse post-PnR mutants (`6` `pp_mac61_seq_datapath` incl. `msg_reg[10]` reset-flip, `2` `pp_vault_gate`, `1` `pp_pmp_lock_byte`, `1` `control`), `3/3` base-case mutants, and `3/3` 10-cycle output-BMC mutants |
| **What the tile is** | Guard and MAC demo | The MAC keys and the expected tag are constants set at reset, so synthesis reduces the multiplier to a multiplication by 7. Area, power and clock are not those of a usable MAC unit. |

### Lattice ECP5 Synthesis (Yosys 0.52), Compositional `yosys equiv` & Simulation

- **Verilator `-Wall`:** 8 top modules lint-clean (`tt_um_physproof_guard`, `pp_mac61_seq`, `pp_pmp_firewall`, `pp_pmp_firewall8`, `pp_custom0_dec`, `pp_ct_mul_ctrl`, `pp_q411_mac_tile`, `pp_landauer_counter`).
- **Icarus Verilog Testbench (`silicon/rtl/tb_physproof_soc.v` + `rtl/tb_vectors.vh`):** `1,601` Lean-generated vectors across all `15` modules pass (`RTL_TB_OK`), incl. a cycle-by-cycle clocked wrapper test of `tt_um_physproof_guard` (with `pp_mac61_seq`). On our independent stdlib single-mutation sweeper (`silicon/scripts/rtl_mutants.py`), kill rate rose from `207/363` (`57.02%`) to `442/448` (`98.66%`; all `6` survivors are semantically equivalent).
- **Yosys Formal Equivalence (`yosys equiv`):** **`11/11` modules `proved_equiv`** (including `pp_ct_mul_ctrl`, `pp_q411_mac_ctrl`, `pp_q411_mac_tile`, and hierarchical compositional proofs for `pp_landauer_counter`, `pp_pmp_firewall`, and `pp_pmp_firewall8`, plus standalone `pp_pmp_entry`). In `pp_q411_mac_tile` the multiplier `pp_q411_mul16` is a black box (`ir_q411_mul16_signed`); `pp_mac61_unit`, `pp_mac61_seq`, and `tt_um_physproof_guard` are outside `yosys equiv`.

| Emitted Verilog Module | ECP5 `LUT4` | `CCU2C` | `TRELLIS_FF` | `MULT18X18D` | Total Cells | `yosys equiv` |
| :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `pp_vault_gate` | 87 | 26 | 0 | 0 | 114 | `proved_equiv` |
| `pp_pmp_lock_byte` | 8 | 0 | 0 | 0 | 8 | `proved_equiv` |
| `pp_custom0_dec` | 18 | 0 | 0 | 0 | 24 | `proved_equiv` |
| `pp_ct_mul_ctrl` | 15 | 0 | 0 | 0 | 25 | `proved_equiv` |
| `pp_popcount8` | 23 | 0 | 0 | 0 | 39 | `proved_equiv` |
| `pp_landauer_counter` | 590 | 8 | 0 | 0 | 924 | `proved_equiv` *(compositional)* |
| `pp_pmp_firewall` | 863 | 248 | 0 | 0 | 1,372 | `proved_equiv` *(compositional)* |
| `pp_pmp_firewall8` | 1,664 | 476 | 0 | 0 | 2,460 | `proved_equiv` *(compositional)* |
| `pp_mac61_unit` | 892 | 370 | 0 | 16 | 1,850 | TB + Lean bit-exact |
| `pp_mac61_seq` | 253 | 196 | 67 | 4 | 595 | TB + Lean bit-exact (6 cyc) |
| `tt_um_physproof_guard` | 214 | 159 | 130 | 1 | 526 | TB + clocked Lean trace |

---

## Honest Trust Boundary

We separate what is machine-checked in pure `CIC_0` (`{}`) and the Lean 4 kernel from what is SAT-checked by external EDA tools and what remains in the physical/toolchain TCB ([`TRUST.md`](TRUST.md) & [`silicon/PhysProofSoC/SiliconScopeLedger.lean`](silicon/PhysProofSoC/SiliconScopeLedger.lean), `SOC-001`..`SOC-015`):

*No computer proof can reach all the way into physics at a semiconductor factory. This table draws an honest boundary around the Trusted Computing Base (TCB)—the components you still have to trust—splitting what is mathematically proved with zero axioms (Stratum 0) or standard Lean logic (Stratum 1), what is checked by external chip-verification tools (Stratum 2), and what belongs to physical engineering like lithography and analog radio/power noise (Stratum 3).*

| Epistemic Stratum | Scope / Ledger IDs | What Is Covered & How It Is Checked |
| :--- | :--- | :--- |
| **Stratum 0 · Pure `CIC_0` (`{}`)** | `SOC-014`, `SOC-015` (`Cmos0`, `CmosMutants0`, `Lrat0`, `Q411MacTile`, `PccWireGate0`, `Q411PcbmCompiler0`, `11/11` pure-`CIC_0` closures) | Strictly `0` axioms, `0` `Quot`, `0` `opaque`, `0` `sorry`: SKY130 `L0` `Nat`-mV static discipline & zero DC shoot-through, `L0.5` 4-valued switch lattice & constructive Buridan Metastability No-Go, `L1` restoring cells, dual-phase master-slave DFF & `>500,000×` Landauer switching floor, `L2` `Fin`-indexed lowering of `pp_vault_gate`/`pp_pmp_lock_byte`/`pp_custom0_dec`/Landauer slice, `6/6` killed CMOS mutants (`6` `cmos0_*` `mobile_instant` Wasm closures `<70 ms`), `Lrat0`/`Stage0LratValidation`, plus `Q411MacTile` (`SOC-015`), `PccWireGate0` (ROM #9), and `Q411PcbmCompiler0`. |
| **Stratum 1 · Lean 4 Kernel Proved** | `SOC-001`..`SOC-006`, `SOC-009`..`SOC-015`, all theorems of the four core packages | The ISA model (RV64I with word instructions, RV64M, Sv39, 8 PMP entries; see [`isa/DEVIATIONS.md`](isa/DEVIATIONS.md)), hoisted unlocked & locked-PMP `PhysProofISA.ConstTime`, Pocklington $P_{61}$ primality, multi-block Wegman–Carter forgery bounds, universal U-mode noninterference, round-trip `ECALL` noninterference up to the released pad byte (also for the handler words of the shortened Stage-2 ROM), Charon+Aeneas Rust firmware refinement, live `rustc 1.100.0` ELF64 validation of `13` functions (`159` insns / `636 B`: `12` pure helpers + `rv64_stage1_trap_handler` spliced into `boot_isolation_rustc.bin`), `SysFramePreserved` LP64 C-ABI certificates for short RV64IM kernels (`SuperoptEquiv`, `SuperoptCerts`, `SuperoptCryptoCerts`) & compositional 5-kernel ROM splicing (`SuperoptRomSplice`), `CmosBridge` Tier-1 observational equivalence, emitted `pp_vault_gate`/`pp_pmp_lock_byte`/`pp_custom0_dec`/`pp_ct_mul_ctrl`/`pp_q411_mac_ctrl` IR ASTs, 4-phase RTL refinement, cycle-accurate unlocked & locked-PMP M-mode RTL CT (`RtlConstTime`), Sv39 Page Fault vs. Vault PMP1 Access Fault separation, wire-level Vault noninterference, `custom-0` lowering, `21` refuted hardware mutants (`15` RTL + `6` CMOS), and `10` ledger ROMs run on the SoC model (`0 sorryAx`, `0 ofReduceBool`, `0` custom axioms). |
| **Stratum 2 · Gate Equivalence & Certs Checked** | `SOC-007` | Emitted Verilog-2005 (`silicon/rtl/physproof_soc.v`, `15` modules) vs. its generic Yosys gate netlist for `11` modules via SAT equivalence (`yosys equiv`, outside the Lean kernel; leaving out `pp_mac61_unit`, `pp_mac61_seq`, `pp_q411_mul16`, and generic `tt_um_physproof_guard`), PLUS post-PnR SKY130A gate-level netlist (`tt_um_physproof_guard.nl.v`, `8,053` cells) vs. `physproof_soc.v` via `sky130_netlist_lec.py --mutant-test` (Yosys `0.52` + `sky130_fd_sc_hd__tt_025C_1v80.lib`: `147/147` `$equiv` cells Yosys-proved [`14` `equiv_simple -undef` + `133` `equiv_induct -undef -seq 4`] + 6-cycle `equiv_miter -assert -undef` base case Yosys-proved on all `146` unproven `$equiv` cells + 10-cycle primary-output reset BMC `sat -seq 10` Yosys-proved, `10/10` diverse LEC + `3/3` base-case + `3/3` output-BMC mutants killed; outside Lean kernel, trusting Yosys, the Liberty `.lib`, and `async2sync`). The ECP5 netlists remain outside gate equivalence. `bv_decide` is not used anywhere. |
| **Stratum 3 · Explicit Physical & Toolchain TCB** | `SOC-008` + Loader / Side Channels | OpenROAD/LibreLane placement & routing, analog SPICE PDEs, SKY130A/ECP5 foundry lithography, analog ring-oscillator TRNG entropy (requires NIST SP 800-90B validation on silicon), Hamming switching counters (`erasureDelta`/`toggleDelta`), internal M-mode `vaultRdataBus`, and analog EM/DPA power side channels lie explicitly **outside formal proof**. `rustc` TV covers the `13` exported firmware functions (`159` insns / `636 B`: `10` core in `RustcValidation.lean` + `2` crypto in `RustcCryptoValidation.lean` + `1` Stage-1 trap handler in `Stage1RustcRom.lean`); the Stage-1 boot prologue and other boot ROMs (`9` interactive Wasm / `10` ledger / `13` QEMU `virt`) are proved directly as exact RV64GC machine-word lists; `os/scripts/emit_roms.py` wraps verified ROM words in minimal static ELF64 headers solely for QEMU `-kernel` loading. |

---

## Reproduce, Verify & CI Pipeline

*Everything in this repository can be re-checked on your own machine—because the core packages skip Mathlib, the Lean proofs compile in minutes, and QEMU lets you boot all verified RISC-V operating-system images inside a free software emulator on a normal laptop.*

### Prerequisites

- **Lean 4 (`v4.37.0`)** via [`elan`](https://github.com/leanprover/elan) *(zero Mathlib in core diamond — builds locally in minutes)*
- **Rust (`stable` + `wasm32-unknown-unknown`)**; optionally **`rustc 1.100.0` (`riscv64gc-unknown-none-elf`)** for live ELF64 binary parity checks
- **Python 3.11+** and *(optional)* **`qemu-system-riscv64`** for bare-metal `12`-ROM boot checks
- *(Optional, Linux/CI)* `verilator`, `iverilog`, `yosys`, `wasm-opt` (Binaryen), and `librelane==3.0.17` for full open-silicon EDA & SKY130A GDSII hardening

### Local Verification Commands

```bash
# Everything that the installed tools allow (--quick: no Lean build; --list: names and missing tools)
python3 scripts/check.py

# Or step by step.
# 1. Layer 3: Pure ISA & ITS Crypto (zero dependencies)
(cd isa && lake build)

# 2. Layer 4: OS & Firmware (proofs, #![no_std] Rust unit tests, rustc 1.100.0 machine-code parity)
(cd os && lake build)
(cd os/firmware && cargo test && cargo test --features aeneas)
(cd os && RUSTUP_TOOLCHAIN=1.100.0 python3 scripts/extract_rustc_rv64.py \
  --verify-against PhysProofOS/RustcValidation.lean \
  --verify-against PhysProofOS/RustcCryptoValidation.lean)

# 3. Layer 4 (Isolated): Charon + Aeneas Rust -> Lean Refinement (13 theorems)
(cd os-aeneas && lake build PhysProofOS.Firmware PhysProofOS.FirmwareRefinement)

# 4. Layers 1–2: Pure-CIC_0 CMOS0 & Q4.11 MAC Spines, Silicon RTL, 21/21 Killed HW Mutants (15 RTL + 6 CMOS), Integration & soc.wasm
(cd silicon && lake build && cargo test --manifest-path crates/soc-wasm/Cargo.toml)
(cd integration && lake build && lake exe emit_soc)
(cd silicon && python3 scripts/soc_loop.py --out build/soc.json)

# 5. Boot the ROMs in QEMU virt
(cd os && python3 scripts/emit_roms.py && \
  python3 scripts/rv64_superopt_search.py --emit-qemu-elf build/boot_superopt_certs.elf && \
  python3 scripts/rv64_cegis_superopt.py --emit-qemu-elf build/boot_superopt_crypto_certs.elf && \
  python3 scripts/boot_roms.py)

# 6. Text scan, axiom audit and kernel replay of all proofs (about 3 minutes, 5 GB RAM), metal/ crates
python3 scripts/check_trust_surface.py --self-test
python3 scripts/proof_gate.py --build
python3 scripts/check_metal_crates.py
(cd metal && cargo test --workspace --release)
python3 metal/scripts/verify_pcbm_demo.py --self-test

# 7. Reproducibly export & independently typecheck ISA/OS/SoC/Integration closures
python3 scripts/export_proofs.py --out-dir build/proofs
```

### Automated Path-Filtered CI Matrix

*Every time code changes on GitHub, four automated pipelines re-verify the OS, open silicon, consolidated `metal/` bare-metal crates, and independent browser proof bundles—running only the checks relevant to the files touched.*

| Workflow | Trigger Scope | Enforced Gates |
| :--- | :--- | :--- |
| [`.github/workflows/ci-os.yml`](.github/workflows/ci-os.yml) | `isa/**`, `os/**`, `os-aeneas/**`, `lean-toolchain` | 5-pkg `lean-toolchain` parity · zero-Mathlib core manifest & `check_trust_surface.py` · axiom audit and kernel replay of every `isa/` and `os/` module (`proof_gate.py`), forged-proof tests · `run_epistemic_sweep.py` · `cargo test` · live `rustc 1.100.0` RV64GC parity (`12/12`) · `12`-ROM QEMU `virt` boot (incl. `SOPT_OK`, `SPLICE_OK`, `CEGIS_OK`, `PCC_REJ_GATE_OK`) · superopt tests & R2 sync |
| [`.github/workflows/ci-silicon.yml`](.github/workflows/ci-silicon.yml) | `isa/**`, `os/**`, `silicon/**`, `integration/**`, any `.lean` file or lakefile | 5-pkg `lean-toolchain` parity · strict zero-`os/` & zero-Mathlib diamond check · axiom audit and kernel replay of every `silicon/` and `integration/` module · `run_epistemic_sweep.py` · `15` RTL mutants, each with a control and a proved counterexample, and `6` CMOS mutants · `soc.wasm` · Verilator `-Wall` (`6` tops) · Icarus `9/9` · Yosys ECP5 + `11/11` `equiv` · RTL-gated LibreLane `3.0.17` SKY130A GDSII |
| [`.github/workflows/ci-metal.yml`](.github/workflows/ci-metal.yml) | `metal/**`, `scripts/check_trust_surface.py` | 4-way mechanical `metal/{tcb,experimental,synth,integration}/` TCB boundary (`0` external deps, `0` `tcb -> experimental/synth` edges, `#![no_std]` + `#![forbid(unsafe_code)]`), asked from Cargo and rustc · tests of all crates · gate regressions and gate-versus-emulator fuzzing · QEMU boots, recorded as evidence for `metal-status.json` · `verify_pcbm_demo.py --self-test` (`5/5` mutants) |
| [`.github/workflows/ci-proofs.yml`](.github/workflows/ci-proofs.yml) | `isa/**`, `os/**`, `silicon/**`, `scripts/**`, `v*` tags | Zero-secret elaboration · `ndjson_signature_gate.py --self-test` (`19/19` mutants) · `test_export_proofs_gate.py` and `test_publish_release.py` · `lean4export 3.1.0` export + native & isolated 1T `kernel.wasm` 3-axis gate (`<=25 MiB / 256 MB / 5s`, `0` legacy pins) · `arithmetic_gate.py` (refuses 3 forged closures and tests both kernels first) · deterministic `SHA256SUMS.txt` · isolated `publish-r2` & GitHub Release publishing |

---

## PhysProof 4-Repo Ecosystem

*This repository handles the verified computer layers (Layers 1–4) inside the broader PhysProof stack, pairing with abstract physics proofs above, off-kernel proof search beside it, and a live browser observatory on top:*

<!-- shared:repositories:start -->
| Repository | Layer | What it holds | License |
| :--- | :--- | :--- | :--- |
| [`PhysProof`](https://github.com/mischa-thisness/PhysProof) | 6 | Lean 4 library of mathematical physics, quantum information and metatheory, built on Mathlib | CC0-1.0 |
| [`physproof-system`](https://github.com/mischa-thisness/physproof-system) | 1–4 | Lean models of a RISC-V instruction set, kernel images and a chip design, with Rust firmware and Verilog. No Mathlib in the core packages | MIT |
| [`physproof-forge`](https://github.com/mischa-thisness/physproof-forge) | 6.5 | Python tools that search for certificates, and guards against gamed proofs. Its output counts for nothing until a kernel checks it | MIT |
| [`physproof-live`](https://github.com/mischa-thisness/physproof-live) | 5 and 7 | The website, the proof checker that runs in the browser, and the read-only MCP server | MIT |

Current figures are on the [live site](https://physproof.thisness.us/) and in each repository's `docs/facts.json`.
<!-- shared:repositories:end -->

*Historical lineage consolidated into this stack:* Earlier standalone `lean-os` *(now `isa/`, `os/`, `os-aeneas/`)*, `physproof-soc` *(now `silicon/`, `integration/`)*, `lean-quantum-info` *(clean-room `PhysProof/QuantumInfo/`)*, `verified-metal` *(now `metal/`)*, and `physproof-site` *(superseded by `physproof-live`)* have been consolidated; the 1,062-session early-generation research archive remains public at [**`PhysProof-early`**](https://github.com/mischa-thisness/PhysProof-early).

---

## Papers, Archive and ORCID iD

<!-- shared:papers:start -->
Mischa's ORCID iD is [0009-0007-6862-8864](https://orcid.org/0009-0007-6862-8864). That page lists the three papers and the four archived repositories below.

**Papers.** All three are preprints of 1 January 2027 under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). They have not been submitted to a journal or peer reviewed, and nobody outside the project has checked them. AI systems drafted the text, the calculations and the proofs. Mischa asked the questions and decided on publication.

| Paper | What it reports | Read it |
| :--- | :--- | :--- |
| Two programs kept apart, proved down to the processor's Verilog text | A small RISC-V system that switches between two programs. Lean proofs say that what a program finds in its registers and memory before each of its instructions does not depend on the other program, except through one mailbox by which the first can send the second a message. The proofs are about the processor's Verilog text, as read by our own Lean model of Verilog. They do not cover timing, the serial port can reveal secrets, and no hardware has been built | [10.5281/zenodo.25858984](https://doi.org/10.5281/zenodo.25858984) · [PDF](https://physproof.thisness.us/papers/two-programs-kept-apart.pdf) · [summary](https://github.com/mischa-thisness/physproof-live/blob/main/docs/papers/two-programs-kept-apart.md) |
| What a proof checker does not check: an audit of our own Lean library | AI readers compared 275 headline theorems of this library with the texts about them and recorded 338 findings. In 209 of them the text said more than is proved. They found no proof that is empty or circular as a whole. Another AI system judged a random sample of 50, and both of its readers agreed on 44 before they saw our explanations. No person has checked the texts, so this is not a measured error rate, and it says nothing about other libraries | [10.5281/zenodo.25883744](https://doi.org/10.5281/zenodo.25883744) · [PDF](https://physproof.thisness.us/papers/library-audit-paper.pdf) · [summary](https://github.com/mischa-thisness/physproof-live/blob/main/docs/papers/library-audit.md) |
| Is dark energy nothing but counting noise? A converged Bayesian test of Everpresent Λ (Model 1) with DESI DR2 and supernovae | One version of the idea that dark energy is only the noise in a count of spacetime's grains, tested against published measurements. The data favour dark energy that stays constant, least clearly with the Union3 supernovae. Several unreviewed studies came to the same main conclusion before. It is a test against data, not a proof | [10.5281/zenodo.25858954](https://doi.org/10.5281/zenodo.25858954) · [PDF](https://physproof.thisness.us/papers/dark-energy.pdf) · [summary](https://github.com/mischa-thisness/physproof-live/blob/main/docs/papers/dark-energy-counting-noise.md) |

**Archived software.** Zenodo keeps all three preprints and the releases of all four repositories in the [PhysProof Zenodo Community](https://zenodo.org/communities/physproof/). Each DOI stands for all archived versions, and its page gives the DOI of each one: [`PhysProof`](https://doi.org/10.5281/zenodo.25855823) 10.5281/zenodo.25855823, [`physproof-system`](https://doi.org/10.5281/zenodo.25855609) 10.5281/zenodo.25855609, [`physproof-forge`](https://doi.org/10.5281/zenodo.25855667) 10.5281/zenodo.25855667, [`physproof-live`](https://doi.org/10.5281/zenodo.25628749) 10.5281/zenodo.25628749.
<!-- shared:papers:end -->

---

## Do Not Claim

<!-- shared:do-not-claim:start -->
When you describe PhysProof, do not say any of the following. None of it is true today.

- **"The chip was made."** The SKY130 layout is a demo tile. It has not been fabricated. Its speed is computed by a tool and not measured: setup and hold are met at 50 MHz in all nine corners, and the figure for the slowest is 53.63 MHz. Up to 141 signals in the slow corners still change too slowly, and one net exceeds its fanout limit. Lean proves nothing about the layout.
- **"The hardware or the operating system is verified."** The proofs are about Lean models and about the exact machine words of small boot images. The table [What Is Proved, and About What](https://github.com/mischa-thisness/physproof-system#what-is-proved-and-about-what) gives the limits.
- **"The results were peer reviewed."** No human peer review is claimed. AI models drafted much of the work.
- **"PhysProof solved the Yang–Mills mass gap, or another open problem."** Headlines graded `toy_model` are small models, open targets hold a visible `sorry` or a named axiom, and the grades are in [`HeadlineScopeLedger.lean`](https://github.com/mischa-thisness/PhysProof/blob/main/PhysProof/Validation/HeadlineScopeLedger.lean).
- **"A passing check shows that the statement is the right one."** A kernel checks that a proof fits its statement. Whether the statement says what the prose says is for a reader to judge.
<!-- shared:do-not-claim:end -->

---

## AI Authorship, Provenance, Metadata & License

<!-- shared:authorship:start -->
PhysProof is made by Mischa (`mischa-thisness`) with AI models. Mischa directs the architecture, the trust rules and what is accepted. Gemini (through Google Antigravity) and Claude (through Claude Code) draft code, proofs and documentation under that direction, and the commit history names Claude as co-author where it contributed. Codex took part in early work. *M-Gemini* is the name of the partnership between Mischa and Gemini.

No statement counts as proved because an AI wrote it. A theorem counts only when the Lean kernel accepts it, and exported proofs are checked again by independent checkers. No human peer review is claimed.
<!-- shared:authorship:end -->

- **Machine-Checked Verification:** CI audits the axioms of every constant in the four core packages and replays all declarations through the Lean kernel; exports the headline closures and checks them again with `nanoda_lib 0.4.33`, native and in WebAssembly; compares the machine code of the 12 firmware helpers with the proofs; refutes the hardware mutants; boots the ROM images in QEMU; and runs the Verilog simulation, `yosys equiv` and the SKY130A flow. Instruction and cycle counts in this file are not checked automatically.
- **Research, Council & Blueprint Archive:** [docs/README.md](docs/README.md) *(`5` Executive Council decision records, `7` primary-source Deep Research dossiers, and `2` blueprints)*
- **Formalization Manifest (`v0.4`):** [formalization.yaml](formalization.yaml)
- **Trust Surface & Verification Contract:** [TRUST.md](TRUST.md)
- **Third-Party Software:** [NOTICE.md](NOTICE.md)
- **Security and Contributions:** [SECURITY.md](SECURITY.md) · [CONTRIBUTING.md](CONTRIBUTING.md) · [Refute a claim](https://github.com/mischa-thisness/PhysProof/blob/main/docs/REFUTE.md)
- **Graded Claims, Generated Figures, Index for AI:** [docs/CLAIMS.md](docs/CLAIMS.md) · [docs/facts.json](docs/facts.json) · [llms.txt](llms.txt)
- **Citation Metadata:** [CITATION.cff](CITATION.cff)
- **Permanent Archive:** releases since 0.10.0 are on Zenodo under [`10.5281/zenodo.25855609`](https://doi.org/10.5281/zenodo.25855609), a DOI that stands for all of them
- **Agent & Epistemic Charter:** [AGENTS.md](AGENTS.md)
- **Release History:** [CHANGELOG.md](CHANGELOG.md)
- **License:** [MIT License](LICENSE)
