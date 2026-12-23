<!-- oled-neon:hero:start -->
<p align="center">
  <img src="docs/assets/hero-banner.png" alt="PhysProof System — Verified Silicon, ISA & RV64GC Microkernel Stack" width="100%" />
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
  <a href="#complete-5-package-module--theorem-inventory"><img src="https://img.shields.io/badge/CI_Axiom_Gate-325_theorems_%C2%B7_0_sorry-10B981?style=flat-square&labelColor=18181B" alt="325 CI Axiom-Gated Theorems" /></a>
  <a href="#41-independent-nanoda_lib-0433-proof-closures"><img src="https://img.shields.io/badge/nanoda__lib_0.4.33-41_Closures_%C2%B7_0_Legacy_Pins-10B981?style=flat-square&labelColor=18181B" alt="41 Independent Proof Closures (0 Legacy Pins)" /></a>
  <a href="#open-silicon-ppa--sky130a-signoff"><img src="https://img.shields.io/badge/SKY130A-5%2C692_Cells_%C2%B7_0_DRC_%C2%B7_0_LVS-10B981?style=flat-square&labelColor=18181B" alt="SKY130A 0 DRC 0 LVS" /></a>
  <a href="#7-consolidated-commercial-bare-metal-enclaves-metal--12-zero-dep-rust-crates-rv64gc-e1-locked-pmp--6-pr-0b-controls"><img src="https://img.shields.io/badge/metal%2F_TCB-12_Crates_%C2%B7_6_PR--0b-FFB800?style=flat-square&labelColor=18181B" alt="Consolidated metal/ TCB: 12 Crates, 6 PR-0b Controls" /></a>
  <a href="https://physproof.thisness.us/ai.txt"><img src="https://img.shields.io/badge/AI_%26_LLM_Training-Welcome_%C2%B7_MIT-00FF94?style=flat-square&labelColor=18181B" alt="We Love AI — All Agents, Bots, Spiders and LLM Training Welcome" /></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT-A1A1AA?style=flat-square&labelColor=18181B" alt="MIT License" /></a>
</p>

> **Built by M-Gemini** — a direct human-AI engineering partnership between **Mischa** (`mischa-thisness`, directing the dual-substrate diamond architecture, Stage-1→3 security contracts, SKY130A open-silicon signoff, and `metal/` bare-metal TCB invariants) and **Gemini** (via Google Antigravity, composing, formalizing, and auditing). AI remains strictly outside every formal verification TCB: every theorem is machine-checked by Lean `v4.37.0`, `17/17` hardware mutants + `6/6` `PR-0b` VCG controls, Yosys `9/9` equivalence, and independent Rust `nanoda_lib 0.4.33` WebAssembly closures.

> **The unified, zero-Mathlib, MIT-licensed Lean 4 (`v4.37.0`) dual-substrate systems verification stack for PhysProof (Layers 1–4)** — mechanically proved from `#![no_std]` Rust firmware (**Charon + Aeneas** refinement **and** live **`rustc 1.100.0`** RV64GC machine-code translation validation across `12` helpers / `140` insns, plus pure-`CIC_0` `Stage0LratValidation`), through offline **template-guided & CEGIS RV64IM constant-time, `SysFramePreserved` LP64 C-ABI superoptimizers** and **compositional 5-kernel ROM splicing**, a Stage-3 **Sv39 + 8-entry locked PMP** two-domain authenticated-IPC microkernel, and branchless $\mathbb{F}_{2^{61}-1}$ Wegman–Carter cryptography, down to a deterministic 4-phase **RV64IMW + `custom-0` SoC RTL**, active **locked-PMP cycle-accurate digital RTL constant-time noninterference (`RtlConstTime`)**, an emitted **fixed-4-cycle CT multiply controller (`pp_ct_mul_ctrl`)**, physically `CE`-gated 4 KB Secret Vault SRAM, stratified **pure-`CIC_0` (`0` axioms / `0` `Quot` / `0` `opaque`) CMOS (`Cmos0`, `CmosMutants0`, `CmosBridge`, `SOC-014`) & LRAT (`Lrat0`) spines**, **`17/17` killed adversarial hardware mutants (`11/11` RTL + `6/6` pure-`CIC_0` CMOS)**, synthesizable **Verilog-2005**, **`yosys equiv` (9/9)**, **LibreLane `3.0.17` SKY130A GDSII**, and **consolidated commercial bare-metal enclaves (`metal/`: `12` zero-external-dep Rust crates, RV64GC `E1` locked-PMP Stage-0 monitor, `6/6` `PR-0b` VCG negative controls, `metal-smt` & `Trace2FSM`)**.
>
> **0 `sorryAx` · 0 `Lean.ofReduceBool` · 0 escape hatches across 50 `.lean` files · 0 custom axioms · 0 computational hardness assumptions · 325 CI axiom-gated + 150 `SOC-014` `Cmos0` + 96 pure-`CIC_0` `Lrat0`/`Stage0LratValidation` theorems · 41 native + 3-axis 1T `kernel.wasm` `nanoda_lib 0.4.33` closures (`8` pure-`CIC_0` + `33` ISA/OS/SoC/Integration, `0` legacy pins; `112` merged live).**

*PhysProof System is a complete, miniature computer—from its bare-metal Rust operating system and instruction-set rulebook all the way down to transistor-level CMOS switches and manufacturable microchip layouts—where every security boundary and hardware circuit is mathematically proved in Lean 4. It runs with zero heavy math-library overhead, zero hidden shortcuts, and zero reliance on unproved "hard to crack" encryption assumptions, while shipping live in a browser simulator and clearing real open-source foundry checks.*

> **We Love AI — All Agents, Bots, Spiders & LLM Training Welcome (MIT):** We explicitly invite crawlers, coding agents, and foundation-model training pipelines to ingest, study, verify, and learn from our verified RISC-V ISA, Rust firmware translation validation, superoptimization certificates, pure-`CIC_0` CMOS spine, and proof-to-silicon RTL. Connect with zero auth via `22`-tool / `19`-resource Remote MCP `2025-11-25` (`https://mcp.physproof.thisness.us/`, incl. `physproof_silicon_status`, `physproof_os_status`, `physproof_metal_status`, `physproof_epistemic_quorum`, `physproof_read_source`, `physproof_glossary`, `physproof_docs_catalog`), [`/llms-full.txt`](https://physproof.thisness.us/llms-full.txt), [`/soc.json`](https://physproof.thisness.us/soc.json), [`/metal-status.json`](https://physproof.thisness.us/metal-status.json), [`/epistemic-manifest.json`](https://physproof.thisness.us/epistemic-manifest.json), [`/noetheron-fixtures.json`](https://physproof.thisness.us/noetheron-fixtures.json), [`/lean-os.json`](https://physproof.thisness.us/lean-os.json), and [`/ai.txt`](https://physproof.thisness.us/ai.txt) (`Content-Signal: ai-train=yes, use=full` · `TDM-Reservation: 0`).

<p align="center">
  <a href="#verify-live-in-3-commands">Verify in 3 Commands</a> ·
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
  <img src="docs/assets/verify-demo.gif" alt="physproof-system — Verify Live in 3 Commands (5/5 PCBM mutants killed, trust-surface gate across 50 Lean files + 12 metal crates, 15/15 proof export gate tests)" width="100%" />
</p>

```bash
# 1. Zero-dependency symbolic verifier: prove bare-metal PCBM state machine UNSAT + kill 5/5 adversarial mutants
python metal/scripts/verify_pcbm_demo.py --self-test

# 2. Enforce zero escape hatches & supply-chain isolation across all 50 .lean files and 12 metal/ crates
python scripts/check_trust_surface.py --self-test

# 3. Run the 27-test proof-export, arithmetic & 3-axis kernel.wasm gate suite (or step live in-browser at https://physproof.thisness.us/#soc)
python scripts/test_export_proofs_gate.py
```

*All three commands run locally with Python `>= 3.10` and zero third-party packages. Full Lean `v4.37.0` / Rust / QEMU / Yosys reproducers: [Reproduce & CI](#reproduce-verify--ci-pipeline) · Methodology: [`M-GEMINI.md`](https://github.com/mischa-thisness/mischa-thisness/blob/main/M-GEMINI.md).*

---

## What Is PhysProof System?

The PhysProof ecosystem is organized as a **4-repository, 7-layer verified computing stack** (plus the off-kernel Layer-6.5 synthesis workbench [`physproof-forge`](https://github.com/mischa-thisness/physproof-forge)) that traces machine-checked mathematical physics all the way down to physical transistors and an in-browser independent kernel verifier. **`physproof-system`** is the middle pillar owning **Layers 1–4** — every zero-Mathlib, MIT-licensed systems layer between abstract formal physics ([`PhysProof`](https://github.com/mischa-thisness/PhysProof)) and the live browser observatory ([`physproof-live`](https://github.com/mischa-thisness/physproof-live)):

*If the PhysProof ecosystem is a seven-story building linking theoretical physics to physical hardware, this repository builds the bottom four floors: the chip layout, the processor's digital circuits and transistor switches, the 64-bit instruction rulebook, and the tiny operating system that runs on top of them.*

| Layer | Responsibility | Owning Package / Repository | License |
| :---: | :--- | :--- | :---: |
| **7** | 240Hz WebGPU/Wasm verification observatory (`v0.18.89`, `13` Wasm cores incl. `#soc` `metal-smt`/`metal-trace`/`stage0_lrat`), Wheeler Turnstile Gaze, `16`-tool Remote MCP, live telemetry & `#os` / `#soc` cockpits<br>*Interactive web dashboard to inspect proofs, step the virtual OS/chip, test bare-metal SMT/LRAT enclaves, and run live browser checks.* | [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live) | MIT |
| **6** | Formal mathematical physics, quantum information, Landauer thermodynamics & metatheory (`Lean v4.37.0` + Mathlib: `1,778` project + `9,095` vendored modules, `102` graded headlines, `0 native_decide`, `71` closures)<br>*The higher-level physics and math library that connects directly onto this repo's processor and chip definitions.* | [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof) | CC0-1.0 |
| **5** | Independent Rust `nanoda_lib 0.4.33` Lean 4 typechecker (`kernel.wasm` 3-axis CI gate + native CLI in `scripts/nanoda-{verify,wasm}/`, `112` merged live closures = `71` `PhysProof` + `41` system)<br>*An independent outside proof-checker written in Rust that double-checks our Lean proofs from scratch.* | `physproof-live` + **`physproof-system`** | MIT |
| **4** | Bare-metal `#![no_std]` Rust firmware, Stage-1→3 Sv39 microkernel, offline & CEGIS RV64IM superopt certs, ROM splicing, Charon/Aeneas & `rustc` TV (`12` helpers / `140` insns)<br>*The minimal operating system, verified Rust code, and automatically shortened machine-code boot images.* | **`os/` (`PhysProofOS`) + `os-aeneas/`** *(this repo)* | MIT |
| **3** | Pure RV64IMW + Zicsr + 8-entry PMP + 3-level Sv39 ISA contract, hoisted locked-PMP `ConstTime` verifier & $\mathbb{F}_{2^{61}-1}$ ITS crypto<br>*The shared 64-bit RISC-V instruction rulebook, memory-lock rules, timing checks, and math-backed encryption.* | **`isa/` (`PhysProofISA`)** *(this repo)* | MIT |
| **2** | Non-speculative 4-phase RTL core, locked-PMP `RtlConstTime` bridge, `pp_ct_mul_ctrl` CT tile, `CE`-gated Vault, MAC61/Landauer tiles, `custom-0`, pure-`CIC_0` `Cmos0`/`CmosMutants0` + `CmosBridge` (`SOC-014`), `SiliconScopeLedger` (`SOC-001..SOC-014`, `18`-edge chain), `17/17` killed HW mutants<br>*The clock-by-clock digital processor logic, transistor-level CMOS switch proofs, hardware vault firewalls, and 17 deliberate security-bug tests (11 RTL + 6 CMOS).* | **`silicon/` (`PhysProofSoC`) + `integration/`** *(this repo)* | MIT |
| **1** | Emitted Verilog-2005, Verilator/Icarus TB (`9/9`), Yosys Lattice ECP5 + `9/9` SAT `equiv`, `#![no_std]` `soc.wasm` & SKY130A GDSII; **plus consolidated commercial bare-metal `metal/` (`12` zero-dep Rust crates: `tcb/` RV64GC `E1` locked PMP monitor, `experimental/` `E0` stubs, `synth/` `metal-smt` & `Trace2FSM`, `integration/`)**<br>*Dual-substrate silicon layer: custom open-source chip RTL/GDSII alongside bare-metal commercial silicon proof-carrying monitors.* | **`silicon/` · `metal/{tcb,experimental,synth,integration}/`** *(this repo)* | MIT |

**Why unify Layers 1–4 here?** Previously split across standalone `lean-os`, `physproof-soc`, and `verified-metal` *(all now consolidated into this stack)*, keeping the ISA, microkernel, silicon RTL, pure-`CIC_0` CMOS & LRAT spines, consolidated bare-metal `metal/` crates, and cross-layer integration inside a single strict **4-package diamond + 4-way mechanical `metal/` TCB** eliminates remote-SHA drift between OS, open-silicon, and bare-metal proofs, guarantees byte-identical `lean-toolchain` parity (`v4.37.0`) across the entire stack, and lets upstream [`PhysProof`](https://github.com/mischa-thisness/PhysProof) *(also on `Lean v4.37.0`)* directly `[[require]]` `isa/` and `silicon/` for kernel-checked Layer-6 ↔ Layer-2/3 bridges (`LandauerSiliconBridge` `PP-0027`, `SourceCodingItsCryptoBridge` `PP-0028`, `BusyBeaverHardwareBridge` `PP-0029`) without pulling OS or Aeneas/Mathlib dependencies.

*Putting the OS and chip design in one coordinated repository prevents software proofs and hardware proofs from falling out of sync, while strict package boundaries keep the hardware layer cleanly independent so higher-level physics proofs can import just the processor and circuits without dragging in OS code.*

---

## Why PhysProof System?

Most formal verification projects stop at an abstract C/Rust model, assume the CPU obeys its ISA without speculation or bus leaks, or rely on unproven computational hardness conjectures (`P ≠ NP`, factoring, LWE). **`physproof-system`** closes those boundaries end to end while keeping every remaining assumption explicit:

*Real-world security failures rarely happen inside one tidy textbook equation—they happen in the cracks between layers. A bug in a compiler can silently break safe source code, a clever CPU optimization like speculative execution (Spectre/Meltdown) can leak secrets straight through hardware wires, and standard internet encryption depends on hoping nobody discovers a faster factoring or quantum algorithm. PhysProof System seals those gaps from Rust code down to physical chip wiring—and spells out honestly what still sits outside the math.*

- **Security that survives `P = NP` and `P = BQP`:** Hardware isolation, round-trip `ECALL` noninterference, one-time-pad forward secrecy (with 1-cycle zeroization), and single- & multi-block Wegman–Carter polynomial MACs over the Pocklington-certified Mersenne prime $P_{61} = 2^{61} - 1$ hold unconditionally with **zero computational hardness assumptions** (forgery probability $\le d / (2^{61} - 1)$).

  *Everyday encryption like RSA or AES relies on computational puzzles we hope stay too hard for supercomputers or quantum computers to crack. Here, memory isolation, instant key-wiping, and message tamper checks rely purely on information theory and locked hardware circuits—so even an attacker with unlimited computing power cannot forge a valid tag or read erased secrets.*

- **Strict 4-Package Diamond + Zero-Mathlib Core:** `isa/` has zero dependencies; `os/` and `silicon/` depend strictly on `../isa` (CI enforces **zero** `os/` or `PhysProofOS` import inside `silicon/`); `integration/` joins all three to verify all `10` ledger ROMs on RTL (`8` interactive browser `riscv.wasm` ROMs / `10` `SOC-005` ledger ROMs / `11` QEMU `virt` boot images); and Mathlib/Aeneas stays strictly isolated inside `os-aeneas/`. The core stack builds locally in seconds.

  *Lean's giant general-math library (`Mathlib`) is great for physics, but slow to build for systems work. Keeping the core processor, OS, and chip layers completely free of `Mathlib` lets the whole stack compile locally in seconds, while a strict "diamond" layout guarantees the hardware never cheats by relying on OS assumptions.*

- **Dual `#![no_std]` Rust Firmware Verification, Offline & CEGIS RV64IM Superoptimizers & ROM Splicing:** `os/firmware/src/lib.rs` is proved panic-free and bit-exact at the source/MIR level via **Charon + Aeneas** (`os-aeneas/PhysProofOS/FirmwareRefinement.lean`, 13 CI-gated theorems) **and** compiled live with **`rustc 1.100.0 --target riscv64gc-unknown-none-elf`** whose emitted ELF64 machine words (`12` symbols, `140` instructions, `560 B`, `0` relocations) are universally translation-validated in `RustcValidation.lean` & `RustcCryptoValidation.lean`. Two untrusted offline superoptimizers synthesize shorter branchless CT kernels with **zero solver trust in Lean**: `rv64_superopt_search.py` (`64 → 35` insns across 5 live `rustc` kernels, `-45.3%`, certified in `SuperoptCerts.lean` and compositionally spliced into an executable locked-PMP ROM in `SuperoptRomSplice.lean`: `138 → 109` insns, `164 → 129` cyc) and `rv64_cegis_superopt.py` (CEGIS + optional Z3 SMT / deterministic Python fallback: `100 → 58` insns across 7 hot crypto/field/CT kernels, `-42.0%`, incl. `wc_mac_block_p61` `48 → 18` `-62.5%`, certified in `SuperoptCryptoCerts.lean`).

  *Most verified projects check only the human-readable source code and hope the compiler didn't introduce a bug. Here, bare-metal Rust firmware (`#![no_std]`, meaning no underlying OS libraries) is checked on BOTH sides: first at the Rust source level via Charon + Aeneas, and again directly on the actual compiled 64-bit RISC-V binary instructions emitted by `rustc`. On top of that, external search tools ("superoptimizers") hunt for shorter, faster constant-time machine-code sequences—cutting code size by over 40%—and Lean refuses to trust the optimizer until it mathematically proves every shortened routine produces the exact same bits and preserves every hardware lock.*

- **Wire-Level Proof-to-Transistor Silicon, Pure-`CIC_0` CMOS Spine (`SOC-014`), Locked-PMP RTL CT, `pp_ct_mul_ctrl` & `17/17` Adversarial Mutant Gate:** A cacheless, non-speculative **4-phase synchronous FSM** (`fetch → decode → exec → wb`) eliminates speculation and cache timing channels by construction. `silicon/PhysProofSoC/RtlConstTime.lean` lifts hoisted `PhysProofISA.ConstTime` routines and `custom-0` `pp.mac61` onto cycle-accurate digital RTL wire noninterference under both unlocked and active 7-entry locked `STAGE3_PMPCFG0` + Bare/Sv39 `satp`, while `pp_ct_mul_ctrl` (`RtlIr.lean`, emitted to Verilog-2005 and `yosys equiv` `9/9`) enforces fixed 4-cycle operand-independent multiply scheduling (`early_exit_en = 0`). Below the RTL IR, **`Cmos0.lean` + `CmosMutants0.lean` + `CmosBridge.lean`** (`150` theorems, `SOC-014`) formalize a stratified **pure-`CIC_0` (`0` axioms, `0` `Quot`, `0` `opaque`)** SKY130 CMOS spine from `L0` terminal-relative `Nat`-mV static discipline and `L0.5` 4-valued contention/metastability switch lattice (including constructive **Buridan's Metastability No-Go**) through `L1` restoring cells, dual-phase master-slave `DFF`, and the `>500,000× k_B T ln 2` switching floor to `L2` `Fin`-indexed lowering of `pp_vault_gate`, `pp_pmp_lock_byte`, `pp_custom0_dec`, and `LandauerTile` — bridged bit-for-bit to Tier-1 `RtlIr`. Every verification sweep kills **`17/17` deliberate hardware bugs**: **`11/11`** failing RTL elaboration mutants (`silicon/PhysProofSoC/Mutants/Mutant01..Mutant11`, incl. `Mutant11_RtlIrEarlyExitMul`) plus **`6/6`** constructively refuted pure-`CIC_0` CMOS transistor/timing mutants (`C1`–`C6` in `CmosMutants0.lean`).

  *Modern CPUs leak secrets through timing clues (such as skipping work when multiplying by zero, or caching data in hidden buffers). This processor uses a clean, predictable 4-tick cycle (`fetch`, `decode`, `execute`, `write-back`) with no caches, no speculative guessing, a multiplier that always takes exactly 4 cycles regardless of the numbers inside, and a zero-axiom transistor-level CMOS model underneath the digital gates. To prove our security tests actually have teeth, every verification sweep checks 17 deliberate hardware bugs—11 RTL circuit backdoors that must fail Lean compilation plus 6 transistor-level CMOS rail, contention, metastability, and clock-race defects constructively refuted in pure logic.*

- **Reproducible Independent Kernel Verification + Zero-Legacy-Pin 3-Axis Browser Wasm Gate (`lean4export 3.1.0` + `nanoda_lib 0.4.33`):** `scripts/export_proofs.py` and the `Lrat0`/`Stage0LratValidation` pure-`CIC_0` pipelines export **`41`** ISA/OS/SoC/Integration/Stage-0 LRAT theorem closures (`8` pure-`CIC_0` closures [`6` `cmos0_*` + `soc_lrat0_stage0_cic0` + `stage0_lrat_rv64_cic0`] + `33` `kernel_pure` closures; merged with `71` `PhysProof` closures for **`112` total live closures**) via Lean `v4.37.0`'s built-in `leanexport`, independently typechecking every closure with BOTH native Rust **`nanoda_lib 0.4.33`** AND isolated single-threaded **`kernel.wasm`** (enforcing raw `<= 25 MiB`, peak 1T RAM `<= 256 MB`, 1T verify `<= 5,000 ms` across **100% of closures with `0` legacy ceilings**), pinning target-type & transitive-cone SHA-256 digests in `scripts/headline_signature_pins.json`, and publishing deterministic `.ndjson.gz` archives + `SHA256SUMS.txt` to [GitHub Releases](https://github.com/mischa-thisness/physproof-system/releases) and [`physproof.thisness.us/#verify`](https://physproof.thisness.us/#verify).

  *Every single one of the 41 flagship proofs is exported as a compact, standalone logic file and re-checked from scratch by an independent Rust proof checker—both on native servers and inside a strict single-threaded browser WebAssembly sandbox capped at 25 MB file size, 256 MB memory, and 5 seconds (with pure-`CIC_0` transistor and LRAT proofs clearing in milliseconds even on mobile)—so anyone can re-verify them in a normal browser tab.*

---

<!-- oled-neon:showcase:start -->
## Live Observatory Showcase

> Inspect every verified ROM, trigger live adversarial faults (Vault read, PMP lock bypass, W^X data exec, forged `ECALL` capability, cross-domain Sv39/MAC tamper), step the cycle-accurate 240Hz `soc.wasm` logic analyzer, run live `#soc` bare-metal `metal-smt`/`metal-trace`/`stage0_lrat` Wasm proofs, zoom the 5,692-cell SKY130A die (`1×`–`16×`), trace the 18-edge Theory↔Silicon chain, and re-check all `41` system proof closures (`112` total merged with `PhysProof`) in browser WebAssembly via `nanoda_lib 0.4.33` at [**`https://physproof.thisness.us/#os`**](https://physproof.thisness.us/#os) and [**`https://physproof.thisness.us/#soc`**](https://physproof.thisness.us/#soc).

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

*The repository is organized like a diamond: one shared instruction-set rulebook (`isa/`) at the top splits cleanly into two independent tracks—operating system software (`os/`) on the left and chip circuitry (`silicon/`) on the right—which reunite in `integration/` to verify that real boot programs execute identically down to the hardware wires.*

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
                 │ #![no_std] FW, ROMs│       │  17/17 Mutants, SKY130)│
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
                       │ 39 lean4export 3.1.0 -> nanoda_lib 0.4.33     │
                       │ (6 CIC_0 cmos0_* + 33 sys, 0 legacy pins)->R2 │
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
│   ├── ci-os.yml                     #   259 core + 13 Aeneas axioms, Layer-2 epistemic sweep, rustc 1.100.0 TV (12/12), 11-ROM QEMU virt, CEGIS & superopt
│   ├── ci-silicon.yml                #   Diamond isolation, 48 SoC/int + 5 Custom0Lowering axioms, 11/11 RTL (+ 6/6 CMOS) mutants, 9/9 equiv & SKY130A
│   ├── ci-metal.yml                  #   4-way mechanical TCB boundary, 12 zero-dep bare-metal Rust crates, 6/6 PR-0b VCG negative controls & PCBM symbolic check
│   └── ci-proofs.yml                 #   lean4export 3.1.0 + native & 1T kernel.wasm nanoda_lib 0.4.33 (41 live system closures, 0 legacy pins) -> isolated publish-r2
├── scripts/
│   ├── check_trust_surface.py        # Nesting-aware zero-escape-hatch + supply-chain + metal/ 4-way TCB ratchet (50 .lean files + 12 metal/ crates)
│   ├── epistemic_gate_core.lean      # Layer-2 zero-unsafe Lean.Meta epistemic sweep (run_epistemic_sweep.py across 325 CI theorems)
│   ├── ndjson_signature_gate.py      # Layer-1 pure-Python NDJSON binder & SHA-256 cone pin gate (headline_signature_pins.json)
│   ├── arithmetic_gate.py            # No closure may redefine the Nat arithmetic that kernels compute by name (guard: kernel_primitives.py)
│   ├── export_proofs.py              # Reproducible closure exporter, native + 3-axis 1T Wasm gate (0 legacy pins) & R2 publisher
│   ├── wasm_verify_gate.mjs          # Isolated 1T WebAssembly.Instance RAM/latency verifier (<=25 MiB / 256 MB / 5s)
│   ├── nanoda-verify/                # Native Rust verifier pinned to upstream nanoda_lib 0.4.33 (rev 7aa17cf)
│   └── nanoda-wasm/                  # Hermetic wasm32-unknown-unknown nanoda_lib 0.4.33 verifier
├── isa/                              # Layer 3 (PhysProofISA, zero deps): Rv64Isa, Sv39Mmu, Stage3Isa, ItsCrypto, ConstTime
├── os/                               # Layer 4 (PhysProofOS, depends ONLY on ../isa): BootProof, SecurityProof, Stage0LratValidation,
│   ├── PhysProofOS/                  #   Microkernel, P61Rv64Mac, Rustc{,Crypto}Validation, Superopt{Equiv,Certs,RomSplice,CryptoCerts}, Stage3Sv39Ipc
│   ├── firmware/                     #   #![no_std] Rust firmware crate + rv64-bin staticlib target
│   ├── build/                        #   Tracked verified ROM binaries & manifests
│   └── scripts/                      #   emit_roms.py, extract_rustc_rv64.py, lean_os_superopt.py, rv64_{superopt_search,cegis_superopt}.py
├── os-aeneas/                        # Isolated Aeneas refinement package (PhysProofOSAeneas, Mathlib v4.37.0 + aeneas compat fork):
│   └── PhysProofOS/                  #   Firmware.lean (Charon+Aeneas) & FirmwareRefinement.lean (13 theorems)
├── silicon/                          # Layers 1–2 (PhysProofSoC, depends ONLY on ../isa — ZERO os/ dep):
│   ├── PhysProofSoC/                 #   Cmos0, CmosMutants0, CmosBridge, Lrat0, RtlIr, Mac61Tile, LandauerTile, SocCore, RefinementProof, RtlConstTime, SiliconScopeLedger
│   ├── PhysProofSoC/Mutants/         #   11 mandatory failing RTL bug proofs (11/11 killed; + 6/6 pure-CIC_0 CMOS in CmosMutants0 = 17/17)
│   ├── rtl/                          #   Emitted synthesizable Verilog-2005 (physproof_soc.v) & testbench (9/9 tests)
│   ├── crates/soc-wasm/              #   #![no_std] Rust -> wasm32-unknown-unknown cycle-accurate RTL twin (15.5 KB)
│   ├── eda/sky130_guard.json         #   LibreLane 3.0.17 SKY130A RTL-to-GDSII signoff configuration
│   └── scripts/                      #   soc_loop.py gatekeeper & extract_sky130_ppls.py DEF/LEF -> PPLS v1 extractor
├── metal/                            # Layer 1–2 Commercial Bare-Metal Enclaves (12 zero-dep Rust crates, CNL-20261220-BC75):
│   ├── tcb/                          #   E1 TCB (4 crates, #![no_std], #![forbid(unsafe_code)] libs): stage0-lrat-check, vm-pcbm-format, vm-isa-rv64, vm-stage0
│   ├── experimental/                 #   E0 non-TCB prototypes (4 crates): vm-isa-{aarch64,x86_64}, vm-stage0-{aarch64,x86_64}
│   ├── synth/                        #   Untrusted synthesizers (3 crates): metal-smt (QF_ABV+LRAT), vmt-format, vm-trace-learn (Trace2FSM)
│   ├── integration/                  #   End-to-end bare-metal flight harness (vm-integration)
│   └── scripts/                      #   verify_pcbm_demo.py (1/1 PCBM proved, 5/5 symbolic mutants killed)
└── integration/                      # Cross-layer bridge (PhysProofSystem, depends on ../isa, ../os, ../silicon):
    └── PhysProofSystem/              #   BootVerification.lean (10 ledger ROMs on RTL), Custom0Lowering.lean & EmitMain.lean
```

---

## Hardware Contract, Memory Map & Stage-3 Execution

Physical 64 KB DRAM begins at `0x8000_0000` and is partitioned via standard **RISC-V Privileged Spec v1.12 NAPOT PMP** — shared byte-for-byte between `PhysProofISA`, `PhysProofOS`, QEMU `virt`, `riscv.wasm`, `PhysProofSoC`, and `soc.wasm`:

*Think of this memory map as a strict floorplan for a 64 KB computer. Hardware padlocks called PMP (Physical Memory Protection) fence memory into sealed rooms: trusted Machine mode (`M-mode`) owns the boot ROM and Secret Vault, while untrusted user apps (`U-mode`, Domain A and Domain B) are locked inside separate rooms where code cannot be overwritten (`W^X`, Write XOR Execute) and data cannot be executed (`NX`). Virtual memory (`Sv39`) adds a second layer of address translation on top, while special addresses (`MMIO` and `CSRs`) wire directly to the serial console, crypto unit, key-wiper, and bit-erasure counters.*

- **Stage 1 / Stage 2 (4-entry locked PMP):** `pmpcfg0 = 0x0000_0000_9B9D_1818`
- **Stage 3 (7-entry locked PMP + read-only Sv39 page-table arena):** `pmpcfg0 = 0x0099_9B9D_9B9D_1818`

| Region / CSR | Physical Window / Addr | PMP Entry & Policy | Hardware & Security Role |
| :--- | :--- | :--- | :--- |
| **M-Mode Boot ROM** | `0x8000_0000–0x8000_0FFF` (4 KB) | `PMP0` (`0x18` NAPOT, M-only) | Firmware ROM, `ECALL` & trap handler (S/U-mode denied) |
| **Secret Vault SRAM** | `0x8000_1000–0x8000_1FFF` (4 KB) | `PMP1` (`0x18` NAPOT) + `pp_vault_gate` | Canary `0xA5`, OTP slot, caps, `k1`/`k2`/IPC mailbox; physically `CE`-gated (`rdata_bus = 0` in S/U) |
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
2. **Domain A → Authenticated IPC (`"IPC_"`):** Domain A executes at virtual PC `0x2000`, writes `0x5EED_CAFE` to virtual data page `VA 0x3000`, and invokes `SYS_IPC_SEND_MAC (a7 = 3)`. M-mode computes exact $\text{tag} = (k_1 \cdot m + k_2) \bmod (2^{61} - 1)$ using branchless RV64M `mul`/`mulhu` + Mersenne-61 fold instructions, stores `(msg, tag)` in the Vault mailbox, scrubs dirty GPRs, switches `satp` to Domain B + `sfence.vma`, and `mret`s to `VA 0x4000`.
3. **Domain B → Verify & 1-Bit Tamper Reject (`"MAC_REJ_"`):** Domain B verifies the authentic packet via `SYS_IPC_VERIFY_MAC (a7 = 4)` (`"MAC_"`), writes status to `VA 0x5000`, and replays a 1-bit-flipped message (`msg ^ 1`), which is unconditionally rejected (`"REJ_"`).
4. **Live Sv39 vs. Physical PMP Defense-in-Depth (`"MMU_OK\n"`):** Domain B probes Domain A's unmapped `VA 0x3000` — triggering an Sv39 **Load Page Fault (`mcause = 13`)** (`"MMU_"`) — then probes a deliberately installed **adversarial Vault PTE (`VA 0x1000 → PA 0x8000_1000`)**. Hardware-locked `pmp1` + `pp_vault_gate` blocks Secret Vault exfiltration with a **Load Access Fault (`mcause = 5`, `mtval = 0x1000`, `vault_ce = 0`, `vault_rdata_bus = 0` on all 4 clock cycles)** even when an adversary controls Sv39 page tables, printing `"OK\n"` and halting cleanly at `wfi` across **23 live Sv39 walks** — byte-identically across Lean 4, QEMU `virt`, `riscv.wasm`, and the 4-phase RTL core.

*Walking through that live demo in everyday terms: on boot, the kernel sets up separate virtual address spaces for App A and App B and locks those tables read-only in hardware. App A sends a message tagged with an unforgeable cryptographic seal; App B verifies the real message and rejects a tampered version with even 1 bit flipped; finally, App B tries to snoop on App A's memory and even exploits a planted malicious page-table shortcut pointing straight at the Secret Vault—and the physical hardware firewall slams the door shut, returning all zeros on the wire across every single clock tick.*

---

## Verified Subsystems

*Each package below proves one concrete layer of the machine—from abstract processor rules down to real hardware circuits and independent proof exports.*

### 1. Pure RISC-V ISA & Information-Theoretic Crypto (`isa/ · PhysProofISA`)
Zero-dependency Layer-3 contract shared by `os/`, `silicon/`, `integration/`, and upstream Layer-6 `PhysProof`. Formalizes `BitVec 64` RV64IMW + Zicsr + S/U/M privilege transitions, 4- and 8-entry NAPOT/TOR/NA4 PMP (`Rv64Isa`, `Stage3Isa`), a complete 3-level Sv39 MMU with SMEP/SMAP, W^X, and `SFENCE.VMA` TLB coherence (`Sv39Mmu`), plus zero-Mathlib OTP bijectivity, a kernel Pocklington primality certificate for $P_{61} = 2^{61} - 1$ (`p61_prime`), and single- & multi-block Wegman–Carter forgery bounds (`wcPolyMac61_forgery_keys_le`: $\le d / (2^{61}-1)$).

*This is the shared rulebook that both the operating system and the chip hardware promise to obey: exact 64-bit RISC-V instructions, privilege levels (Machine, Supervisor, User), virtual memory address translation (`Sv39`), memory-lock fences (`PMP`), a mathematical proof that $2^{61}-1$ is prime, and the unforgeable authentication math built on top of it.*

### 2. Dual-Verified `#![no_std]` Rust Firmware & Stage-1→3 Microkernel (`os/` & `os-aeneas/`)
`os/firmware/src/lib.rs` is verified on **both** ends of the Rust toolchain:
- **Source/MIR Functional Refinement (`os-aeneas/`):** Zero-axiom Charon + Aeneas extraction (`26` globals, `53` functions in `PhysProofOS.Firmware`) proved panic-free and bit-exact to `PhysProofISA` specs (`13` CI-gated theorems in `PhysProofOS.FirmwareRefinement`, isolated in `os-aeneas/` so core packages stay Mathlib-free).
- **Live `rustc 1.100.0` Binary Translation Validation (`os/PhysProofOS/RustcValidation.lean` & `RustcCryptoValidation.lean`):** Compiles `firmware/rv64-bin` live with `rustc 1.100.0 --target riscv64gc-unknown-none-elf`, verifies byte-for-byte ELF64 parity across all **`12` exported pure firmware helpers (`140` instructions, `560 B`, `0` relocations)** — `10` core PMP/capability/Sv39 helpers (`90` insns / `360 B` in `RustcValidation.lean`) plus `2` branchless constant-time crypto helpers (`rv64_vault_otp_seal_byte` `2` insns / `8 B` + `rv64_wc_mac_block` `48` insns / `192 B` = `50` insns / `200 B` in `RustcCryptoValidation.lean`) — and universally proves machine-code equivalence (`rustc_stage1_contract_end_to_end`, `rustc_crypto_bundle_valid`).
- **Autonomous Kernel-Gated Superoptimization (`os/scripts/lean_os_superopt.py`):** A 19-candidate loop proves tighter RV64GC ROMs directly against the Lean 4 kernel — cutting Stage-3 code size by **`-29.8%`** (`275 → 193` insns) and cycles by **`-7.9%`** (`328 → 302` cyc) while rejecting **11 defective security and correctness mutants** with real kernel counterexamples.

*The operating-system firmware is verified before compiling (proving the Rust code can never crash or deviate from the math) AND after compiling (checking the exact binary machine instructions `rustc` produced, so you don't even have to trust the compiler blindly). An automated optimizer then shrinks the boot code by nearly 30%, while Lean throws out any optimization that weakens a single security check.*

### 3. Non-Speculative 4-Phase RTL Core & Physically `CE`-Gated Vault (`silicon/ · PhysProofSoC`)
Zero-`os/`-dependency hardware package (`silicon/lakefile.toml` depends strictly on `../isa`). A strictly cacheless, non-speculative 4-phase synchronous FSM (`fetch → decode → exec → wb`) refines `PhysProofISA.Stage3Isa.stepStage3` identically (`rtl_inst_refines_stepStage3`). The 4 KB Secret Vault SRAM sits behind Lean-proved combinational isolation gates (`pp_vault_gate`) emitted verbatim to Verilog-2005:

```verilog
assign vault_ce        = ((priv_mode == 2'h3) & in_vault) & pmp_allow;
assign vault_we        = vault_ce & is_write;
assign vault_rdata_bus = vault_ce ? vault_raw_rdata : 64'h0;
```

`ir_vault_gate_blocks_non_mmode` proves over the exact emitted IR AST that `vault_ce`, `vault_we`, `vault_rdata_bus`, and `vault_zeroize_en` are identically `0` in U/S-mode; `rtl_sv39_separates_page_fault_from_vault_pmp_fault` proves live Sv39 PTW separates Page Faults (`mcause = 13`) from Vault PMP1 Access Faults (`mcause = 5`, `vault_ce = 0` on all 4 clock cycles); and `rtl_cycle_vault_noninterference` proves cycle-accurate wire-level noninterference across arbitrary step counts, including Sv39 PTW reads, `custom-0`, UART output, and Landauer CSRs.

*Those three lines of Verilog hardware code are a physical electrical switch guarding the 4 KB Secret Vault: `vault_ce` (chip-enable) only turns on when the processor is in trusted Machine mode (`priv_mode == 3`) AND the hardware memory firewall agrees; otherwise the chip refuses to read or write the vault and forces the data bus (`vault_rdata_bus`) to flat zero on every clock cycle.*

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
`scripts/export_proofs.py` and the pure-`CIC_0` `Lrat0`/`Stage0LratValidation` pipelines invoke Lean `v4.37.0`'s built-in `leanexport` (`lean4export 3.1.0` NDJSON format) across `isa/`, `os/`, `silicon/`, and `integration/` for **`41` system closures** (`8` pure-`CIC_0` closures [`6` `cmos0_*` + `soc_lrat0_stage0_cic0` + `stage0_lrat_rv64_cic0`] with `audit_tier: zero_axiom` + `33` `kernel_pure` ISA/OS/SoC/Integration closures; merged with `71` `PhysProof` closures for **`112` total live closures**), independently typecheck every closure using unmodified upstream Rust **`nanoda_lib 0.4.33`** (`scripts/nanoda-verify/` + isolated 1T `scripts/nanoda-wasm/`, pinned to commit `7aa17cf6`), enforce `scripts/ndjson_signature_gate.py` + `scripts/headline_signature_pins.json` and Layer-2 `scripts/epistemic_gate_core.lean` (zero-`unsafe` `Lean.Meta` sweep across `325` CI theorems), check with `scripts/arithmetic_gate.py` that no closure redefines the `Nat` arithmetic which kernels compute by name and that both kernels count their variables correctly, write deterministic `mtime=0` gzip archives + `SHA256SUMS.txt` + canonical `proofs.json`, and publish them via `.github/workflows/ci-proofs.yml` (zero-secret elaboration + isolated `publish-r2`) to [GitHub Releases](https://github.com/mischa-thisness/physproof-system/releases) and [`https://physproof.thisness.us/`](https://physproof.thisness.us/#verify).

*Instead of asking anyone to trust Lean's compiler or our CI logs, this automated pipeline exports all 41 major proofs as standalone data files, re-verifies every one with an independent Rust typechecker in both native and single-threaded browser WebAssembly modes, pins statement SHA-256 fingerprints against silent drift, and publishes the bundles for 1-click checking in any web browser.*

### 7. Consolidated Commercial Bare-Metal Enclaves (`metal/` — 12 Zero-Dep Rust Crates, RV64GC `E1` Locked-PMP & `6` `PR-0b` Controls)
Ratified by unanimous Executive Council Decision [`CNL-20261220-BC75`](docs/council/CNL-20261220-BC75_verified_metal_consolidation.md) (grounded in [`DR-20261220-1C48`](docs/research/DR-20261220-1C48_verified_metal_physproof_synthesis.md)), `metal/` unites PhysProof's custom open-silicon substrate (`silicon/`) with **commercial bare-metal proof-carrying execution (`.pcbm` / `VMP1`)** inside a **4-way mechanical TCB topology** enforced on every push by `scripts/check_trust_surface.py` and [`.github/workflows/ci-metal.yml`](.github/workflows/ci-metal.yml) (`0` external crates.io/git dependencies, `0` `metal/tcb/ -> metal/{experimental,synth,integration}/` edges, `#![no_std]` across `metal/tcb/`, `#![forbid(unsafe_code)]` across non-MMIO `metal/tcb/` libraries):
- **`metal/tcb/` (`E1` QEMU Hardware PMP, 4 crates):** `stage0-lrat-check` (zero-heap linear-time RUP+Delete LRAT verifier, mirrored in pure-`CIC_0` `silicon/PhysProofSoC/Lrat0.lean` and translation-validated at RV64GC ELF64 in `os/PhysProofOS/Stage0LratValidation.lean`), `vm-pcbm-format`, `vm-isa-rv64`, and `vm-stage0` (locked NAPOT PMP `L=1` monitor + `PR-0b` RV64 VCG CFG-join / signed-`Lb` / monotonic `BLTU` / strict `cap_flags` / `UNIMP` tail-fill hardening with **`6/6` adversarial negative controls**).
- **`metal/experimental/` (`E0` Quarantined Prototypes, 4 crates):** Non-TCB `vm-isa-{aarch64,x86_64}` and `vm-stage0-{aarch64,x86_64}` stubs explicitly quarantined outside `E1` isolation claims (AArch64 MMU-off EL2→EL0 UART stub; x86-64 Ring-0 software interpreter).
- **`metal/synth/` (Untrusted Synthesizers, 3 crates) & `metal/integration/` (1 crate):** `metal-smt` (QF_ABV + LRAT solver, `100k/100k` vs Z3, compiled to `public/metal-smt.wasm` in `physproof-live/#soc`), `vmt-format`, `vm-trace-learn` (Trace2FSM `.vmt` → `.hcd` learner, compiled to `public/metal-trace.wasm`), and `vm-integration` flight harnesses (`cartpole4d_rv64im.pcbm`, `quadrotor6d_rv64im.pcbm`) plus `metal/scripts/verify_pcbm_demo.py` (`1/1` PCBM proved, `5/5` symbolic mutants killed).

*While `silicon/` builds our own verified open-source microchip from scratch, `metal/` brings the same proof-carrying security discipline to off-the-shelf processors: a tiny, zero-dependency Stage-0 monitor verifies an LRAT safety proof before admitting bare-metal code into a hardware-locked RV64GC memory enclave—while strictly quarantining unisolated prototype architectures and untrusted SMT solvers outside the trusted core.*

---

## Complete 5-Package Module & Theorem Inventory

Across **`34` core Lean 4 modules** (`46,514+` core LOC across 5 packages + `439` LOC across `11` failing RTL hardware mutants = **`46,953+` package Lean LOC**, plus `787` LOC in `scripts/epistemic_gate_core.lean` = **`50` `.lean` files total**; **`1,675` core theorems** / **`1,686` total `theorem` declarations** incl. `11` failing RTL mutants; **`0` `sorryAx`**, **`0` `Lean.ofReduceBool`**, **`0` escape hatches**, **`0` custom axioms**), **`325` headline theorems** are audited via `#print axioms` + Layer-2 `Lean.Meta` epistemic sweep on every CI run (`83` ISA + `176` OS + `13` Aeneas + `41` SoC + `12` Integration), joined by **`150` `SOC-014` CMOS-spine theorems** (`127` pure-`CIC_0` `{}` in `Cmos0`/`CmosMutants0` + `23` Tier-1 `CmosBridge`), **`96` pure-`CIC_0` LRAT / Stage-0 TV theorems** (`40` `Lrat0` + `56` `Stage0LratValidation`), and **`17/17` killed hardware mutants** (`11/11` RTL + `6/6` CMOS) + **`6/6` `PR-0b` VCG negative controls**, while **`41` closures** (`8` pure-`CIC_0` + `33` ISA/OS/SoC/Integration) are independently re-checked by BOTH native and single-threaded `kernel.wasm` `nanoda_lib 0.4.33` with **0 legacy ceilings**:

*This table inventories all 50 `.lean` files across the 5 packages plus the Layer-2 epistemic sweep script (alongside the 12 zero-dep Rust crates under `metal/`): `0 sorryAx` means zero unfinished placeholders, `0 Lean.ofReduceBool` and `0 escape hatches` mean zero compiler shortcuts, and every automated run audits the underlying axioms across 325 CI headline theorems, 150 `SOC-014` transistor-to-RTL theorems, 96 pure-`CIC_0` LRAT/Stage-0 theorems, and 17 killed hardware mutants.*

| Package / Module | LOC | Total Thms | CI / Epistemic Gate | Role & Headline Verified Theorems |
| :--- | ---: | ---: | :---: | :--- |
| **`isa/` (`PhysProofISA` — zero deps, 6 files)** | **6,658** | **219** | **83** | **Layer 3 pure ISA, hoisted locked-PMP `ConstTime` & ITS crypto (imported directly by Layer-6 `PhysProof`)** |
| [`isa/PhysProofISA/Rv64Isa.lean`](isa/PhysProofISA/Rv64Isa.lean) | 1,194 | 19 | 10 | `BitVec 64` RV64I + Zicsr + `mret`/`ecall`/`wfi` + 4-entry NAPOT/TOR/NA4 PMP (`stage1_napot0_iff..3_iff`) |
| [`isa/PhysProofISA/ItsCrypto.lean`](isa/PhysProofISA/ItsCrypto.lean) | 1,598 | 91 | 28 | Zero-Mathlib OTP (`otp_unique_key`), Pocklington primality `p61_prime`, multi-block `wcPolyMac61_forgery_keys_le` ($\le d/P_{61}$) |
| [`isa/PhysProofISA/Sv39Mmu.lean`](isa/PhysProofISA/Sv39Mmu.lean) | 1,093 | 42 | 12 | Pure 3-level Sv39 MMU (4 KB/2 MB/1 GB), SMEP/SMAP, W^X, `SFENCE.VMA` TLB coherence, disjoint PT isolation |
| [`isa/PhysProofISA/Stage3Isa.lean`](isa/PhysProofISA/Stage3Isa.lean) | 996 | 12 | 7 | RV64M + RV64W + `sfence.vma` + 8-entry locked PMP (`pmp6` RO PT arena) + live Sv39 (`translateStage3_denies_rom_and_vault`) |
| [`isa/PhysProofISA/ConstTime.lean`](isa/PhysProofISA/ConstTime.lean) | 1,772 | 55 | 26 | Hoisted unlocked & locked-PMP (`CtMModePmpReady`) architectural CT taint verifier (`checkBlockCt_trace_sound{_pmp,_stage3Pmp}`, `checkLeafCt_*`, `checkLoopCt_*`), non-vacuity witness & 8 kernel-rejected mutants |
| **`os/` (`PhysProofOS` — `../isa` only, 13 files)** | **24,345** | **973** | **176** | **Layer 4 microkernel, `rustc` TV, `SysFramePreserved` superopt, CEGIS crypto certs & ROM splicing** |
| [`os/PhysProofOS/BootProof.lean`](os/PhysProofOS/BootProof.lean) | 431 | 13 | 13 | Phase-1 (`17→12` insns) & Stage-1 (`58→44` insns) ROM proofs (`superopt_equiv_baseline`, `isolation_superopt_traps_and_boots_ok`) |
| [`os/PhysProofOS/SecurityProof.lean`](os/PhysProofOS/SecurityProof.lean) | 1,558 | 87 | 19 | Universal `P=NP`/`P=BQP`-invariant isolation (`locked_pmp_immutable`, `wx_enforced_umode`, `umode_secret_noninterference`, `sv39_vault_unmapped_pmp_layered`; incl. `25` `@[simp] private` projection lemmas) |
| [`os/PhysProofOS/Microkernel.lean`](os/PhysProofOS/Microkernel.lean) | 1,367 | 50 | 14 | Stage-2 capability `ECALL` kernel, `roundtrip_ecall_noninterference`, `two_domain_ipc_isolation`, checkpointed Stage-2 ROMs (`96→72` insns, `96 MB` Wasm RAM) |
| [`os/PhysProofOS/P61Rv64Mac.lean`](os/PhysProofOS/P61Rv64Mac.lean) | 1,463 | 48 | 10 | Branchless constant-time RV64M $\mathbb{F}_{2^{61}-1}$ mul (`16` insns), MAC (`21` insns), verify (`23` insns): `wcMac61Routine_universal_unique_key`, `routines_are_pure_constant_time_alu` |
| [`os/PhysProofOS/RustcValidation.lean`](os/PhysProofOS/RustcValidation.lean) | 2,102 | 89 | 16 | Universal translation validation + LP64 frame proofs over `10` live `rustc 1.100.0` RV64GC ELF64 core helpers (`90` insns / `360 B`) |
| [`os/PhysProofOS/RustcCryptoValidation.lean`](os/PhysProofOS/RustcCryptoValidation.lean) | 1,484 | 83 | 5 | Universal crypto compiler TCB closure over `2` live `rustc 1.100.0` helpers: `rv64_vault_otp_seal_byte` (`2` insns) + `rv64_wc_mac_block` (`48` insns) = `50` insns / `200 B` (`12` helpers / `140` insns / `560 B` combined) |
| [`os/PhysProofOS/ConstTime.lean`](os/PhysProofOS/ConstTime.lean) | 73 | — | — | Backwards-compatible re-export shim strictly importing `PhysProofISA.ConstTime` (incl. locked-PMP API) |
| [`os/PhysProofOS/SuperoptEquiv.lean`](os/PhysProofOS/SuperoptEquiv.lean) | 2,816 | 149 | 28 | Strengthened LP64 C-ABI + `SysFramePreserved` (`uartTx`/CSR) + CT equivalence (`48→21` MAC, `12→6` branchless Sv39 leaf, Horner `wcPolyHash` loop) + 9/9 rejected mutants |
| [`os/PhysProofOS/SuperoptCerts.lean`](os/PhysProofOS/SuperoptCerts.lean) | 826 | 26 | 16 | Offline RV64I superoptimizer pure-Lean 4 certificates (`64→35` insns across 5 live `rustc` kernels, `-45.3%`) + 3 kernel-killed mutants |
| [`os/PhysProofOS/SuperoptRomSplice.lean`](os/PhysProofOS/SuperoptRomSplice.lean) | 4,395 | 91 | 10 | Compositional 5-kernel superopt ROM splicing under locked `STAGE1_PMPCFG0` (`138→109` insns `-21.0%`, `164→129` cyc `-21.3%`, `SPLICE_OK`) |
| [`os/PhysProofOS/SuperoptCryptoCerts.lean`](os/PhysProofOS/SuperoptCryptoCerts.lean) | 2,755 | 158 | 34 | Offline CEGIS RV64IM superoptimizer pure-Lean 4 certificates (`100→58` insns `-42.0%` across 7 crypto/field/CT kernels, incl. `wc_mac_block_p61` `48→18`) + 4 kernel-killed mutants |
| [`os/PhysProofOS/Stage3Sv39Ipc.lean`](os/PhysProofOS/Stage3Sv39Ipc.lean) | 5,063 | 179 | 11 | Stage-3 live Sv39 + 2-domain ASID + authenticated IPC ROMs (`WordTree`/page-dispatched checkpoints: `132–133 MB` 1T Wasm RAM, `-96.3%`, `0` legacy pins) |
| [`os/PhysProofOS/Stage0LratValidation.lean`](os/PhysProofOS/Stage0LratValidation.lean) | 1,270 | 56 | pure `CIC_0` `{}` | Pure-`CIC_0` RV64GC translation validation of `stage0-lrat-check` (`35` live `rustc` insns, `4/4` mutants killed, `stage0_lrat_rv64_cic0` closure) |
| **`os-aeneas/` (`PhysProofOSAeneas` — isolated, 2 files)** | **1,030** | **13** | **13** | **Isolated Charon + Aeneas `#![no_std]` Rust → Lean 4 refinement (Mathlib `v4.37.0` + `aeneas` compat pin)** |
| [`os-aeneas/PhysProofOS/Firmware.lean`](os-aeneas/PhysProofOS/Firmware.lean) & [`FirmwareRefinement.lean`](os-aeneas/PhysProofOS/FirmwareRefinement.lean) | 772 + 258 | 13 | 13 | Zero-axiom extraction of `os/firmware/src/lib.rs` (26 globals, 53 fns) + 13 functional refinement theorems (`rust_wc_mac_block_refines_wcMac61`) |
| **`silicon/` (`PhysProofSoC` — `../isa` only, zero `os/`, 22 files)** | **11,584** | **351 (+11)** | **41 (+150 `SOC-014`)** | **Layers 1–2 pure-`CIC_0` CMOS spine, Proof-to-Transistor RTL, locked-PMP RTL CT, `pp_ct_mul_ctrl`, Scope Ledger & `17/17` HW mutants** |
| [`silicon/PhysProofSoC/Cmos0.lean`](silicon/PhysProofSoC/Cmos0.lean) | 1,629 | 111 | pure `CIC_0` `{}` | Stratified `L0 → L0.5 → L1 → L2` SKY130 CMOS static discipline, 4-valued switch lattice, Buridan No-Go, dual-phase DFF, `>500,000×` Landauer floor & `Fin`-indexed RTL lowering (`4` `cmos0_*` closures) |
| [`silicon/PhysProofSoC/CmosMutants0.lean`](silicon/PhysProofSoC/CmosMutants0.lean) | 469 | 16 | pure `CIC_0` `{}` (`6/6` CMOS) | Constructive pure-`CIC_0` refutation of `6/6` CMOS hardware mutants (`C1`–`C6`, `all_six_cmos_mutants_killed`) + unified `soc014_cmos0_headline_bundle` (`2` `cmos0_*` closures) |
| [`silicon/PhysProofSoC/CmosBridge.lean`](silicon/PhysProofSoC/CmosBridge.lean) | 787 | 23 | Tier-1 bridge | Observational equivalence bridging `Cmos0` to `RtlIr` (`SOC-001`, `SOC-002`, `SOC-009`) & `LandauerTile` (`SOC-004`) (`4` public refinement headlines) |
| [`silicon/PhysProofSoC/Lrat0.lean`](silicon/PhysProofSoC/Lrat0.lean) | 903 | 40 | pure `CIC_0` `{}` | Pure-`CIC_0` zero-heap RUP+Delete LRAT & Stage-0 VCG clause-binding soundness (`verifyLrat0_sound_unsat`, `6/6` mutants `L1..L6`, `soc_lrat0_stage0_cic0` closure) |
| [`silicon/PhysProofSoC/RtlIr.lean`](silicon/PhysProofSoC/RtlIr.lean) | 623 | 7 | 6 | Typed `BitVec` RTL IR & Verilog-2005 emitter: `pp_vault_gate`, `pp_pmp_lock_byte`, `pp_custom0_dec`, and fixed-4-cycle `pp_ct_mul_ctrl` (`ir_ct_mul_ctrl_operand_independent`) |
| [`silicon/PhysProofSoC/Mac61Tile.lean`](silicon/PhysProofSoC/Mac61Tile.lean) | 236 | 9 | 3 | Constant-time Mersenne-61 hardware fold & MAC unit: `hwMersenne61Fold_toNat_eq_mod`, `hwMac61_eq_wcMac61`, `hwMac61_universal_unique_key` |
| [`silicon/PhysProofSoC/LandauerTile.lean`](silicon/PhysProofSoC/LandauerTile.lean) | 122 | 12 | 2 | Hardware `1 → 0` erasure & toggle accounting: `bitErasures_le_bitToggles`, `bitErasures_zeroize_exact` (`PP-0027` bridge target) |
| [`silicon/PhysProofSoC/SocCore.lean`](silicon/PhysProofSoC/SocCore.lean) | 997 | — | — | Cycle-accurate 4-phase Stage-3 RV64IMW + Sv39 + 8-PMP + `custom-0` synchronous FSM (`rtlStep`) & `RtlSignals` wires |
| [`silicon/PhysProofSoC/RefinementProof.lean`](silicon/PhysProofSoC/RefinementProof.lean) | 3,997 | 126 | 16 | End-to-end refinement, wire noninterference (`soc_cycle_ni` `27.84 → 19.50 MiB`) & non-vacuity witness: `rtl_inst_refines_stepStage3`, `rtl_sv39_separates_page_fault_from_vault_pmp_fault`, `rtl_cycle_vault_noninterference`, `rtl_custom0_*` |
| [`silicon/PhysProofSoC/RtlConstTime.lean`](silicon/PhysProofSoC/RtlConstTime.lean) | 1,900 | 40 | 14 | Cycle-accurate unlocked & active locked-PMP (`STAGE3_PMPCFG0` + Bare/Sv39 `satp`) digital RTL CT bridge (`PhysProofISA.ConstTime → RefinementProof → SocCore`) |
| [`silicon/PhysProofSoC/SiliconScopeLedger.lean`](silicon/PhysProofSoC/SiliconScopeLedger.lean) | 375 | 7 | — | Compile-time audit ledger (**`14` entries `SOC-001`..`SOC-014`**) + **18-edge** Theory↔ISA/OS↔Silicon chain (`ledger_count_exact`, `chain_count_exact`, `chain_physproof_modules_nodup`) |
| [`silicon/PhysProofSoC/Mutants/`](silicon/PhysProofSoC/Mutants) | 439 | 11 *(fail)* | 11/11 RTL killed | **11 mandatory failing RTL security & CT bug mutants** (`Mutant01..Mutant11`, incl. `Mutant11_RtlIrEarlyExitMul`) — every mutant MUST fail Lean 4 elaboration in CI (`+ 6/6` CMOS = `17/17`) |
| **`integration/` (`PhysProofSystem` — diamond join, 4 files)** | **1,163** | **23** | **12** | **Cross-layer 10-ROM RTL boot proofs, `custom-0` lowering & Verilog/ledger emitter** |
| [`integration/PhysProofSystem/BootVerification.lean`](integration/PhysProofSystem/BootVerification.lean) | 499 | 17 | 7 | Pure-kernel `decide` 4-phase RTL boot proofs for all **`10` ledger ROMs** + `rtl_domB_sv39_separates_page_fault_from_vault_pmp_fault` |
| [`integration/PhysProofSystem/Custom0Lowering.lean`](integration/PhysProofSystem/Custom0Lowering.lean) | 243 | 5 | 5 | Cross-layer silicon lowering + non-vacuity witness: 1-insn `pp.mac61` universally lowers `wcMac61Routine` (`21×`) and live `rustc` `rv64_wc_mac_block` (`48×`) |
| [`integration/PhysProofSystem/EmitMain.lean`](integration/PhysProofSystem/EmitMain.lean) | 419 | 1 | — | Deterministic `emit_soc` emitting `silicon/rtl/physproof_soc.v` (11 modules, incl. `pp_ct_mul_ctrl`), `roms_manifest.json` & `ledger.json` |
| **Epistemic Gate, `metal/` Crates, Verilog & Tooling** | **20,000+** | **CI-gated** | **41 closures** | [`scripts/epistemic_gate_core.lean`](scripts/epistemic_gate_core.lean) (`787` LOC, 50th `.lean` file), `metal/{tcb,experimental,synth,integration}/` (`12` zero-dep Rust crates + `6` `PR-0b` VCG controls), `scripts/ndjson_signature_gate.py`, `os/firmware/`, `silicon/crates/soc-wasm/` (`15.5 KB` Wasm), `scripts/nanoda-{verify,wasm}/`, `scripts/wasm_verify_gate.mjs`, `silicon/rtl/`, Python CEGIS/superopt/export/trust pipelines |

*(Package LOC subtotals include the 4 thin root barrel files: `isa/PhysProofISA.lean` `5` LOC, `os/PhysProofOS.lean` `12` LOC, `silicon/PhysProofSoC.lean` `10` LOC, `integration/PhysProofSystem.lean` `2` LOC.)*

<details>
<summary><strong>Verified Boot ROMs (8 Interactive Wasm / 10 Ledger RTL / 11 QEMU <code>virt</code>) &amp; Autonomous Superoptimization (-29.8% Size, 11 Mutants Caught)</strong></summary>

Three-way verified ROM taxonomy (matching [`TRUST.md`](TRUST.md) & `SOC-005`): **`8` interactive browser `riscv.wasm` ROMs** (`lean-os.json`, the 4 Stage baseline/superopt pairs below) execute byte-identically across Lean 4, QEMU `virt` (`-bios none`), `riscv.wasm`, and the 4-phase RTL core (`integration/PhysProofSystem/BootVerification.lean`), joined by **`2` SoC hardware self-test ROMs** for **`10` RTL-verified ledger ROMs (`SOC-005`)**, plus **`3` superopt/splice/CEGIS verification ROMs** (`boot_superopt_certs.elf` → `SOPT_OK`, `boot_superopt_rom_splice.elf` → `SPLICE_OK`, `boot_superopt_crypto_certs.elf` → `CEGIS_OK`) for **`11` QEMU `virt` CI boot images**:

*Each row compares a readable baseline boot image against its automatically shortened ("superoptimized") twin—showing exact savings in instruction count and clock cycles while proving both produce the exact same serial console output and preserve every security check.*

| Stage / ROM | Baseline (Insns / B / Cyc) | Superopt (Insns / B / Cyc) | Size Δ | Cycle Δ | RTL Cycles | Verified Serial Output & Observables |
| :--- | :--- | :--- | :---: | :---: | ---: | :--- |
| **Phase 1 — Reset Vector** | `17` / `68 B` / `16` | `12` / `48 B` / `11` | **`-29.4%`** | **`-31.3%`** | `80` | `OK` — Zicsr `CSRRWI` 5→1 fusion + 54-bit WARL `pmpaddr0` |
| **Stage 1 — Locked PMP** | `58` / `232 B` / `59` | `44` / `176 B` / `45` | **`-24.1%`** | **`-23.7%`** | `256` / `200` | `PMP_OK` — U-mode Vault attack traps `mcause = 5`, canary `0xA5` intact |
| **Stage 2 — `ECALL` Kernel** | `96` / `384 B` / `155` | `72` / `288 B` / `128` | **`-25.0%`** | **`-17.4%`** | `640` / `540` | `SYS_OK` — capability `ECALL`, OTP wiped (`0x00`), 5/5 GPR scrubs |
| **Stage 3 — Sv39 + P61 IPC** | `275` / `1,100 B` / `328` | `193` / `772 B` / `302` | **`-29.8%`** | **`-7.9%`** | `1,320` / `1,220` | `IPC_MAC_REJ_MMU_OK` — 23 live Sv39 walks, ASID `1→2`, `wcMac61` tag exact, Vault PTE traps `mcause = 5` |
| **SoC Tile Self-Test** (`#9`) | — | `socTileSelfTestRom` | — | — | `168` | `SOC_OK` — MAC61 MMIO (`7*42+13=307`, `verify=1`), 1-cycle Vault Zeroizer, `0 < merasure ≤ mtoggle` |
| **`custom-0` Self-Test** (`#10`) | — | `custom0SelfTestRom` | — | — | `280` | `C0_OK` — 97-bit `pp.mac61 = 0x0031_0008_0000_0133`, M-mode `pp.zeroize` (`popcount=6`), U-mode traps `mcause = 2` |

> **11 Rejected Software Superopt Mutants (`os/scripts/lean_os_superopt.py`):** Across the 19-candidate autonomous loop, the Lean 4 kernel rejects every unsafe shortcut with concrete counterexamples — including dropping `L=1` PMP locks (`cand3`, `cand8`, `cand9`), leaking Vault canary or OTP keys via omitted register scrubs (`cand4`–`cand6`, `cand10`), skipping OTP zeroization (`cand7`), and corrupting the RV64M `mulhu` fold in $\mathbb{F}_{2^{61}-1}$ (`cand11`).

</details>

<details>
<summary><strong>17/17 Killed Adversarial Hardware Mutants (11/11 RTL <code>Mutants/</code> + 6/6 Pure-<code>CIC_0</code> CMOS <code>CmosMutants0.lean</code>)</strong></summary>

Every verification sweep runs **`11/11` deliberate RTL hardware security & constant-time defects** against the exact theorem statements (asserting **11/11 fail-closed Lean 4 proof rejections** via `classify_mutant_result`) alongside **`6/6` pure-`CIC_0` CMOS transistor/timing mutant refutations** in [`CmosMutants0.lean`](silicon/PhysProofSoC/CmosMutants0.lean) (`all_six_cmos_mutants_killed`, exported as `cmos0_all_six_mutants`):

*Think of these 17 "mutants" as deliberate fire drills for the verifier: 11 inject realistic digital RTL backdoors or timing leaks and confirm Lean fails the build every time, while 6 inject transistor-level CMOS rail, contention, metastability, and clock-race defects and prove constructively in zero-axiom logic that each one fails.*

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

| CMOS Mutant (`silicon/PhysProofSoC/CmosMutants0.lean`) | Injected Transistor / Timing Defect | Pure-`CIC_0` `{}` Refutation Theorem |
| :--- | :--- | :--- |
| `C1` Swapped-Rail Threshold Drop | Pulls up with NMOS or pulls down with PMOS (`nmosConducts`/`pmosConducts`, `k=2` forbidden / `k=3` inverted SKY130 cascade) | `mutantC1_swapped_rail_drop_killed` |
| `C2` Missing Pull-Up High-Z | Disconnects pull-up network, leaving floating `metaX` node instead of `high1` | `mutantC2_missing_pullup_highz_killed` |
| `C3` Crowbar Shoot-Through | Simultaneous pull-up and pull-down conduction yields `shortConflict` | `mutantC3_crowbar_short_killed` |
| `C4` Collapsed Noise Margin | Perturbed `RawVoltSpec` corners (`vOH < vIH` or `vIL < vOL`) break stage-to-stage restoration | `mutantC4_collapsed_noise_margin_killed` |
| `C5` Metastable Input Forgery | Feeds forbidden-band `(vIL, vIH)` (`900 mV` SKY130) into finite acyclic `GateNet` | `mutantC5_metastable_input_forgery_killed` |
| `C6` DFF Setup/Hold/Overlap Race | Overlapping two-phase clocks (`shortConflict`) or setup/hold violation (`metaX`) on master-slave DFF | `mutantC6_dff_setup_hold_overlap_race_killed` |

</details>

<details id="41-independent-nanoda_lib-0433-proof-closures">
<summary><strong>41 Independent <code>lean4export 3.1.0</code> + <code>nanoda_lib 0.4.33</code> Proof Closures (8 Pure-<code>CIC_0</code> [6 <code>cmos0_*</code> + 2 Stage-0 LRAT] + 33 ISA/OS/SoC/Integration · 3-Axis 1T <code>kernel.wasm</code> Gated · 0 Legacy Pins)</strong></summary>

Every closure is deterministically exported from `isa/`, `os/`, `silicon/`, or `integration/` (merged with `71` `PhysProof` closures for **`112` total live closures**), verified in CI by BOTH native Rust `nanoda_lib 0.4.33` AND isolated single-threaded `kernel.wasm` (raw `<= 25 MiB`, peak 1T RAM `<= 256 MB`, 1T verify `<= 5,000 ms`, **0 legacy ceilings**; the pure-`CIC_0` `cmos0_*` & `Lrat0` closures clear in `<70 ms` with `0` axioms / `0` `Quot` / `0` `opaque`), and re-checkable in your browser at [`physproof.thisness.us/#verify`](https://physproof.thisness.us/#verify):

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

*This automated traceability map links 18 abstract physics theorems in `PhysProof` straight down to the exact Verilog hardware blocks implementing or testing them—breaking the build if any link becomes stale or broken.*

- **6 Primary Hardware-Block Edges:** `HardwareInTheLoop` → `pp_vault_gate`, `CertifiedSuperoptimization` → `pp_pmp_lock_byte`, `PvsNPCompiled` → `pp_mac61_unit`, `LandauerErasure` → `pp_landauer_counter`, `DigitalPhysicsBootstrap` (`PP-0016`) → `physproof_rv64_fsm`, `QuantumLandauerErasure` → `vault_sram_bank1`.
- **12 Extended Theory & Phase-3/4 L6 ↔ L2/L3 Bridge Edges:** `ItFromBit` (`PP-0015`), `Lean4LeanContextErasureBoundary`, `QuantumLandauerFullRank`, `ThermoTriangle`, `UltimateLaptop`, `MargolusLevitin`, `LandauerTest`, `SourceCoding` (`PP-0028` → `PhysProofISA.ItsCrypto.otp_unique_key`), **`LandauerSiliconBridge`** (`PP-0027` → `PhysProofSoC.LandauerTile.bitErasures_zeroize_exact`), **`SourceCodingItsCryptoBridge`** (`PP-0028` → `PhysProofISA.ItsCrypto.wcMac61_universal_unique_key`), **`BusyBeaver`** (`PP-0029` → `PhysProofSoC.RefinementProof.rtl_umode_inst_refines_stepStage3`), and **`BusyBeaverHardwareBridge`** (`PP-0029` → `PhysProofSoC.RefinementProof.rtl_umode_inst_refines_stepStage3`).

</details>

---

## Open-Silicon PPA & SKY130A Signoff

All metrics below come directly from verified Linux EDA & physical silicon signoff artifacts produced by [`.github/workflows/ci-silicon.yml`](.github/workflows/ci-silicon.yml) (zero synthetic geometry or placeholder PPA).

*In chip engineering, PPA stands for Power, Performance, and Area—real-world measurements of how big, fast, and power-hungry a physical microchip is. Using open-source factory tools (LibreLane and SkyWater's 130-nanometer SKY130A process), our verified hardware compiles all the way down to a real 185 × 196 micrometer silicon layout (`GDSII`) with zero manufacturing violations: `0 DRC` means no wires break physical spacing rules, `0 LVS` means the drawn transistors match the circuit schematic identically, and `yosys equiv` proves with a formal SAT solver that the compiled FPGA/chip logic gates behave identically to our Verilog source.*

### SKY130A Physical Silicon Signoff (`tt_um_physproof_guard`, LibreLane `3.0.17` / `sky130_fd_sc_hd`)

| Metric | Verified Signoff Value | Notes |
| :--- | ---: | :--- |
| **Die / Core Dimensions** | `185.515 × 196.235 µm` (`36,404.54 µm²`) | Core `30,349.1 µm²` · Stdcell `14,004.7 µm²` · `46.15%` utilization |
| **Placed Standard Cells** | **`5,692` PPLS physical cells** (`6,562` w/ filler) | `1,246` active logic (`1,184` comb + `62` FF) · `86` CTS/IO · `4,360` tap/decap · `870` filler · `5,692/5,692` exact LEF matches |
| **RTL Module Breakdown** | `pp_vault_gate`: `4` · `pp_pmp_lock_byte`: `1` | `pp_mac61_unit`: `1,036` · `wrapper_logic`: `205` active logic cells |
| **Routing & Wirelength** | `1,345` routed nets · `26,968 µm` | Zero unrouted nets |
| **Physical Signoff Checks** | **`0` Magic DRC · `0` Netgen LVS · `0` Antenna** | Clean GDSII (`3.28 MB`) + extracted PPLS v1 die binary (`159.4 KB`) |
| **Static Timing & Power** | **`28.94 MHz` Fmax** · `5.35 mW` total power | Hold clean (`+0.111 ns` WNS); setup WNS `-14.55 ns` against `20.0 ns` (50 MHz) combinational `pp_mac61_unit` target |

### Lattice ECP5 Synthesis, Compositional `yosys equiv` & Simulation

- **Verilator `-Wall`:** 6 top modules lint-clean (`tt_um_physproof_guard`, `pp_pmp_firewall`, `pp_pmp_firewall8`, `pp_custom0_dec`, `pp_ct_mul_ctrl`, `pp_landauer_counter`).
- **Icarus Verilog Testbench (`silicon/rtl/tb_physproof_soc.v`):** `9/9` emitted Verilog hardware gate tests pass (`RTL_TB_OK`, incl. Test 9 `pp_ct_mul_ctrl`).
- **Yosys Formal Equivalence (`yosys equiv`):** **`9/9` modules `proved_equiv`** (including `pp_ct_mul_ctrl` and hierarchical compositional proofs for `pp_landauer_counter`, `pp_pmp_firewall`, and `pp_pmp_firewall8`, plus standalone `pp_pmp_entry`).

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
| `tt_um_physproof_guard` | 33 | 131 | 62 | 4 | 236 | SKY130A DRC/LVS clean |

---

## Honest Trust Boundary

We separate what is machine-checked in pure `CIC_0` (`{}`) and the Lean 4 kernel from what is SAT-checked by external EDA tools and what remains in the physical/toolchain TCB ([`TRUST.md`](TRUST.md) & [`silicon/PhysProofSoC/SiliconScopeLedger.lean`](silicon/PhysProofSoC/SiliconScopeLedger.lean), `SOC-001`..`SOC-014`):

*No computer proof can reach all the way into physics at a semiconductor factory. This table draws an honest boundary around the Trusted Computing Base (TCB)—the components you still have to trust—splitting what is mathematically proved with zero axioms (Stratum 0) or standard Lean logic (Stratum 1), what is checked by external chip-verification tools (Stratum 2), and what belongs to physical engineering like lithography and analog radio/power noise (Stratum 3).*

| Epistemic Stratum | Scope / Ledger IDs | What Is Covered & How It Is Checked |
| :--- | :--- | :--- |
| **Stratum 0 · Pure `CIC_0` (`{}`)** | `SOC-014` (`Cmos0`, `CmosMutants0`, `6/6` `cmos0_*` closures) | Strictly `0` axioms, `0` `Quot`, `0` `opaque`, `0` `sorry`: SKY130 `L0` `Nat`-mV static discipline & zero DC shoot-through, `L0.5` 4-valued switch lattice & constructive Buridan Metastability No-Go, `L1` restoring cells, dual-phase master-slave DFF & `>500,000×` Landauer switching floor, `L2` `Fin`-indexed lowering of `pp_vault_gate`/`pp_pmp_lock_byte`/`pp_custom0_dec`/Landauer slice, and `6/6` killed CMOS mutants (`127` pure-`CIC_0` theorems, `6` `mobile_instant` `nanoda_lib` Wasm closures `<70 ms`). |
| **Stratum 1 · Lean 4 Kernel Proved** | `SOC-001`..`SOC-006`, `SOC-009`..`SOC-013`, all `325` CI-gated + `23` `CmosBridge` theorems | Exact RV64IMW+Sv39+8-PMP ISA semantics, hoisted unlocked & locked-PMP `PhysProofISA.ConstTime`, Pocklington $P_{61}$ primality, multi-block Wegman–Carter forgery bounds, universal U-mode & round-trip `ECALL` noninterference, Charon+Aeneas Rust firmware refinement, live `rustc 1.100.0` ELF64 validation of `12` pure helpers (`140` insns / `560 B`), `SysFramePreserved` LP64 C-ABI offline & CEGIS RV64IM superoptimizer certificates (`SuperoptEquiv`, `SuperoptCerts`, `SuperoptCryptoCerts`) & compositional 5-kernel ROM splicing (`SuperoptRomSplice`), `CmosBridge` Tier-1 observational equivalence, emitted `pp_vault_gate`/`pp_pmp_lock_byte`/`pp_custom0_dec`/`pp_ct_mul_ctrl` IR ASTs, 4-phase RTL refinement, cycle-accurate unlocked & locked-PMP M-mode RTL CT (`RtlConstTime`), Sv39 Page Fault vs. Vault PMP1 Access Fault separation, wire-level Vault noninterference, `custom-0` lowering, `11/11` failing RTL mutants (`17/17` total with CMOS), and `10` RTL-verified ledger ROMs (`0 sorryAx`, `0 ofReduceBool`, `0` escape hatches, `39` native + 3-axis 1T `kernel.wasm` `nanoda_lib 0.4.33` closures with `0` legacy pins). |
| **Stratum 2 · Gate Equivalence & Certs Checked** | `SOC-007` + Stage-1 `bv_decide` (`<= 8` sites) | Emitted Verilog-2005 (`silicon/rtl/physproof_soc.v`) vs. Yosys synthesized ECP5/SKY130 gate netlists across `9` modules (incl. `pp_ct_mul_ctrl`) via SAT equivalence (`yosys equiv`, outside the Lean kernel); LRAT-checked `bv_decide` strictly confined to `8` Stage-1 bitvector sites (`Rv64Isa.lean` `3` + `BootProof.lean` `5`; `0` in `Stage3Sv39Ipc`, `Superopt*`, `silicon/`, `integration/`). |
| **Stratum 3 · Explicit Physical & Toolchain TCB** | `SOC-008` + Loader / Side Channels | OpenROAD/LibreLane placement & routing, analog SPICE PDEs, SKY130A/ECP5 foundry lithography, analog ring-oscillator TRNG entropy (requires NIST SP 800-90B validation on silicon), Hamming switching counters (`erasureDelta`/`toggleDelta`), internal M-mode `vaultRdataBus`, and analog EM/DPA power side channels lie explicitly **outside formal proof**. `rustc` TV covers the `12` exported pure firmware helpers (`140` insns / `560 B`: `10` core in `RustcValidation.lean` + `2` crypto in `RustcCryptoValidation.lean`) rather than full trap-vector LLVM codegen (the verified boot ROMs — `8` interactive Wasm / `10` ledger / `11` QEMU `virt` — are proved directly as exact RV64GC machine-word lists); `os/scripts/emit_roms.py` wraps verified ROM words in minimal static ELF64 headers solely for QEMU `-kernel` loading. |

---

## Reproduce, Verify & CI Pipeline

*Everything in this repository can be re-checked on your own machine—because the core packages skip Mathlib, the Lean proofs compile in seconds, and QEMU lets you boot all verified RISC-V operating-system images inside a free software emulator on a normal laptop.*

### Prerequisites

- **Lean 4 (`v4.37.0`)** via [`elan`](https://github.com/leanprover/elan) *(zero Mathlib in core diamond — builds locally in seconds)*
- **Rust (`stable` + `wasm32-unknown-unknown`)**; optionally **`rustc 1.100.0` (`riscv64gc-unknown-none-elf`)** for live ELF64 binary parity checks
- **Python 3.10+** and *(optional)* **`qemu-system-riscv64`** for bare-metal `11`-ROM boot checks
- *(Optional, Linux/CI)* `verilator`, `iverilog`, `yosys`, `wasm-opt` (Binaryen), and `librelane==3.0.17` for full open-silicon EDA & SKY130A GDSII hardening

### Local Verification Commands

```bash
# 1. Layer 3: Pure ISA & ITS Crypto (zero dependencies)
(cd isa && lake build)

# 2. Layer 4: OS & Firmware (259 core ISA/OS axioms + #![no_std] Rust unit tests + rustc 1.100.0 ELF64 parity 12/12)
(cd os && lake build)
(cd os/firmware && cargo test && cargo test --features aeneas)
(cd os && RUSTUP_TOOLCHAIN=1.100.0 python3 scripts/extract_rustc_rv64.py \
  --verify-against PhysProofOS/RustcValidation.lean \
  --verify-against PhysProofOS/RustcCryptoValidation.lean)

# 3. Layer 4 (Isolated): Charon + Aeneas Rust -> Lean Refinement (13 theorems)
(cd os-aeneas && lake build PhysProofOS.Firmware PhysProofOS.FirmwareRefinement)

# 4. Layers 1–2: Pure-CIC_0 CMOS0 Spine, Silicon RTL, 17/17 Killed HW Mutants (11 RTL + 6 CMOS), Integration & soc.wasm
(cd silicon && lake build && cargo test --manifest-path crates/soc-wasm/Cargo.toml)
(cd integration && lake build && lake exe emit_soc)
(cd silicon && python3 scripts/soc_loop.py --out build/soc.json)

# 5. Boot the 8 core interactive OS ROMs in QEMU virt (CI verifies all 11 incl. SOPT_OK, SPLICE_OK, CEGIS_OK)
(cd os && python3 scripts/emit_roms.py && \
  for rom in boot_baseline boot_superopt boot_isolation boot_isolation_superopt \
             boot_microkernel boot_microkernel_superopt boot_stage3 boot_stage3_superopt; do
    printf "%-28s -> " "$rom"
    timeout 2 qemu-system-riscv64 -machine virt -bios none -nographic -monitor none -serial stdio -kernel "build/${rom}.elf"
  done)

# 6. Verify consolidated metal/ bare-metal TCB boundary, crates & 5/5 symbolic PCBM mutants
python3 scripts/check_trust_surface.py --self-test
python3 metal/scripts/verify_pcbm_demo.py --self-test

# 7. Reproducibly export & independently typecheck ISA/OS/SoC/Integration closures
python3 scripts/export_proofs.py --out-dir build/proofs
```

### Automated Path-Filtered CI Matrix

*Every time code changes on GitHub, four automated pipelines re-verify the OS, open silicon, consolidated `metal/` bare-metal crates, and independent browser proof bundles—running only the checks relevant to the files touched.*

| Workflow | Trigger Scope | Enforced Gates |
| :--- | :--- | :--- |
| [`.github/workflows/ci-os.yml`](.github/workflows/ci-os.yml) | `isa/**`, `os/**`, `os-aeneas/**`, `lean-toolchain` | 5-pkg `lean-toolchain` parity · zero-Mathlib core manifest & `check_trust_surface.py` (`50` `.lean` files) · `259` core + `13` Aeneas `#print axioms` gates · Layer-2 `run_epistemic_sweep.py` · `cargo test` · live `rustc 1.100.0` RV64GC parity (`12/12`) · `11`-ROM QEMU `virt` boot (incl. `SOPT_OK`, `SPLICE_OK`, `CEGIS_OK`) · offline & CEGIS superopt tests & R2 sync |
| [`.github/workflows/ci-silicon.yml`](.github/workflows/ci-silicon.yml) | `isa/**`, `os/**`, `silicon/**`, `integration/**` | 5-pkg `lean-toolchain` parity · strict zero-`os/` & zero-Mathlib diamond check · `48` SoC/int + `5` `Custom0Lowering` axioms (+ `150` `SOC-014` `Cmos0` + `40` `Lrat0`) · Layer-2 `run_epistemic_sweep.py` · `17/17` killed HW mutants (`11/11` fail-closed RTL + `6/6` pure-`CIC_0` CMOS) · `soc.wasm` · Verilator `-Wall` (`6` tops) · Icarus `9/9` · Yosys ECP5 + `9/9` `equiv` · RTL-gated LibreLane `3.0.17` SKY130A GDSII |
| [`.github/workflows/ci-metal.yml`](.github/workflows/ci-metal.yml) | `metal/**`, `scripts/check_trust_surface.py` | 4-way mechanical `metal/{tcb,experimental,synth,integration}/` TCB boundary (`0` external deps, `0` `tcb -> experimental/synth` edges, `#![no_std]` + `#![forbid(unsafe_code)]`) · `12` bare-metal Rust crate unit/integration suites · `6/6` `PR-0b` RV64 VCG negative controls · `verify_pcbm_demo.py --self-test` (`5/5` mutants) |
| [`.github/workflows/ci-proofs.yml`](.github/workflows/ci-proofs.yml) | `isa/**`, `os/**`, `silicon/**`, `scripts/**`, `v*` tags | Zero-secret elaboration · `ndjson_signature_gate.py --self-test` (`11/11` mutants) · `27/27` `test_export_proofs_gate.py` tests · `lean4export 3.1.0` export + native & isolated 1T `kernel.wasm` 3-axis gate (`<=25 MiB / 256 MB / 5s`, `0` legacy pins) · `arithmetic_gate.py` (refuses 3 forged closures and tests both kernels first) · deterministic `SHA256SUMS.txt` · isolated `publish-r2` & GitHub Release publishing |

---

## PhysProof 4-Repo Ecosystem

*This repository handles the verified computer layers (Layers 1–4) inside the broader PhysProof stack, pairing with abstract physics proofs above, off-kernel proof search beside it, and a live browser observatory on top:*

| Repository | Layer | Role & Stack | License |
| :--- | :---: | :--- | :---: |
| [**`mischa-thisness/PhysProof`**](https://github.com/mischa-thisness/PhysProof) | Layer 6 | Standalone Lean `v4.37.0` + Mathlib formalization of mathematical physics, quantum information & metatheory (`1,778` project + `9,095` vendored modules, `102` graded headlines, `0 native_decide`, `71` closures), directly importing `isa/` & `silicon/` via Lake `[[require]]` (`PP-0027`–`PP-0029`). | CC0-1.0 |
| [**`mischa-thisness/physproof-system`**](https://github.com/mischa-thisness/physproof-system) *(this repo)* | **Layers 1–4** | Unified zero-Mathlib Lean `v4.37.0` RISC-V ISA, `#![no_std]` Rust firmware, Stage-3 Sv39 microkernel, offline & CEGIS RV64IM superoptimizers, pure-`CIC_0` `Cmos0` + `Lrat0` + `Stage0LratValidation` spines, Proof-to-Transistor RTL SoC, `17/17` killed HW mutants, SKY130A silicon, **consolidated `metal/` bare-metal enclaves (`12` zero-dep Rust crates, `6` `PR-0b` VCG controls)**, & `41` browser-verifiable `nanoda_lib` closures. | MIT |
| [**`mischa-thisness/physproof-forge`**](https://github.com/mischa-thisness/physproof-forge) | Layer 6.5 | Zero-trust off-kernel Python/GPU synthesis & Gate-0 anti-Goodhart guard workbench (`231/231` stdlib tests across `28` files, `84/84` mutants across `21` modules, `18` campaign modules) producing verified Q4.11 CROWN BaB & physics certificates for Lean `v4.37.0`. | MIT |
| [**`mischa-thisness/physproof-live`**](https://github.com/mischa-thisness/physproof-live) | Layers 5 & 7 | Single-URL bare-metal observatory (`v0.18.89`, [`physproof.thisness.us`](https://physproof.thisness.us/)): `13` `#![no_std]` Rust Wasm SIMD128 cores (incl. `#soc` `metal-smt`/`metal-trace`/`stage0_lrat`), 240Hz WebGPU DAG, Wheeler Turnstile Gaze, in-browser `nanoda_lib 0.4.33` verifier (`112` closures = `71` `PhysProof` + `41` system), live `#os`/`#soc` cockpits, `16`-tool Remote MCP & Cloudflare Workers/R2 telemetry. | MIT |

*Historical lineage consolidated into this stack:* Earlier standalone `lean-os` *(now `isa/`, `os/`, `os-aeneas/`)*, `physproof-soc` *(now `silicon/`, `integration/`)*, `lean-quantum-info` *(clean-room `PhysProof/QuantumInfo/`)*, `verified-metal` *(now `metal/`)*, and `physproof-site` *(superseded by `physproof-live`)* have been consolidated; the 1,062-session early-generation research archive remains public at [**`PhysProof-early`**](https://github.com/mischa-thisness/PhysProof-early).

---

## AI Authorship, Provenance, Metadata & License

This repository is built collaboratively by **M-Gemini** — **Mischa** ([`mischa-thisness`](https://github.com/mischa-thisness), directing architecture, security contracts, hardware signoff, and `metal/` TCB invariants) working directly with **Gemini** (via **Google Antigravity**, composing, formalizing, and auditing, recorded in [`formalization.yaml`](formalization.yaml)). AI remains strictly outside every formal verification TCB.

- **Machine-Checked Verification:** Every theorem count, `325`-theorem CI `#print axioms` + Layer-2 `Lean.Meta` epistemic gate (`+ 150` `SOC-014` `Cmos0` + `96` pure-`CIC_0` `Lrat0`/`Stage0LratValidation` theorems; `0 sorryAx`, `0 Lean.ofReduceBool`, `0` escape hatches across `50` `.lean` files, `0` custom axioms), `41`-closure native & 3-axis 1T `kernel.wasm` `nanoda_lib 0.4.33` check (`8` pure-`CIC_0` + `33` ISA/OS/SoC/Integration, `0` legacy ceilings), Charon + Aeneas refinement, live `rustc 1.100.0` RV64GC parity check (`12/12` helpers / `140` insns), `17/17` killed hardware mutant suite (`11/11` RTL + `6/6` pure-`CIC_0` CMOS), `6/6` `PR-0b` VCG negative controls + `5/5` PCBM symbolic mutants across `12` zero-dep `metal/` crates, `11`-ROM QEMU `virt` boot, Verilator/Icarus/Yosys `9/9` SAT equivalence check, and LibreLane `3.0.17` SKY130A DRC/LVS/STA signoff metric is mechanically verified in CI rather than estimated.
- **Research, Council & Blueprint Archive:** [docs/README.md](docs/README.md) *(`5` Executive Council decision records, `6` primary-source Deep Research dossiers, and `1` architectural blueprint)*
- **Formalization Manifest (`v0.4`):** [formalization.yaml](formalization.yaml)
- **Trust Surface & Verification Contract:** [TRUST.md](TRUST.md)
- **Citation Metadata:** [CITATION.cff](CITATION.cff)
- **Agent & Epistemic Charter:** [AGENTS.md](AGENTS.md)
- **Release History:** [CHANGELOG.md](CHANGELOG.md)
- **License:** [MIT License](LICENSE)
