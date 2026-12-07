# Trust Surface & Verification Contract (`physproof-system`)

**PhysProof System** (`mischa-thisness/physproof-system`, Layers 1–4) enforces an explicit three-tier trust boundary across its 4-package zero-Mathlib core (`isa/`, `os/`, `silicon/`, `integration/`) and isolated `os-aeneas/` package. Every formal claim, external SAT check, and physical TCB assumption is paired below with its exact verification gate and mirrors `silicon/PhysProofSoC/SiliconScopeLedger.lean`.

## 1. Tier 1 — Lean 4 Kernel & Independent Rust Verification

| Component | Scope & Guarantee | Automated Verification Gate |
| :--- | :--- | :--- |
| **Toolchain & Diamond Parity** | `leanprover/lean4:v4.36.0` byte-identical across root and all 5 sub-packages; strict zero-Mathlib core (`isa/`, `os/`, `silicon/`, `integration/`); zero `os/` dependency in `silicon/` | `.github/workflows/ci-os.yml`, `.github/workflows/ci-silicon.yml`, `.github/workflows/ci-proofs.yml` |
| **Standard Logic Axioms Only** | Strict `{propext, Classical.choice, Quot.sound}` across all CI-gated theorems (`0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms) | `#print axioms` CI gates in `ci-os.yml` (core + Aeneas), `ci-silicon.yml` (`soc_loop.py` + `Custom0Lowering`) |
| **Escape-Hatch Ratchet (Strictly `0`)** | **0** `implemented_by`, **0** `csimp`, **0** `@[extern]`, **0** Lean `unsafe`, **0** `debug.skipKernelTC`, **0** `trustedArith`, **0** `native_decide` across all 5 packages | `python3 scripts/check_trust_surface.py --self-test` in `ci-os.yml` & `ci-silicon.yml` |
| **Independent Rust Kernel (`nanoda_lib 0.4.33`)** | Reproducible `lean4export 3.1.0` NDJSON closures exported from `isa/`, `os/`, `silicon/`, and `integration/`, independently typechecked by upstream `nanoda_lib 0.4.33` (`scripts/nanoda-verify/`) in CI and client-side in `physproof.thisness.us` (`kernel.wasm`, `<250 ms`) | `python3 scripts/export_proofs.py` & `.github/workflows/ci-proofs.yml` |
| **Adversarial Hardware & CT Mutants** | Mandatory failing RTL security mutants (`silicon/PhysProofSoC/Mutants/Mutant01..Mutant09`) plus kernel-rejected constant-time and equivalence mutants (`ConstTime.lean`, `SuperoptEquiv.lean`) | `silicon/scripts/soc_loop.py` (`9/9` killed) & `ci-os.yml` |
| **Compile-Time Silicon Scope Ledger** | Compile-time verified 10-entry ledger (`SOC-001`..`SOC-010`) and 16-edge theory-to-silicon chain (`chain_count_exact`, `chain_theorems_exist_in_env`) | `silicon/PhysProofSoC/SiliconScopeLedger.lean` & `integration/PhysProofSystem/EmitMain.lean` |

## 2. Tier 2 — External Equivalence, Compiler & Emulation Gates (Outside Lean Kernel)

| Tool / Artifact | What It Checks | Trust Boundary Note |
| :--- | :--- | :--- |
| **Yosys Formal LEC (`yosys equiv`)** | Gate-level equivalence between emitted Verilog-2005 (`silicon/rtl/physproof_soc.v`) and synthesized ECP5/SKY130 netlists (`8/8` modules `proved_equiv`, `SOC-007`) | Checked by Yosys SAT solver, outside the Lean 4 kernel |
| **Verilator `-Wall` & Icarus Verilog TB** | RTL lint cleanliness (5 top modules) and emitted Verilog gate testbench (`8/8` `RTL_TB_OK`) | Dynamic/lint verification of emitted Verilog |
| **Live `rustc 1.100.0` Binary Parity** | `os/scripts/extract_rustc_rv64.py` extracts real `riscv64gc-unknown-none-elf` machine words from compiled ELF64 objects and verifies byte-for-byte parity against the word lists universally proved in `RustcValidation.lean` & `RustcCryptoValidation.lean` | Eliminates `rustc`/LLVM codegen trust for validated pure helpers; does not validate unextracted trap-vector glue |
| **Charon + Aeneas Refinement (`os-aeneas/`)** | Functional refinement between Aeneas-translated Rust firmware (`PhysProofOS.Firmware`) and ISA/OS specs (`13` theorems in `FirmwareRefinement.lean`) | Isolated package (`os-aeneas/`) keeping Aeneas/Mathlib out of the zero-Mathlib core |
| **QEMU `virt` Bare-Metal Boot (`8` ROMs)** | Executes static ELF64-wrapped verified ROM images (`os/scripts/emit_roms.py`) and checks exact UART outputs (`OK`, `PMP_OK`, `SYS_OK`, `IPC_MAC_REJ_MMU_OK`) | `emit_roms.py` ELF64 header wrapper and QEMU emulator sit outside Lean; ROM instruction words themselves are proved inside Lean |
| **`emit_soc` Verilog Emitter (`integration/`)** | Pretty-prints verified `RtlIr` ASTs to `silicon/rtl/physproof_soc.v` | Thin syntactic emitter bridged to gate netlists via Tier-2 Yosys LEC + Icarus TB |

## 3. Zero-Mathlib Core Boundary (`CNL-20261207-D1C5` Option `2A` Lock)

Layers 1–4 (`isa/`, `os/`, `silicon/`, `integration/`) are permanently locked to **zero-Mathlib MIT integer/`BitVec` Lean 4** to preserve `<250 ms` browser `nanoda_lib` Wasm32 verification, fast GitHub Actions CI, and zero diamond conflicts with Layer 6 `PhysProof`:

| Package / Layer | Mathlib Allowed? | Verified Numeric / External-Dep Policy |
| :--- | :---: | :--- |
| **`isa/`, `os/`, `silicon/`, `integration/`** | **No (Strictly `0`)** | Integer/`BitVec` (`RV64IMW + Zicsr + Sv39 + 8-PMP + custom-0`); **no** `FloatLib`/`SymLean`/`PDEAtlas`/`BlowupZoo` deps (`FloatLib` audit `DR-20261207-LPDE` / `CNL-20261207-D1C5`: `0/2,312` zero-Mathlib IEEE-754 files, `0` formal theorems in pure-core `P3109`/`Posit` `KernelPath`, `10× @[csimp]` in `Numerics/Kernel/Z.lean`) |
| **`os-aeneas/` (Isolated Side Package)** | Isolated (`aeneas` only) | Quarantined outside core diamond; never imported by `isa/`, `os/`, `silicon/`, or `integration/` |
| **Future Real / IEEE-754 Hardware Bridges** | Layer 6 or Side Package Only | Any future `BitVec ↔ ℝ` or FPU specification lives in Layer 6 `PhysProof` (`LandauerSiliconBridge` pattern) or an isolated `os-aeneas`-style side package — never inside the core diamond |

## 4. Tier 3 — Explicit Physical & Side-Channel TCB (`SOC-008`)

The following layers lie **explicitly outside formal proof**:
- **Open-Silicon Physical Implementation:** LibreLane `3.0.17` / OpenROAD placement & routing, Magic DRC, Netgen LVS, and OpenSTA timing on `sky130_fd_sc_hd` (`tt_um_physproof_guard`).
- **Foundry & Analog Hardware:** Silicon lithography, analog ring-oscillator TRNG entropy (requires empirical NIST SP 800-90B validation on real silicon/FPGA), voltage/clock fault injection, and analog EM/DPA power side channels.
- **Microarchitectural Speculation / Cache Side Channels:** `ConstTime.lean` certifies architectural trace noninterference (branch targets, load/store addresses, `div`/`rem` operands, `jalr` targets) under a non-speculative, non-DMP RV64 model; out-of-order speculation and data-memory-dependent prefetchers are explicitly outside scope.
