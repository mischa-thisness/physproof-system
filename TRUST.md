# Trust Surface & Verification Contract (`physproof-system`)

**PhysProof System** (`mischa-thisness/physproof-system`, Layers 1–4) enforces an explicit three-tier trust boundary across its 4-package zero-Mathlib core (`isa/`, `os/`, `silicon/`, `integration/`) and isolated `os-aeneas/` package. Every formal claim, external SAT check, and physical TCB assumption is paired below with its exact verification gate and mirrors `silicon/PhysProofSoC/SiliconScopeLedger.lean`.

## 1. Tier 1 — Lean 4 Kernel & Independent Rust Verification

| Component | Scope & Guarantee | Automated Verification Gate |
| :--- | :--- | :--- |
| **Toolchain & Diamond Parity** | `leanprover/lean4:v4.36.0` byte-identical across root and all 5 sub-packages; strict zero-Mathlib core (`isa/`, `os/`, `silicon/`, `integration/`); zero `os/` dependency in `silicon/` | `.github/workflows/ci-os.yml`, `.github/workflows/ci-silicon.yml`, `.github/workflows/ci-proofs.yml` |
| **Standard Logic Axioms Only** | Strict `{propext, Classical.choice, Quot.sound}` across all `260` CI-gated theorems (`204` core OS/ISA + `13` Aeneas + `39` SoC/Integration + `4` `Custom0Lowering`; `0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms) | `#print axioms` CI gates in `ci-os.yml` (core + Aeneas), `ci-silicon.yml` (`soc_loop.py` + `Custom0Lowering`) |
| **Escape-Hatch Ratchet (Strictly `0`)** | **0** `implemented_by`, **0** `csimp`, **0** `@[extern]`, **0** Lean `unsafe`, **0** `debug.skipKernelTC`, **0** `trustedArith`, **0** `native_decide` across all 5 packages (`41` `.lean` files) | `python3 scripts/check_trust_surface.py --self-test` in `ci-os.yml` & `ci-silicon.yml` |
| **Independent Rust Kernel (`nanoda_lib 0.4.33`) + 3-Axis Browser Wasm Gate** | Reproducible `lean4export 3.1.0` NDJSON closures (`29` system / `32` merged) exported from `isa/`, `os/`, `silicon/`, and `integration/`, independently typechecked in CI by BOTH native `nanoda_lib 0.4.33` (`scripts/nanoda-verify/`) AND isolated single-threaded `kernel.wasm` (`scripts/nanoda-wasm/` + `scripts/wasm_verify_gate.mjs`, enforcing raw `<= 25 MiB` / warn `> 22 MiB`, peak 1T RAM `<= 256 MB`, 1T verify `<= 5,000 ms`, with strictly 4 pinned pre-Phase-1 legacy ceilings) | `python3 scripts/export_proofs.py` & `.github/workflows/ci-proofs.yml` |
| **Adversarial Hardware, CT & Superopt Mutants** | Mandatory failing RTL security & CT mutants (`silicon/PhysProofSoC/Mutants/Mutant01..Mutant10`, incl. `Mutant10_RtlCtEarlyExitMul`) plus kernel-rejected CT, C-ABI frame, and superoptimizer equivalence mutants (`PhysProofISA.ConstTime`, `SuperoptEquiv.lean`, `SuperoptCerts.lean`) | `silicon/scripts/soc_loop.py` (`10/10` killed) & `ci-os.yml` |
| **Compile-Time Silicon Scope Ledger** | Compile-time verified 11-entry ledger (`SOC-001`..`SOC-011`, incl. `RtlConstTime`) and 18-edge theory-to-silicon chain (`chain_count_exact`, `chain_theorems_exist_in_env`) | `silicon/PhysProofSoC/SiliconScopeLedger.lean` & `integration/PhysProofSystem/EmitMain.lean` |

## 2. Tier 2 — External Equivalence, Compiler & Emulation Gates (Outside Lean Kernel)

| Tool / Artifact | What It Checks | Trust Boundary Note |
| :--- | :--- | :--- |
| **Yosys Formal LEC (`yosys equiv`)** | Gate-level equivalence between emitted Verilog-2005 (`silicon/rtl/physproof_soc.v`) and synthesized ECP5/SKY130 netlists (`8/8` modules `proved_equiv`, `SOC-007`) | Checked by Yosys SAT solver, outside the Lean 4 kernel |
| **Verilator `-Wall` & Icarus Verilog TB** | RTL lint cleanliness (5 top modules) and emitted Verilog gate testbench (`8/8` `RTL_TB_OK`) | Dynamic/lint verification of emitted Verilog |
| **Live `rustc 1.100.0` Binary Parity** | `os/scripts/extract_rustc_rv64.py` extracts real `riscv64gc-unknown-none-elf` machine words from compiled ELF64 objects and verifies byte-for-byte parity against the word lists universally proved in `RustcValidation.lean` & `RustcCryptoValidation.lean` | Eliminates `rustc`/LLVM codegen trust for validated pure helpers; does not validate unextracted trap-vector glue |
| **Charon + Aeneas Refinement (`os-aeneas/`)** | Functional refinement between Aeneas-translated Rust firmware (`PhysProofOS.Firmware`) and ISA/OS specs (`13` theorems in `FirmwareRefinement.lean`) | Isolated package (`os-aeneas/`) keeping Aeneas/Mathlib out of the zero-Mathlib core |
| **Offline RV64I Superoptimizer (`os/scripts/rv64_superopt_search.py`)** | Template-guided offline enumerative search synthesizing shorter branchless CT kernels (`64 -> 35` insns across 5 live `rustc 1.100.0` kernels, `-45.3%`) and emitting standalone pure-Lean 4 proofs (`SuperoptCerts.lean`) + QEMU `virt` self-test ELF (`boot_superopt_certs.elf` -> `SOPT_OK`) | Zero solver/search trust in Lean: every accepted candidate is independently proved in the Lean 4 kernel (`0 sorryAx`, `0 bv_decide`, `0 ofReduceBool`) |
| **QEMU `virt` Bare-Metal Boot (`9` ROMs)** | Executes static ELF64-wrapped verified ROM images (`os/scripts/emit_roms.py` + `rv64_superopt_search.py`) and checks exact UART outputs (`OK`, `PMP_OK`, `SYS_OK`, `IPC_MAC_REJ_MMU_OK`, `SOPT_OK`) | ELF64 header wrappers and QEMU emulator sit outside Lean; ROM instruction words themselves are proved inside Lean |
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
- **Microarchitectural Speculation / Cache / Power Side Channels:** Hoisted `isa/PhysProofISA/ConstTime.lean` and `silicon/PhysProofSoC/RtlConstTime.lean` certify architectural and cycle-accurate digital RTL timing/control/bus-address noninterference (instruction fetch PC, FSM phase, decoded ALU/`custom-0` control, effective memory bus address, `div`/`rem` operands, `jalr` targets) under M-mode ROM execution (`pmpcfg0 = 0#64`) on a non-speculative, cacheless 4-phase RV64 FSM. Hamming switching counters (`erasureDelta`/`toggleDelta`), internal M-mode Vault read-data bus values (`vaultRdataBus`), out-of-order speculation, data-memory-dependent prefetchers, and analog EM/DPA power side channels remain explicitly outside formal proof.
