# Trust Surface & Verification Contract (`physproof-system`)

> **Schema:** `TRUST-SCHEMA-v1` · **Repo:** `mischa-thisness/physproof-system` · **Layer:** Layers 1–4 (Zero-Mathlib RV64IMW ISA, Stage-3 Sv39 Microkernel, Pure-`CIC_0` CMOS0 Spine, 4-Phase RTL & SKY130A Silicon) · **Status:** `ACTIVE` · **License:** `MIT`

**PhysProof System** enforces a stratified trust boundary across its 4-package zero-Mathlib core (`isa/`, `os/`, `silicon/`, `integration/`) and isolated `os-aeneas/` package. Human-ratified **Tier A** monotonic safety ratchets never weaken under automation; **Tier B** inventory pins mirror `silicon/PhysProofSoC/SiliconScopeLedger.lean` and `scripts/export_proofs.py` and are enforced offline by `Gate 15`.

---

## 1. Tier A — Constitutional Monotonic Safety Ratchets (Human-Ratified)

Automation (`--stamp-trust`) **never** edits or relaxes this block.

<!-- BEGIN TRUST-RATCHETS -->
| Ratchet Key | Op | Bound | Enforcing Gate |
| :--- | :---: | :---: | :--- |
| `forbidden_escape_hatches` | `==` | `0` | `scripts/check_trust_surface.py --self-test` + `ci-os.yml` / `ci-silicon.yml` / `ci-proofs.yml` |
| `native_decide_ceiling` | `==` | `0` | `scripts/check_trust_surface.py --self-test` |
| `bv_decide_total` | `<=` | `8` | Strictly Stage-1 bitvector helpers in `Rv64Isa.lean` (`3`) + `BootProof.lean` (`5`); `0` in `Stage3Sv39Ipc`, `Superopt*`, `silicon/`, `integration/` |
| `silicon_scope_entries` | `>=` | `14` | `SiliconScopeLedger.ledger_count_exact` (`SOC-001..SOC-014`) |
| `hardware_mutants_killed` | `>=` | `17` | `silicon/scripts/soc_loop.py` (`11/11` RTL) + `CmosMutants0.all_six_cmos_mutants_killed` (`6/6` CMOS) |
| `system_closures` | `>=` | `39` | `scripts/export_proofs.py` (`6` `cmos0_*` + `33` ISA/OS/SoC/Integration) + `scripts/headline_signature_pins.json` |
| `verified_closures` | `>=` | `85` | Merged `physproof-live/public/data/proofs.json` (`46` `PhysProof` + `39` `system`) |
| `zero_mathlib_core` | `==` | `true` | Strict 4-package diamond (`isa/`, `os/`, `silicon/`, `integration/`) — `CNL-20261207-D1C5` |
<!-- END TRUST-RATCHETS -->

---

## 2. Tier B — Machine-Stamped Inventory Pins

<!-- BEGIN TRUST-PINS -->
| Pin Key | Value | Primary Source |
| :--- | :--- | :--- |
| `pinned_sha` | `12df9c37b44bc184855619cfa6e576f1b86fc5d6` | `physproof-system` `HEAD` |
| `toolchain` | `leanprover/lean4:v4.37.0` | `lean-toolchain` (identical across root + 5 sub-packages) |
| `lean_files` | `50` | `scripts/check_trust_surface.py` (incl. `Lrat0.lean` & `Stage0LratValidation.lean`) |
| `forbidden_escape_hatches` | `0` | `scripts/check_trust_surface.py --self-test` |
| `native_decide_hits` | `0` | `scripts/check_trust_surface.py --self-test` |
| `bv_decide_hits` | `8` | `isa/PhysProofISA/Rv64Isa.lean:1040,1045,1050` (`3`) + `os/PhysProofOS/BootProof.lean:122,128,413,420,429` (`5`) |
| `silicon_scope_entries` | `14` | `silicon/PhysProofSoC/SiliconScopeLedger.lean` (`SOC-001..SOC-014`) |
| `cmos0_theorems` | `111` | `silicon/PhysProofSoC/Cmos0.lean` (pure `CIC_0` `{}`) |
| `cmos_mutants_theorems` | `16` | `silicon/PhysProofSoC/CmosMutants0.lean` (`6/6` CMOS mutants killed) |
| `cmos_bridge_theorems` | `23` | `silicon/PhysProofSoC/CmosBridge.lean` (`4` cross-layer refinement headlines) |
| `rtl_mutants_killed` | `11` | `silicon/PhysProofSoC/Mutants/Mutant01..Mutant11` |
| `cmos_mutants_killed` | `6` | `silicon/PhysProofSoC/CmosMutants0.lean` |
| `hardware_mutants_killed` | `17` | `11` RTL + `6` CMOS (`17/17` fail-closed) |
| `system_closures` | `41` | `scripts/export_proofs.py` + `Lrat0`/`Stage0LratValidation` (`8` pure-`CIC_0` [`6` `cmos0_*` + `2` Stage-0 LRAT] + `33` ISA/OS/SoC/Integration) |
| `verified_closures` | `112` | Merged `proofs.json` (`71` `PhysProof` + `41` `system`) |
| `wasm_roms` | `8` | Interactive browser `riscv.wasm` ROMs in `physproof-live/public/data/lean-os.json` |
| `ledger_roms` | `10` | Boot ROM entries audited in `SiliconScopeLedger.lean` (`SOC-005`) |
| `qemu_roms` | `11` | Full QEMU `virt` CI ELF64 boot images (incl. `boot_superopt_rom_splice.bin`) |
<!-- END TRUST-PINS -->

---

## 3. Four-Stratum Epistemic & TCB Matrix

| Stratum | Axiom / Trust Basis | Scope in `physproof-system` | Automated Verification Gate |
| :--- | :--- | :--- | :--- |
| **Stratum 0 — Pure `CIC_0` (`{}`)** | Strictly `0` axioms, `0` `Quot`, `0` `opaque`, `0` `sorry` | `Cmos0` transistor static-discipline & 4-valued switch lattice spine, `CmosMutants0` (`6/6` killed CMOS mutants), `CmosBridge` refinement headlines, and `6/6` `cmos0_*` `mobile_instant` browser Wasm closures (`SOC-014`) | Lean 4 kernel + `scripts/export_proofs.py` (`audit_tier: zero_axiom`) + `nanoda_lib 0.4.33` native & `kernel.wasm` |
| **Stratum 1 — Standard Lean CIC (Zero-Mathlib Core)** | `{propext, Classical.choice, Quot.sound}` only (`0 sorryAx`, `0 native_decide`, `0` custom axioms) | All ISA, OS, SoC RTL, constant-time, superoptimizer certificate (`0 bv_decide`), and integration theorems across `isa/`, `os/`, `silicon/`, `integration/`, plus isolated `os-aeneas/` | `#print axioms` CI gates + 3-layer indigenous epistemic gate (`ndjson_signature_gate.py`, `epistemic_gate_core.lean`, concrete non-vacuity witnesses) |
| **Stratum 2 — Kernel-Checked Certificates & External Equivalence** | LRAT-checked Stage-1 `bv_decide` strictly capped at `<= 8` sites (`Rv64Isa.lean:1040,1045,1050` + `BootProof.lean:122,128,413,420,429`; **`0`** in `Stage3Sv39Ipc` and **`0`** in `Superopt*`), independent `nanoda_lib 0.4.33` Wasm 3-axis gate (`<= 25 MiB` raw, `<= 256 MB` 1T RAM, `<= 5,000 ms`, `0` legacy pins), Yosys `equiv` (`SOC-007`), live `rustc` binary parity, Verilator/Icarus TB, and QEMU `virt` boot | Eliminates `rustc`/LLVM codegen trust for validated pure helpers and checks emitted Verilog-2005 equivalence against ECP5/SKY130 gate netlists (`yosys equiv` sits outside Lean kernel) | `scripts/export_proofs.py`, `silicon/scripts/soc_loop.py`, `os/scripts/extract_rustc_rv64.py`, `ci-proofs.yml` |
| **Stratum 3 — Explicit Physical & Side-Channel TCB (`SOC-008`)** | Explicitly outside formal proof | LibreLane `3.0.17` / OpenROAD P&R, Magic DRC, Netgen LVS, OpenSTA on `sky130_fd_sc_hd`, analog SPICE PDEs, foundry lithography, analog ring-oscillator TRNG entropy (requires NIST SP 800-90B on silicon/FPGA), voltage/clock fault injection, Hamming switching counters (`erasureDelta`/`toggleDelta`), internal M-mode `vaultRdataBus`, speculation/caches, and analog EM/DPA power side channels | Documented explicitly in `SOC-008` (`SiliconScopeLedger.lean`); never conflated with digital RTL noninterference (`SOC-006`, `SOC-011..013`) |

---

## 4. Exact `bv_decide` Confinement & Three-Way ROM Taxonomy

- **Exact `bv_decide` Confinement (`<= 8` sites, Stage-1 only):**
  - `isa/PhysProofISA/Rv64Isa.lean` lines `1040`, `1045`, `1050` (`3` sites)
  - `os/PhysProofOS/BootProof.lean` lines `122`, `128`, `413`, `420`, `429` (`5` sites)
  - Strictly **`0`** `bv_decide` sites in `PhysProofOS.Stage3Sv39Ipc`, `PhysProofOS.SuperoptEquiv`, `PhysProofOS.SuperoptCerts`, `PhysProofOS.SuperoptRomSplice`, `PhysProofOS.SuperoptCryptoCerts`, `silicon/`, and `integration/`.
- **Three-Way Verified ROM Disambiguation (Zero Count Confusion):**
  - **Interactive Browser Wasm ROMs (`wasm_roms`):** Emulated byte-identically inside `physproof-live/public/riscv.wasm` via `public/data/lean-os.json` (`baseline`, `superopt`, `isolation`, `isolation_superopt`, `microkernel`, `microkernel_superopt`, `stage3_baseline`, `stage3_superopt`).
  - **Silicon Scope Ledger ROMs (`ledger_roms`):** Boot ROM corpus referenced in `SiliconScopeLedger.lean` (`SOC-005`).
  - **QEMU `virt` CI Boot Images (`qemu_roms`):** Static ELF64-wrapped bare-metal boot targets verified in QEMU CI (including `boot_superopt_rom_splice.bin` and superopt/CEGIS UART suites).

---

## 5. Escape-Hatch, Supply-Chain & Zero-Mathlib Core Gates

- **Escape-Hatch & Dual-Kernel Orthogonality (`scripts/check_trust_surface.py --self-test`):** Enforces strictly `0` `implemented_by`, `csimp`, `@[extern]`, `unsafe`, `enableInitializersExecution`, `debug.skipKernelTC`, `trustedArith`, `native_decide`, `prelude` directives (bare / `module prelude` / BOM), `mkEmptyEnvironment` / `Kernel.Environment` / `toKernelEnv`, direct `Lean.ofReduceBool`/`ofReduceNat`/`trustCompiler`, `addDeclCore`/`doCheck := false`/`setEnv`/`sorryAx`, and fail-closed `CNL-20261209-F1FD` supply-chain/copyleft deny-list (`0` `NoCompiler`, `SpecFloat.lean`, `rustc_private`, `LGPL`, `GPL`). Lean `v4.37.0` closes `#17054` (`leanchecker --from-export` partial-declaration bypass) and `#17051` (`lake comparator --paranoid` `Expr.lit` axiom bypass), while `PRELUDE_HEADER_RE` plus orthogonal `nanoda_lib 0.4.33` replay continue to neutralize `lean4#17202` (`Bool.true` empty-env universe-level fast-path patched post-`v4.37.0` tag) alongside upstream `nanoda_lib` advisories `#94`–`#96` and `#100`–`#101`.
- **Zero-Mathlib Core Diamond (`CNL-20261207-D1C5` Option `2A`):** `isa/`, `os/`, `silicon/`, and `integration/` remain permanently zero-Mathlib (`silicon/` never imports `os/`; `os-aeneas/` stays strictly isolated). Any real-analysis or IEEE-754 hardware bridge belongs in Layer 6 `PhysProof` (`LandauerSiliconBridge` pattern) or an isolated side package.
- **Canonical 39-Key Export Reconciliation (`scripts/export_proofs.py`):** Excludes `cmos0_` from base PhysProof entries (preventing duplicate merges), preserves `zero_axioms: true` and `wasm_profile: "mobile_instant"` on all pure-`CIC_0` closures, pins every `target_type_sha256` and `target_type_cone_sha256` in `scripts/headline_signature_pins.json`, and orders merged `proofs.json` deterministically as `[PhysProof] + [cmos0_*] + [system]`.

---

## 6. Consolidated Bare-Metal Commercial Silicon Subsystem (`metal/`, `CNL-20261220-BC75`)

Per unanimous Executive Council Decision [`CNL-20261220-BC75`](docs/council/CNL-20261220-BC75_verified_metal_consolidation.md) (grounded in [`DR-20261220-1C48`](docs/research/DR-20261220-1C48_verified_metal_physproof_synthesis.md)), the former standalone `verified-metal` crate stack is consolidated directly under `metal/` in a **4-way mechanical TCB topology** enforced on every push by `scripts/check_trust_surface.py` and path-filtered `.github/workflows/ci-metal.yml` (`0` external crates.io/git dependencies, `0` `metal/tcb/ -> metal/{experimental,synth,integration}/` edges, `#![no_std]` on all `metal/tcb/` crates, `#![forbid(unsafe_code)]` on all non-MMIO `metal/tcb/` library crates):

| Directory | Maturity Stratum | In TCB? | Crates | Honest Scope & Isolation Contract |
| :--- | :---: | :---: | :--- | :--- |
| **`metal/tcb/`** | **`E1`** (QEMU Hardware PMP) | **Yes** | `stage0-lrat-check`, `vm-pcbm-format`, `vm-isa-rv64`, `vm-stage0` | Hardware-enforced locked NAPOT PMP (`L=1`, W^X) + `mret`/ECALL + 100-tick flight controller on QEMU `virt`, with `PR-0b` RV64 VCG CFG-join / signed-`Lb` / full-width monotonic `BLTU` fixes, strict `cap_flags` equality, and `UNIMP` code-tail trap fill. Imperative Rust VCG is not yet Lean-verified (Lean RV64 VCG is P1). |
| **`metal/experimental/`** | **`E0`** (Prototype Unisolated) | **No** | `vm-isa-aarch64`, `vm-stage0-aarch64`, `vm-isa-x86_64`, `vm-stage0-x86_64` | Quarantined non-TCB prototypes: AArch64 runs an MMU-off EL2→EL0 UART stub (`0` Stage-2/DART/SMMUv3); x86-64 runs a Ring-0 Rust software interpreter over `.bss` `GUEST_RAM` (`0` VMX/EPT/VT-d). |
| **`metal/synth/`** | **Untrusted Synth** | **No** | `metal-smt`, `vmt-format`, `vm-trace-learn` | Untrusted QF_ABV + LRAT synthesizer (`100k/100k` vs Z3 5.5.0; AIG/array lowering uncertified) and Active L* + Interleaved BBC learner over 5 QEMU qtest device models. |
| **`metal/integration/`** | **Test Harness** | **No** | `vm-integration` | Cross-crate integration & flight harness (`cartpole4d_rv64im.pcbm`, `quadrotor6d_rv64im.pcbm`). |

- **Physical Commercial Silicon Stratum-3 Contract:** Commercial off-the-shelf silicon remains explicitly subject to physical microarchitectural leakage (e.g., GhostWrite on T-Head C910, GoFetch DMP on Apple Silicon) outside formal ISA/PMP guarantees until physical board telemetry (`E2`/`E3`) is attested.
