# Trust Surface & Verification Contract (`physproof-system`)

> **Schema:** `TRUST-SCHEMA-v1` · **Repo:** `mischa-thisness/physproof-system` · **Layer:** Layers 1–4 (Zero-Mathlib RV64 ISA model, Stage-3 Sv39 Microkernel, Pure-`CIC_0` CMOS0 Spine, 4-Phase SoC core model, Verilog tiles & SKY130A demo tile) · **Status:** `ACTIVE` · **License:** `MIT`

**PhysProof System** enforces a stratified trust boundary across its 4-package zero-Mathlib core (`isa/`, `os/`, `silicon/`, `integration/`) and isolated `os-aeneas/` package. Human-ratified **Tier A** monotonic safety ratchets never weaken under automation; **Tier B** inventory pins mirror `silicon/PhysProofSoC/SiliconScopeLedger.lean` and `scripts/export_proofs.py` and are enforced offline by `Gate 15` (`scripts/gate15_trust_parity.py` in `physproof-live`).

---

## 1. Tier A — Constitutional Monotonic Safety Ratchets (Human-Ratified)

Automation (`scripts/extract_physproof.py --stamp-trust` in `physproof-live`) **never** edits or relaxes this block.

<!-- BEGIN TRUST-RATCHETS -->
| Ratchet Key | Op | Bound | Enforcing Gate |
| :--- | :---: | :---: | :--- |
| `forbidden_escape_hatches` | `==` | `0` | `scripts/check_trust_surface.py --self-test` + `ci-os.yml` / `ci-silicon.yml` / `ci-proofs.yml` |
| `native_decide_ceiling` | `==` | `0` | `scripts/check_trust_surface.py --self-test` |
| `bv_decide_total` | `<=` | `0` | All `8/8` legacy Stage-1 sites retired (`Rv64Isa.lean` `3` + `BootProof.lean` `5`) to pure kernel `decide`/`rw` proofs + independently co-anchored via `Ethos 0.3.0` (`8/8` strict `correct`) & `Carcara 1.2.0` (`8/8`) |
| `silicon_scope_entries` | `>=` | `15` | `SiliconScopeLedger.ledger_count_exact` (`SOC-001..SOC-015`) |
| `hardware_mutants_killed` | `>=` | `21` | `silicon/scripts/soc_loop.py` (`15/15` RTL) + `CmosMutants0.all_six_cmos_mutants_killed` (`6/6` CMOS) |
| `system_closures` | `>=` | `44` | `scripts/export_proofs.py` (`6` `cmos0_*` + `3` `PP-0260` pure-`CIC_0` + `35` ISA/OS/SoC/Integration) + `scripts/headline_signature_pins.json` |
| `verified_closures` | `>=` | `85` | Merged `physproof-live/public/data/proofs.json` (`135` merged live closures: `89` `PhysProof` + `46` `system`) |
| `metal_tcb_verifier_sloc` | `<` | `2500` | `scripts/check_trust_surface.py --self-test` across compiled `#![no_std]` Stage-0 PCC verifier crates (`vm-pcbm-format`, `vm-pcbm-auth`, `stage0-lrat-check`, `vm-isa-rv64`, `vm-stage0`) |
| `zero_mathlib_core` | `==` | `true` | Strict 4-package diamond (`isa/`, `os/`, `silicon/`, `integration/`) — `CNL-20261207-D1C5` |
<!-- END TRUST-RATCHETS -->

---

## 2. Tier B — Machine-Stamped Inventory Pins

The table is written by that script and describes the commit in `pinned_sha`, not the current one.

<!-- BEGIN TRUST-PINS -->
| Pin Key | Value | Primary Source |
| :--- | :--- | :--- |
| `pinned_sha` | `687cbd4fad11a6fc150630eeca0f548406d3a4dc` | `physproof-system` `HEAD` |
| `toolchain` | `leanprover/lean4:v4.37.0` | `lean-toolchain` (identical across root + 5 sub-packages) |
| `lean_files` | `70` | `scripts/check_trust_surface.py` |
| `forbidden_escape_hatches` | `0` | `scripts/check_trust_surface.py --self-test` |
| `native_decide_hits` | `0` | `scripts/check_trust_surface.py --self-test` |
| `bv_decide_hits` | `0` | All `8/8` legacy sites in `Rv64Isa.lean` + `BootProof.lean` permanently retired (`0` `Lean.ofReduceBool` / `0` `Lean.trustCompiler`) |
| `silicon_scope_entries` | `15` | `silicon/PhysProofSoC/SiliconScopeLedger.lean` (`SOC-001..SOC-015`) |
| `cmos0_theorems` | `111` | `silicon/PhysProofSoC/Cmos0.lean` (pure `CIC_0` `{}`) |
| `cmos_mutants_theorems` | `16` | `silicon/PhysProofSoC/CmosMutants0.lean` (`6/6` CMOS mutants killed) |
| `cmos_bridge_theorems` | `23` | `silicon/PhysProofSoC/CmosBridge.lean` (`4` cross-layer refinement headlines) |
| `rtl_mutants_killed` | `15` | `silicon/PhysProofSoC/Mutants/Mutant01..Mutant15` |
| `cmos_mutants_killed` | `6` | `silicon/PhysProofSoC/CmosMutants0.lean` |
| `hardware_mutants_killed` | `21` | `15` RTL + `6` CMOS (`21/21` fail-closed) |
| `system_closures` | `46` | `scripts/export_proofs.py` (`44`: `6` `cmos0_*` + `3` `PP-0260` pure-`CIC_0` + `35` ISA/OS/SoC/Integration) + `2` `Lrat0` closures |
| `wasm_roms` | `9` | Interactive browser `riscv.wasm` ROMs in `physproof-live/public/data/lean-os.json` (incl. ROM #9 `pcc_wire_gate`) |
| `ledger_roms` | `10` | Boot ROM entries audited in `SiliconScopeLedger.lean` (`SOC-005`) |
| `qemu_roms` | `13` | Full QEMU `virt` CI ELF64 boot images (incl. `boot_isolation_rustc.bin`, `boot_superopt_rom_splice.bin` & ROM #9 `boot_pcc_wire_gate.bin`) |
<!-- END TRUST-PINS -->

---

## 3. Four-Stratum Epistemic & TCB Matrix

| Stratum | Axiom / Trust Basis | Scope in `physproof-system` | Automated Verification Gate |
| :--- | :--- | :--- | :--- |
| **Stratum 0 — Pure `CIC_0` (`{}`)** | Strictly `0` axioms, `0` `Quot`, `0` `opaque`, `0` `sorry` | `Cmos0` transistor static-discipline & 4-valued switch lattice spine, `CmosMutants0` (`6/6` killed CMOS mutants), `CmosBridge` refinement headlines (`6/6` `cmos0_*` `mobile_instant` browser Wasm closures, `SOC-014`), `Lrat0` & `Stage0LratValidation` (`2` LRAT closures), plus `PP-0260` `Q411MacTile` (`SOC-015`), `PccWireGate0` (ROM #9), and `Q411PcbmCompiler0` (`3` pure-`CIC_0` closures) | Lean 4 kernel + `scripts/export_proofs.py` (`audit_tier: zero_axiom`) + `nanoda_lib 0.4.33` native & `kernel.wasm` |
| **Stratum 1 — Standard Lean CIC (Zero-Mathlib Core)** | `{propext, Classical.choice, Quot.sound}` only (`0 sorryAx`, `0 native_decide`, `0` custom axioms) | All ISA, OS, SoC RTL, constant-time, superoptimizer certificate (`0 bv_decide`), and integration theorems across `isa/`, `os/`, `silicon/`, `integration/`, plus isolated `os-aeneas/` | `scripts/proof_gate.py` (axiom audit of every constant and kernel replay of every module) + `#print axioms` lists + `ndjson_signature_gate.py`, `epistemic_gate_core.lean` and non-vacuity witnesses |
| **Stratum 2 — Independent Non-Lean Co-Anchors & External Equivalence** | `0` `bv_decide` sites (`8/8` retired & independently verified via `Ethos 0.3.0` `8/8` strict `correct`, `Carcara 1.2.0` `8/8`, `CC0-1.0` `mm0-c -DBARE` `819`-LOC C `8/8`, and HOL4+CakeML `cake_lpr` `8/8`), hardened `nanoda_lib 0.4.33` + `con-ron` + `con-leche` Arena ([results](https://physproof.thisness.us/epistemic-manifest.json)), Yosys `equiv` (`SOC-007`), live `rustc` binary parity, and Verilator/Icarus TB | Eliminates `rustc`/LLVM codegen trust for validated pure helpers, retires `bv_decide` compiler trust to `0`, and re-checks the exported closures with a second kernel. `noetheron-core-bdag` only checks the structure and hashes of `.bdag` files. It does not type-check and is not a co-anchor | `scripts/export_proofs.py`, `silicon/scripts/soc_loop.py`, `os/scripts/extract_rustc_rv64.py`, `ci-proofs.yml` |
| **Models that are trusted, not checked** | Outside formal proof | The ISA model (`isa/`) is written by hand. It is compared step by step with the simulator of the official Sail model (`scripts/lockstep/`, in CI since 2026-12-24), which found only the differences listed in [`isa/DEVIATIONS.md`](isa/DEVIATIONS.md). `soc-wasm` and the emulator `vm-rv64-emu` are not connected to the Lean models by a proof; CI runs them in lockstep. The unshortened Stage-2 and Stage-3 kernel images are covered by a finite contract only. The SoC core exists as a Lean model only. Of the 15 emitted SoC/guard Verilog modules in `physproof_soc.v`, 8 are printed from the Lean IR (`pp_vault_gate`, `pp_pmp_lock_byte`, `pp_mac61_unit`, `pp_mac61_seq`, `pp_custom0_dec`, `pp_ct_mul_ctrl`, `pp_q411_mac_ctrl`, `pp_q411_mul16`) and 7 are hand-written text (`pp_q411_mac_tile`, `pp_popcount8`, `pp_landauer_counter`, `pp_pmp_entry`, `pp_pmp_firewall`, `pp_pmp_firewall8`, `tt_um_physproof_guard`). Their printer (`RtlIr.emitVerilogModule`) is not verified; by contrast, `Hdl.Module.verilog` for the three `Core64*` RV64IM cores is proved sound against our Lean IEEE 1364-2005 subset model (2-state (`0` and `1` only), definite starting values, reset as a separate step, unsigned right-hand sides; `VerilogSemantics.lean`, `VerilogPrinterSound.lean`, `Core64PrinterSound.lean`, about the emitted Lean strings, while equality with `pp_rv64im*.v` and Verilator behavior are checked by `core*_lockstep.py`). The `metal/` program gates are tested, not proved | Lean theorems carry over to hardware only where model and hardware agree. Partial checks: QEMU boots, lockstep runs, Icarus testbench, regression and fuzz tests |
| **Stratum 3 — Explicit Physical & Side-Channel TCB (`SOC-008`)** | Explicitly outside formal proof | LibreLane `3.0.17` / OpenROAD P&R, Magic DRC, Netgen LVS, OpenSTA on `sky130_fd_sc_hd`, analog SPICE PDEs, foundry lithography, analog ring-oscillator TRNG entropy (requires NIST SP 800-90B on silicon/FPGA), voltage/clock fault injection, Hamming switching counters (`erasureDelta`/`toggleDelta`), internal M-mode `vaultRdataBus`, speculation/caches, and analog EM/DPA power side channels | Documented explicitly in `SOC-008` (`SiliconScopeLedger.lean`); never conflated with digital RTL noninterference (`SOC-006`, `SOC-011..013`) |

---

## 4. Exact `bv_decide` Confinement & Three-Way ROM Taxonomy

- **Zero `bv_decide` Ratchet (`== 0` sites across all `.lean` files):**
  - All `8/8` former Stage-1 sites (`Rv64Isa.lean` `3` + `BootProof.lean` `5`) permanently retired to pure Lean 4 kernel proofs (`0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`) and independently verified via `Ethos 0.3.0` (`8/8` strict `correct`) and `Carcara 1.2.0` (`8/8`).
  - Strictly **`0`** `bv_decide` sites across `isa/`, `os/`, `silicon/`, and `integration/`.
- **Three-Way Verified ROM Disambiguation (Zero Count Confusion):**
  - **Interactive Browser Wasm ROMs (`wasm_roms` = `9`):** Emulated byte-identically inside `physproof-live/public/riscv.wasm` via `public/data/lean-os.json` (`baseline`, `superopt`, `isolation`, `isolation_superopt`, `microkernel`, `microkernel_superopt`, `stage3_baseline`, `stage3_superopt`, and ROM #9 `pcc_wire_gate`).
  - **Silicon Scope Ledger ROMs (`ledger_roms` = `10`):** Boot ROM corpus referenced in `SiliconScopeLedger.lean` (`SOC-005`).
  - **QEMU `virt` CI Boot Images (`qemu_roms` = `13`):** Static ELF64-wrapped bare-metal boot targets verified in QEMU CI (including `boot_isolation_rustc.bin`, `boot_superopt_rom_splice.bin`, `boot_pcc_wire_gate.bin`, and superopt/crypto-kernel UART suites).

---

## 5. Escape-Hatch, Supply-Chain & Zero-Mathlib Core Gates

- **Escape-Hatch & Dual-Kernel Orthogonality (`scripts/check_trust_surface.py --self-test`):** Enforces strictly `0` `implemented_by`, `csimp`, `@[extern]`, `unsafe`, `enableInitializersExecution`, `debug.skipKernelTC`, `trustedArith`, `native_decide`, `prelude` directives (bare / `module prelude` / BOM), `mkEmptyEnvironment` / `Kernel.Environment` / `toKernelEnv`, direct `Lean.ofReduceBool`/`ofReduceNat`/`trustCompiler`, `addDeclCore`/`doCheck := false`/`setEnv`/`sorryAx`, and fail-closed `CNL-20261209-F1FD` supply-chain/copyleft deny-list (`0` `NoCompiler`, `SpecFloat.lean`, `rustc_private`, `LGPL`, `GPL`). Lean `v4.37.0` closes `#17054` (`leanchecker --from-export` partial-declaration bypass) and `#17051` (`lake comparator --paranoid` `Expr.lit` axiom bypass), CI `lake build` runs of the four core packages are wrapped in `bwrap --unshare-net` (`scripts/run_bwrap_lake.sh`, mitigating `InitAttr.lean:241`), and `PRELUDE_HEADER_RE` plus pre-flight-hardened `nanoda_lib 0.4.33` + `con-ron --verified` replay neutralize `lean4#17202` and `nanoda_lib` `#94`–`#96`, `#100`–`#102`.
- **Proof Gate (`scripts/proof_gate.py`):** The escape-hatch check above is a text scan and can be evaded. The proof gate checks the compiled modules: it follows the stored terms of every constant in `isa/`, `os/`, `silicon/` and `integration/` to their axioms, rejects `unsafe`, `partial` and `opaque` constants, and has the Lean kernel replay every declaration (`leanchecker`). `scripts/test_proof_gate.py` keeps a set of forged proofs that it must reject. `os-aeneas/` needs Mathlib and is not covered.
- **Arithmetic Gate (`scripts/arithmetic_gate.py`):** Lean kernels compute `Nat.add`, `Nat.mul` and twelve other functions by name, and never look at how a file defines them. The native verifier and `kernel.wasm` share this shortcut, so for a file from an untrusted source "0 axioms" is not enough: a closure with a fake `Nat.add` proves `0 = 2`. In Lean sources this was already blocked by the ban on `prelude` headers and `mkEmptyEnvironment`. The gate also checks the exported files. For every closure, the native verifier has to accept the defining equations of these functions and the expansion of string literals, and then the proof once more without native `Nat.gcd`, bit operations and right shifts, for which the gate has no equations. A closure that uses the names of `Nat` or `Bool` without declaring the type is refused, because the kernel goes by the names there, too. Every export first has to refuse three forged closures, and `publish-r2` uploads only files whose SHA-256 appears in the result.
  - *Test of the kernels:* `nanoda_lib` numbers open variables with 16 bits and relies on overflow checks, which Cargo does not take over from a dependency. Without them, a proof with `65,536` open variables proves anything. Both crates here therefore ask for these checks themselves, and before every export each of the two binaries has to refuse such a forged proof and accept an honest one of the same shape.
  - *Limits:* The test of the kernels recognises this one fault, not others. The browser verifier of the observatory has a check of its own since `physproof-live` v0.19.26. `stage0_lrat_rv64_cic0` and `soc_lrat0_stage0_cic0` are not exported by this script. Their published files passed the gate by hand on 2026-12-22.
- **Zero-Mathlib Core Diamond (`CNL-20261207-D1C5` Option `2A`):** `isa/`, `os/`, `silicon/`, and `integration/` remain permanently zero-Mathlib (`silicon/` never imports `os/`; `os-aeneas/` stays strictly isolated). Any real-analysis or IEEE-754 hardware bridge belongs in Layer 6 `PhysProof` (`LandauerSiliconBridge` pattern) or an isolated side package.
- **Canonical Export Reconciliation (`scripts/export_proofs.py`):** Preserves `zero_axioms: true` and `wasm_profile: "mobile_instant"` on all pure-`CIC_0` closures, and pins every `target_type_sha256` and `target_type_cone_sha256` in `scripts/headline_signature_pins.json`. It publishes only the closures of this repository and their entries. The site merges the entries into its list and keeps all other proofs, so publishing from here cannot take one of them off the site.

---

## 6. Consolidated Bare-Metal Commercial Silicon Subsystem (`metal/`, `CNL-20261220-BC75`)

Per unanimous Executive Council Decision [`CNL-20261220-BC75`](docs/council/CNL-20261220-BC75_verified_metal_consolidation.md) (grounded in [`DR-20261220-1C48`](docs/research/DR-20261220-1C48_verified_metal_physproof_synthesis.md)), the former standalone `verified-metal` crate stack is consolidated directly under `metal/` (`18` crates: `7` `tcb/`, `4` `experimental/`, `4` `synth/`, `3` `integration/`) in a **4-way mechanical TCB topology** checked on pull requests and pushes to `main` that touch these files by `scripts/check_metal_crates.py`, `scripts/check_trust_surface.py` and path-filtered `.github/workflows/ci-metal.yml` (`0` external crates.io/git dependencies, `0` `metal/tcb/ -> metal/{experimental,synth,integration}/` edges, `#![no_std]` on all `metal/tcb/` crates, `#![forbid(unsafe_code)]` on all non-MMIO `metal/tcb/` library crates):

| Directory | Maturity Stratum | In TCB? | Crates | Honest Scope & Isolation Contract |
| :--- | :---: | :---: | :--- | :--- |
| **`metal/tcb/`** | **`E1`** (QEMU Hardware PMP) | **Yes** | Stage-0 core below `2,500` lines of code: `vm-pcbm-format`, `vm-pcbm-auth`, `stage0-lrat-check`, `vm-isa-rv64` (pure `#![no_std]`), `vm-stage0`; and, with at most `2,200` lines, `noetheron-core-bdag` (structure and hash validator, no type check) and `noetheron-ext-edag`. `scripts/check_trust_surface.py` enforces both limits | Hardware-enforced locked NAPOT PMP (`L=1`, W^X) + `mret`/ECALL (`#![no_std]`, `0` external deps, `0` floats). `vm-pcbm-auth` checks a dual-key Wegman-Carter $F_{P_{61}}$ tag over `raw_pcbm || pca1_hdr[..16]` and, optionally, a detached Ed25519 signature (with a caller-supplied verifier) over the domain-separated transcript `PCA1-ED25519-v1\0 || pca1_hdr[..16] || raw_pcbm` — binding `magic`, `version`, `flags`, and `key_id` against PCA1 header-swap attacks. `vm-stage0` checks only the tag, with a key that is in the image and in this source, so the tag finds damage but does not show who made the program. The proofs about this MAC are for the Lean definition, not for the Rust code. The RV64 program gate is checked by regression tests and by fuzzing against the emulator; it is not proved. |
| **`metal/experimental/`** | **`E0`** (Prototype Unisolated) | **No** | `vm-isa-aarch64`, `vm-stage0-aarch64`, `vm-isa-x86_64`, `vm-stage0-x86_64` | Quarantined non-TCB prototypes: AArch64 runs an MMU-off EL2→EL0 UART stub (`0` Stage-2/DART/SMMUv3); x86-64 runs a Ring-0 Rust software interpreter over `.bss` `GUEST_RAM` (`0` VMX/EPT/VT-d). |
| **`metal/synth/`** | **Untrusted Synth** | **No** | `metal-smt`, `vmt-format`, `vm-trace-learn`, `vm-rv64-emu` | Untrusted QF_ABV + LRAT synthesizer (`100k/100k` vs Z3 5.5.0; AIG/array lowering uncertified), Active L* + Interleaved BBC learner over 5 QEMU qtest device models, and host `std` RV64IM encoder/emulator/SMT lifter (`vm-rv64-emu`, split out of `metal/tcb/`). |
| **`metal/integration/`** | **Test Harness & Lazy Wasm32** | **No** | `vm-integration` (`noetheron_mutant_kill_40`), `vm-stage0-bins` (`vm-stage0-flight`, `noetheron-rv64-self-verify`), `noetheron-wasm` | Cross-crate integration, bare-metal QEMU flight & Noetheron self-verify harnesses, `40/40` `Cmos0`+`.bdag`+`.edag` mutant-kill suite, flight fixtures, and lazy `#![no_std]` Wasm32 3-function C ABI wrapper. |

- **Physical Commercial Silicon Stratum-3 Contract:** Commercial off-the-shelf silicon remains explicitly subject to physical microarchitectural leakage (e.g., GhostWrite on T-Head C910, GoFetch DMP on Apple Silicon) outside formal ISA/PMP guarantees until physical board telemetry (`E2`/`E3`) is attested.
