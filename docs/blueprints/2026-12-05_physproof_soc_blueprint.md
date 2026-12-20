# PhysProof-SoC — Locked Architectural Blueprint (v0.1 → v1.0)

> [!NOTE]
> **Archived Historical Blueprint:** Initial `physproof-soc` architecture blueprint, subsequently consolidated into `silicon/` inside [`mischa-thisness/physproof-system`](https://github.com/mischa-thisness/physproof-system).

> **Status:** Locked via `/grill-me` (2026-12-05)  
> **Repository:** `mischa-thisness/physproof-soc` (public MIT)  
> **Golden Specs:** [`mischa-thisness/physproof-system/os`](https://github.com/mischa-thisness/physproof-system/tree/main/os) *(consolidated from `lean-os`: `PhysProofISA.Rv64Isa`, `PhysProofOS.SecurityProof`, `PhysProofISA.ItsCrypto`, `PhysProofISA.Stage3Isa`)* & [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof) (`InformationThermodynamics`, `QuantumDarwinism`, `Metatheory`)  
> **Live Observatory:** [`https://physproof.thisness.us/#soc`](https://physproof.thisness.us/#soc) via [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live)

---

## 1. Locked Design Decisions

| Branch | Locked Decision |
|---|---|
| **1. Repo & Boundary** | New public MIT sibling repo `mischa-thisness/physproof-soc` importing `lean-os` as a Lake dependency (keeping `PhysProof` strictly pure Lean and `lean-os` focused on OS/ISA/firmware). |
| **2. Progressive ISA Scope** | **v0.1:** Stage-1/2 `RV64I + Zicsr + ecall/mret/wfi + 4-entry Locked NAPOT PMP + physically CE-gated Vault SRAM + UART0` (booting all 6 Stage-1/2 `lean-os` ROMs byte-identically). **v0.2 (Loop-driven):** Full `Stage3Isa` (`+ RV64M/W + 8-entry PMP + live 3-level Sv39 MMU`, booting `"IPC_MAC_REJ_MMU_OK\n"`). |
| **3. Lean-to-Silicon RTL** | **Minimal zero-Mathlib Lean 4 RTL IR** we own completely (`PhysProofSoC/RtlIr.lean`), compiling a single typed `BitVec` synchronous FSM simultaneously to (a) clean synthesizable **Verilog-2005** and (b) **`#![no_std]` Rust (`soc.wasm`)**, verified in Lean `v4.36.0` + `yosys equiv`. |
| **4. v0.1 Theorem-Backed Tiles** | Alongside the RV64I+PMP core and physically `CE`-gated Vault SRAM (`0x8000_1000..0x8000_1FFF`), v0.1 ships: (a) constant-time **$\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC** accelerator (proved exact vs `LeanOS.ItsCrypto.wcMac61`), (b) **1-cycle hardware Vault Zeroizer**, and (c) **Landauer bit-erasure telemetry CSR (`merasure`, `0xBC0`)** counting exact register bit-flip / irreversible state-erasure transitions per cycle (tied to `PhysProof.Foundations.InformationThermodynamics.LandauerErasure`). |
| **5. Software Interface** | **v0.1:** M-mode MMIO registers (`0x1000_1000` MAC61, `0x1000_1040` Vault Zeroizer, PMP-denied to U-mode) so stock `lean-os` ROMs stay 100% QEMU `virt`-compatible. **Loop 3:** Add verified `custom-0` opcodes (`pp.mac61`, `pp.zeroize`) for native SoC superoptimized ROMs. |
| **6. EDA Compute Stack** | Zero-Mathlib Lean 4 builds run locally (`~15s`) or on Colab; Linux EDA (`verilator`, `yosys`, `sby`, `nextpnr-ecp5`, `LibreLane` SKY130) runs on **Google Colab High-RAM + GitHub Actions Ubuntu CI** (zero local WSL/Docker clutter on Windows, native `#telemetry` streaming). |
| **7. Physical Silicon Targets** | Dual open-source silicon targets (`$0` now, hardware-ready): **SKY130** (`sky130A`) via **LibreLane** for full SoC GDSII + a compact **Tiny Tapeout** wrapper target (~€385 shuttle-ready), paired with **Lattice ECP5 (`ULX3S-85F`)** via `Yosys + nextpnr-ecp5` for FPGA LUT/MHz PPA and future USB-JTAG desk HIL. |
| **8. Autonomous Loop Engine** | **Hybrid:** Deterministic `scripts/soc_loop.py` gatekeeper (Lean kernel + mandatory adversarial HW mutants + Verilator + `yosys equiv` + ECP5/SKY130 PPA + live WS/R2 streaming) driven by on-demand agentic `/goal` sessions that pull newly proved theorems from `PhysProof`/`lean-os` and propose RTL/ISA upgrades. |
| **9. Site Integration** | Lazy-loaded 6th top-level tab **`SILICON` (`6` / `S`, `#soc`)** on `physproof.thisness.us` + 3rd live WebSocket feed (`?ch=live&room=soc`) + `[SILICON]` theorem badges in `INDEX`/`GRAPH` + `[VIEW RTL DIE]` toggle in `RISC-V`, preserving `<20 ms` single-URL cold boot. |
| **10. Visual Rollout (Zero Fake Data)** | **v0.1:** 240Hz WebGPU `BLOCK` + `CHAIN` layouts, all 3 lenses (`PROOF`, `FIREWALL` interactive Vault attack & `SYS_OTP_SEAL` zeroize wave, `LANDAUER` real switching heat), Live Loop Conveyor, Mutant Kill-Feed (with real `bv_decide` counterexamples), Pareto Frontier scrubber, `soc.wasm` Logic Analyzer, and `nanoda_lib` RTL kernel check. **v0.2:** Real SKY130 `DIE` standard-cell zoom (`/soc-die.bin` `PPLS`) unlocked as soon as LibreLane emits genuine DEF/GDS geometry. |
| **11. Epistemic Verification Bar** | Strict `lean-os` kernel bar (`0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms, `⊆ [propext, Classical.choice, Quot.sound]`) + 6+ mandatory adversarial HW mutants that **must fail** Lean compilation + `lean4export v3.1.0` closures independently checked in-browser by `nanoda_lib v0.4.33` + compile-time `SiliconScopeLedger.lean`. |

---

## 2. System-on-Chip Microarchitecture (`PhysProof-SoC v0.1`)

```mermaid
flowchart LR
  subgraph CORE["PhysProof RV64I + Zicsr Deterministic 4-Phase FSM"]
    FSM["FETCH -> DECODE -> EXEC -> WB<br/>(Zero speculation, zero cache)"]
    REGS["32x64 GPR Bank + CSRs<br/>(mstatus, mtvec, mepc, mcause, mtval,<br/>mcycle, minstret, merasure=0xBC0)"]
    ERASURE["Landauer Erasure Counter<br/>popcount(old XOR new) + 1->0 flips"]
    FSM --- REGS
    REGS --> ERASURE
  end

  subgraph FW["Hardware-Locked 4-Entry NAPOT PMP Firewall"]
    PMP["pmpcfg0 + pmpaddr0..3<br/>L=1 immutable latches"]
  end

  subgraph BANKS["Physically Partitioned 64 KB SRAM + Peripherals"]
    MROM["Bank 0: M-Mode ROM<br/>0x8000_0000..0x8000_0FFF"]
    VAULT["Bank 1: SECRET VAULT SRAM<br/>0x8000_1000..0x8000_1FFF<br/>CE = (priv == M) AND inVault<br/>1-cycle ZEROIZE strobe"]
    UCODE["Bank 2: U-Code (Locked R|X)<br/>0x8000_2000..0x8000_2FFF"]
    UDATA["Bank 3: U-Data (Locked R|W)<br/>0x8000_3000..0x8000_3FFF"]
    UART["NS16550A UART0<br/>0x1000_0000 (M-only)"]
    MAC61["F_{2^61-1} Wegman-Carter MAC<br/>0x1000_1000 (M-only, constant-time)"]
  end

  FSM --> PMP
  PMP -- "M-only" --> MROM
  PMP -- "CE-gated + Zeroize" --> VAULT
  PMP -- "Locked W^X (R|X)" --> UCODE
  PMP -- "Locked W^X (R|W)" --> UDATA
  PMP -- "M-only" --> UART
  PMP -- "M-only" --> MAC61
```

### Physical Memory & MMIO Map (v0.1)
| Window | Bank / Peripheral | Access Policy | Hardware Isolation Mechanism |
|---|---|---|---|
| `0x8000_0000..0x8000_0FFF` (4 KB) | M-Mode Firmware ROM | M-mode only (`PMP0 = 0x18`) | Decoder gates `mrom_ce` on PMP allow |
| `0x8000_1000..0x8000_1FFF` (4 KB) | **Secret Vault SRAM** | M-mode only (`PMP1 = 0x18`) | **Hardwired `vault_ce := (priv == M) && inVault(addr)` + `vault_rdata := if vault_ce then raw else 0` + 1-cycle `vault_zeroize` strobe** |
| `0x8000_2000..0x8000_2FFF` (4 KB) | U-Code Sandbox | Locked `R\|X` (`PMP2 = 0x9D`) | Write-enable permanently gated `0` once `L=1` |
| `0x8000_3000..0x8000_3FFF` (4 KB) | U-Data Sandbox | Locked `R\|W` (`PMP3 = 0x9B`) | Instruction-fetch permanently gated `0` once `L=1` |
| `0x1000_0000..0x1000_0007` | NS16550A UART0 | Default-deny U-mode | TX byte strobe at `+0`, LSR `0x60` at `+5` |
| `0x1000_1000..0x1000_103F` | **$\mathbb{F}_{2^{61}-1}$ MAC61 Engine** | Default-deny U-mode | `+0x00` `K1`, `+0x08` `K2`, `+0x10` `MSG`, `+0x18` `TAG` (constant-time Mersenne-61 fold `(k1 * msg + k2) mod (2^61 - 1)`), `+0x20` `EXPECTED`, `+0x28` `VERIFY` (`1` iff equal, branchless) |
| `0x1000_1040..0x1000_1047` | **Vault Zeroizer Control** | Default-deny U-mode | Writing slot mask / offset clears target Vault slot (or entire Vault) in 1 deterministic cycle |

### Hardware Telemetry CSRs (v0.1)
- `0xBC0` (`merasure`, custom M-mode read-only CSR): Cumulative irreversible state-erasure counter (`popcount(old_reg &&& ~~~new_reg)` across committed architectural state updates — direct hardware witness for Landauer's $E \ge N_{\text{erase}} k_B T \ln 2$ lower bound).
- `0xBC1` (`mtoggle`, custom M-mode read-only CSR): Cumulative Hamming bit-toggle counter (`popcount(old_reg ^^^ new_reg)` — proxy for CMOS dynamic switching energy $C V^2 \alpha$).

---

## 3. Formal Proof Architecture (`0 sorryAx`, `0 ofReduceBool`, `0` Custom Axioms)

Every theorem in `PhysProofSoC` depends strictly on `⊆ [propext, Classical.choice, Quot.sound]`:

1. **`PhysProofSoC/RtlIr.lean`** — Pure Lean 4 typed hardware IR (`Wire`, `Expr`, `Module`, `Signal` types over `BitVec`) + deterministic **Verilog-2005 emitter** (`emitVerilog`) + **`#![no_std]` Rust/Wasm emitter** (`emitRustSim`).
2. **`PhysProofSoC/Mac61Tile.lean`** — Constant-time hardware Mersenne-61 multiplier & Wegman–Carter MAC datapath:
   - `hwP61Fold_exact`: exact bit-vector proof that the hardware shift-and-add fold equals `(a * b) % P61`.
   - `hwMac61_eq_itscrypto`: exact refinement theorem `hwMac61 k1 k2 msg = LeanOS.ItsCrypto.wcMac61 k1 k2 msg` for ALL `k1, k2, msg < P61`.
   - `hwMac61_constant_latency`: zero branches, fixed 1-cycle combinational/registered path independent of secret key bits.
3. **`PhysProofSoC/LandauerTile.lean`** — Exact bit-erasure & Hamming-toggle accounting:
   - `erasure_le_toggle`: `bitErasures old new ≤ bitToggles old new ≤ 64`.
   - `zeroize_erasure_exact`: zeroizing a `w`-bit secret erases exactly `popcount(w)` bits (zero extra leakage, exact Landauer count).
   - `erasure_monotone`: `merasure` is monotonically non-decreasing across arbitrary RTL execution traces.
4. **`PhysProofSoC/SocCore.lean`** — Deterministic 4-phase synchronous FSM (`Phase = fetch | decode | exec | wb`) implementing RV64I + Zicsr + 4-entry Locked PMP + Vault `CE` gating + Vault Zeroizer + MAC61 MMIO + Landauer counters + UART0:
   - **Wire-level observability projection:** `RtlSignals` struct exposing `clk_phase`, `priv_mode`, `pmp_lock`, `vault_ce`, `vault_we`, `vault_rdata_bus`, `vault_zeroize`, `mac61_valid`, `uart_tx_valid`, `uart_tx_byte`, `erasure_delta`, `toggle_delta`.
5. **`PhysProofSoC/RefinementProof.lean`** — Core end-to-end hardware proofs:
   - `rtl_inst_refines_stepSecure`: Executing one full 4-cycle instruction (`rtlRun 4`) from any architectural state in `fetch` phase projects identically to `LeanOS.Rv64.stepSecure` (for all standard RV64I+Zicsr+PMP+DRAM+UART instructions)!
   - `rtl_n_insts_refines_runSecure`: Universal induction over ANY `n : Nat` instructions!
   - `rtl_pmp_lock_wire_immutable`: Once `pmp_lock[i] = true`, hardware register latches cannot be altered in ANY cycle across ANY `n` cycles.
   - `rtl_vault_ce_low_in_umode`: **Wire-level physical isolation** — on EVERY single clock cycle where `priv_mode == PRIV_U`, `vault_ce = false`, `vault_we = false`, and `vault_rdata_bus = 0#64` (physically impossible for Vault bits to even drive the bus in U-mode).
   - `rtl_vault_zeroize_clears_slot`: Single-cycle zeroize strobe sets target Vault word to `0#64` while preserving all non-targeted Vault words.
   - `rtl_cycle_vault_noninterference`: **Cycle-accurate noninterference** — two RTL states agreeing outside the Vault SRAM produce bit-for-bit identical `RtlSignals` (`pc`, `regs`, `uData`, `uart_tx`, `vault_ce`, `vault_rdata_bus`, `erasure_delta`, `toggle_delta`, `mcause`) across ANY `k` clock cycles of ANY U-mode binary!
6. **`PhysProofSoC/BootVerification.lean`** — Proves all 6 verified `lean-os` Stage-1/2 ROMs (`bootBaselineRom`, `bootSuperoptRom`, `bootIsolationRom`, `bootIsolationSuperoptRom`, `bootMicrokernelRom`, `bootMicrokernelSuperoptRom`) boot identically on the 4-cycle RTL machine (`"OK\n"`, `"PMP_OK\n"`, `"SYS_OK\n"`), plus a hardware MAC61 + Vault Zeroizer integration test ROM.
7. **`PhysProofSoC/SiliconScopeLedger.lean`** — Compile-time epistemic audit ledger pinning:
   - `LeanKernelProved` (ISA refinement, wire-level `vault_ce` noninterference, PMP lock immutability, MAC61 algebraic exactness, Landauer erasure accounting, 6-ROM RTL boot)
   - `EquivalenceChecked` (Verilog-2005 ↔ Yosys gate netlist via `yosys equiv`)
   - `PhysicalTCB` (OpenROAD placement/routing, SKY130/ECP5 transistor physics, analog ring-oscillator TRNG entropy, physical EM/DPA side channels).
8. **`PhysProofSoC/Mutants/` (Adversarial Hardware Mutant Suite — 6+ Mutants That MUST Fail Lean):**
   - `Mutant01_DropPmpLockLatch`: Drops `L=1` lock mask on `pmpcfg0` write latch → breaks `rtl_pmp_lock_wire_immutable`.
   - `Mutant02_VaultCeLeakInUmode`: Omits `priv == PRIV_M` from `vault_ce` gate → breaks `rtl_vault_ce_low_in_umode` & `rtl_cycle_vault_noninterference`.
   - `Mutant03_UnmaskedVaultRdata`: Drives `vault_rdata_bus` without gating on `vault_ce` → breaks `rtl_cycle_vault_noninterference`.
   - `Mutant04_SkipVaultZeroize`: Drops zeroize strobe write to Vault slot → breaks `rtl_vault_zeroize_clears_slot`.
   - `Mutant05_BrokenP61Fold`: Uses 60-bit mask instead of 61-bit Mersenne fold → breaks `hwP61Fold_exact` & `hwMac61_eq_itscrypto`.
   - `Mutant06_WxAllowDataExec`: Omits `PMP_X` fetch check on U-Data bank → breaks `rtl_inst_refines_stepSecure`.

---

## 4. Autonomous Loop & Observatory Schemas

### `scripts/soc_loop.py` (Deterministic Gatekeeper + Live Streamer)
1. **Lean Kernel Gate:** `lake build` + `#print axioms` check (`⊆ [propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `ofReduceBool`).
2. **Adversarial HW Mutant Gate:** Compiles all 6+ mutants against the exact theorem statements; **every mutant MUST fail** (records exact Lean kernel / `bv_decide` diagnostic message for the live Mutant Kill-Feed).
3. **Emitter & Co-Sim Gate:** Generates `rtl/physproof_soc.v` (Verilog-2005) + `crates/soc-wasm/src/generated_core.rs` (`soc.wasm`), compiles & runs Rust unit tests + `wasm32-unknown-unknown` build (verifying all 6 `lean-os` ROMs byte-identically).
4. **Linux EDA Gate (Colab / GitHub Actions CI):**
   - `verilator --lint-only` + C++ testbench booting all 6 `lean-os` ROMs + MAC61/Zeroizer testbench.
   - `yosys` synthesis to Lattice ECP5 (`ULX3S-85F` LUT/FF/MHz via `nextpnr-ecp5`) + SKY130 standard cells + `yosys equiv` formal gate-level equivalence check.
   - `LibreLane` SKY130 macro/SoC physical flow (emits real DEF/GDS + extracts `/soc-die.bin` `PPLS` binary in v0.2).
5. **Artifact & Telemetry Emission:**
   - Emits `build/soc.json` (Pareto generations, PPA metrics, mutant kill-feed, `SiliconScopeLedger`, waveform snapshot, theorem-to-silicon edge map) and `lean4export v3.1.0` proof closures for `nanoda_lib`.
   - Streams live conveyor stages to `wss://physproof.thisness.us/?ch=live&room=soc` (`X-PhysProof-Op: ingest`) and publishes `soc/manifest.json` via `PUT /`.

### Live `#soc` Binary & Manifest Contract (`physproof-live`)
- `GET /soc.json` — Loop generations, PPA Pareto points, mutant kill-feed with kernel diagnostics, theorem-to-block edges (`CHAIN`), `SiliconScopeLedger`, FPGA HIL status.
- `GET /soc-die.bin` (**`PPLS` v1**, v0.2) — GPU-aligned binary: header (`magic="PPLS"`, `cell_count`, `wire_count`, `die_w_nm`, `die_h_nm`) + instanced cell array `(x, y, w, h, module_id, trust_flags, toggle_heat)` for 240Hz WebGPU `DIE` zoom.
- `public/soc.wasm` — Lazy `#![no_std]` cycle-accurate RTL twin exposing `soc_reset`, `soc_load_rom`, `soc_step_cycle`, and shared ring buffer of `RtlSignals` for the 240Hz Logic Analyzer and `FIREWALL`/`LANDAUER` WebGPU lenses.
