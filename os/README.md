<!-- oled-neon:hero:start -->
<p align="center">
  <img src="docs/assets/hero-banner.png" alt="LeanOS — FORMALLY VERIFIED RV64GC MICROKERNEL" width="100%" />
</p>
<!-- oled-neon:hero:end -->

<p align="center">
  <a href="https://github.com/mischa-thisness/lean-os/actions/workflows/ci.yml"><img src="https://github.com/mischa-thisness/lean-os/actions/workflows/ci.yml/badge.svg" alt="CI Status" /></a>
  <a href="https://github.com/mischa-thisness/lean-os/releases"><img src="https://img.shields.io/github/v/release/mischa-thisness/lean-os?style=flat-square&color=8B5CF6&labelColor=18181B" alt="Latest Release" /></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean_4-v4.36.0_(zero_Mathlib)-8B5CF6?style=flat-square&labelColor=18181B" alt="Lean 4 v4.36.0 Zero Mathlib" /></a>
  <a href=".github/workflows/ci.yml"><img src="https://img.shields.io/badge/CI_Axiom_Gate-148_theorems_%C2%B7_0_sorry-10B981?style=flat-square&labelColor=18181B" alt="148 CI Axiom-Gated Theorems" /></a>
  <a href="https://physproof.thisness.us/#riscv"><img src="https://img.shields.io/badge/Live_Wasm_Cockpit-physproof.thisness.us%2F%23riscv-3B82F6?style=flat-square&labelColor=18181B" alt="Live Wasm Cockpit" /></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT-A1A1AA?style=flat-square&labelColor=18181B" alt="MIT License" /></a>
</p>

> **A zero-Mathlib Lean 4 bare-metal RISC-V `rv64gc` microkernel** — mechanically verified from `#![no_std]` Rust firmware (`Charon` + `Aeneas` refinement **and** real `rustc 1.100.0` machine-code translation validation) down to exact 32-bit instruction words, hardware-locked PMP + live 3-level Sv39 virtual memory, branchless constant-time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter authenticated IPC, and an autonomous superoptimization loop.
>
> **0 `sorryAx` · 0 `Lean.ofReduceBool` · 0 custom axioms · 0 computational hardness assumptions.**

---

## Why LeanOS?

Most formally verified operating systems stop at an abstract C or Rust model, trust an unverified compiler backend, or base their security on computational hardness conjectures (`P ≠ NP`, factoring, or LWE). **`lean-os`** pushes formal verification across the full bare-metal boundary:

- **Security that survives `P = NP` and `P = BQP`:** Hardware isolation, round-trip `ECALL` noninterference, one-time-pad forward secrecy (with unconditional key zeroization), and multi-block Wegman–Carter polynomial MACs over the Pocklington-certified Mersenne prime $P_{61} = 2^{61} - 1$ hold with **zero computational hardness assumptions**.
- **Verified on both ends of `#![no_std]` Rust:** `firmware/src/lib.rs` is proved panic-free and bit-exact via **Charon + Aeneas** functional refinement (`LeanOS/FirmwareRefinement.lean`, CI-gated on every push) **AND** compiled live with **`rustc 1.100.0 --target riscv64gc-unknown-none-elf`** whose emitted ELF64 machine words (`10` symbols, `90` instructions, `0` relocations) are universally translation-validated in `LeanOS/RustcValidation.lean`.
- **Byte-identical three-way execution:** Every one of the **8 verified ROMs** executes identically inside the Lean 4 operational semantics, on **`qemu-system-riscv64 -machine virt -bios none`**, and live in your browser via a `25.3 KB` `#![no_std]` Rust→Wasm `rv64gc` emulator at [**physproof.thisness.us/#riscv**](https://physproof.thisness.us/#riscv).
- **Autonomous kernel-gated superoptimization:** A 19-candidate loop (`scripts/lean_os_superopt.py`) synthesizes and proves tighter RV64GC ROMs directly against the Lean 4 kernel — cutting Stage-3 code size by **`-29.8%`** (`275 → 193` insns) and cycles by **`-7.9%`** (`328 → 302` cyc) while rejecting **11 defective security and correctness mutants** with real kernel counterexamples.
- **Independent browser-side proof checking:** 12 headline theorems are exported via `lean4export v3.1.0` and independently type-checked in WebAssembly by upstream Rust **`nanoda_lib 0.4.33`** (`<1.2s` each).

---

<!-- oled-neon:showcase:start -->
## Live Stage-3 RV64GC + Sv39 Wasm Cockpit

> Run all 8 verified ROMs, inject live adversarial faults (Vault read, PMP lock bypass, W^X data execution, forged `ECALL` capability, cross-domain Sv39/MAC tamper), inspect all 8 PMP entries + 32 GPRs + 23 Sv39 walks, and re-verify 12 theorems in `nanoda_lib` Wasm at [**https://physproof.thisness.us/#riscv**](https://physproof.thisness.us/#riscv).

<p align="center">
  <a href="https://physproof.thisness.us/#riscv">
    <img src="docs/assets/showcase-system.png" alt="LeanOS Live Stage-3 RV64GC + Sv39 Wasm Cockpit" width="100%" />
  </a>
</p>
<!-- oled-neon:showcase:end -->

---

<!-- oled-neon:arch:start -->
## Architecture & Signal Flow

<p align="center">
  <img src="docs/assets/architecture.png" alt="LeanOS Architecture & Verification Signal Flow" width="100%" />
</p>
<!-- oled-neon:arch:end -->

---

## Stage-1 → Stage-3 Hardware Contract & Memory Map

Physical 64 KB DRAM begins at `0x8000_0000` and is partitioned via standard **RISC-V Privileged Spec v1.12 NAPOT PMP**:

- **Stage 1 / Stage 2 (4-entry locked PMP):** `pmpcfg0 = 0x0000_0000_9B9D_1818`
- **Stage 3 (7-entry locked PMP + read-only Sv39 page-table arena):** `pmpcfg0 = 0x0099_9B9D_9B9D_1818`

| PMP Entry | Physical Window | `pmpaddr` | `cfg` Byte | Policy |
| :--- | :--- | :--- | :--- | :--- |
| **PMP0** | `0x8000_0000..0x8000_0FFF` (4 KB) | `0x2000_01FF` | `0x18` (`NAPOT`) | M-mode Firmware ROM + `ECALL`/Trap Handler (S/U-mode denied) |
| **PMP1** | `0x8000_1000..0x8000_1FFF` (4 KB) | `0x2000_05FF` | `0x18` (`NAPOT`) | M-mode Secret Vault, Wegman–Carter Keys & IPC Mailbox (`0x8000_1000` canary `0xA5`, `0x8000_1008` OTP slot, `0x8000_1010` caps, `0x8000_1020..1048` `k1`/`k2`/IPC; S/U-mode denied) |
| **PMP2** | `0x8000_2000..0x8000_2FFF` (4 KB) | `0x2000_09FF` | `0x9D` (`L \| NAPOT \| R \| X`) | Domain A U-mode Code Sandbox (hardware-locked **W^X**) |
| **PMP3** | `0x8000_3000..0x8000_3FFF` (4 KB) | `0x2000_0DFF` | `0x9B` (`L \| NAPOT \| R \| W`) | Domain A U-mode Data Sandbox (hardware-locked **W^X**) |
| **PMP4** *(Stage 3)* | `0x8000_4000..0x8000_4FFF` (4 KB) | `0x2000_11FF` | `0x9D` (`L \| NAPOT \| R \| X`) | Domain B U-mode Code Sandbox (hardware-locked **W^X**) |
| **PMP5** *(Stage 3)* | `0x8000_5000..0x8000_5FFF` (4 KB) | `0x2000_15FF` | `0x9B` (`L \| NAPOT \| R \| W`) | Domain B U-mode Data Sandbox (hardware-locked **W^X**) |
| **PMP6** *(Stage 3)* | `0x8000_8000..0x8000_FFFF` (32 KB) | `0x2000_2FFF` | `0x99` (`L \| NAPOT \| R`) | Hardware-locked Read-Only 3-Level Sv39 Page-Table Arena (immutable even in M-mode after boot) |
| **Unmatched** | `0x1000_0000` (UART0) & rest | — | default deny in S/U | M-mode allowed; S/U-mode strictly denied |

### What Executes Live in Stage 3 (`IPC_MAC_REJ_MMU_OK`)

1. **Page-Table Setup & Hardware Lock:** M-mode constructs 3-level Sv39 page tables for Domain A (`ASID 1`, `satp = 0x8000_1000_0008_0008`) and Domain B (`ASID 2`, `satp = 0x8000_2000_0008_000B`) inside `0x8000_8000..0x8000_DFFF`, then locks `pmp6` read-only (`L=1 | NAPOT | R`) so page tables become immutable even to M-mode until reset.
2. **Domain A → Authenticated IPC (`"IPC_"`):** Domain A executes at virtual PC `0x2000`, stores `0x5EED_CAFE` to virtual data page `VA 0x3000`, and invokes `SYS_IPC_SEND_MAC (a7 = 3)`. M-mode computes exact $\text{tag} = (k_1 \cdot m + k_2) \bmod (2^{61} - 1)$ using real RV64M `mul`/`mulhu` + Mersenne-61 fold instructions, stores `(msg, tag)` in the Vault mailbox, scrubs dirty GPRs, switches `satp` to Domain B + `sfence.vma`, and `mret`s to `VA 0x4000`.
3. **Domain B → Verify & 1-Bit Tamper Reject (`"MAC_REJ_"`):** Domain B verifies the authentic packet via `SYS_IPC_VERIFY_MAC (a7 = 4)` (`"MAC_"`), writes status to `VA 0x5000`, and replays a 1-bit-flipped message (`msg ^ 1`), which is unconditionally rejected (`"REJ_"`).
4. **Live Sv39 vs. PMP Defense-in-Depth (`"MMU_OK\n"`):** Domain B probes Domain A's unmapped `VA 0x3000` (triggering an Sv39 **Load Page Fault, `mcause = 13`**, emitting `"MMU_"`), then probes a deliberately installed **adversarial Vault PTE (`VA 0x1000 → PA 0x8000_1000`)** — proving hardware-locked `pmp1` blocks Secret Vault access with a **Load Access Fault (`mcause = 5`, `mtval = 0x1000`)** even when an adversary controls Sv39 page tables, emitting `"OK\n"` and halting cleanly at `wfi` across **23 live Sv39 walks**.

---

## Verified ROMs & Autonomous Superoptimization

All 8 ROMs are proved observationally equivalent to their stage contracts in Lean 4 and boot byte-identically on QEMU `virt` and `riscv.wasm` (`build/lean-os.json`):

| Stage | Baseline ROM | Superopt ROM | Size Delta | Cycle Delta | Serial Output | Key Optimization |
| :--- | :--- | :--- | :---: | :---: | :--- | :--- |
| **Phase 1 — Reset Vector** | `17` insns / `68 B` / `16` cyc | `12` insns / `48 B` / `11` cyc | **`-29.4%`** | **`-31.25%`** | `OK` | Zicsr `CSRRWI` 5→1 fusion + 54-bit WARL `pmpaddr0` |
| **Stage 1 — Locked PMP** | `58` insns / `232 B` / `59` cyc | `44` insns / `176 B` / `45` cyc | **`-24.1%`** | **`-23.7%`** | `PMP_OK` | Shared `+0x400` `pmpaddr` step, half-shift `pmpcfg0`, `CSRRC` MPP reuse |
| **Stage 2 — `ECALL` Kernel** | `96` insns / `384 B` / `155` cyc | `72` insns / `288 B` / `128` cyc | **`-25.0%`** | **`-17.4%`** | `SYS_OK` | Shared vault pointer, 2-reg syscall handler, PC-relative `AUIPC`, shared `mret` |
| **Stage 3 — Sv39 + P61 IPC** | `275` insns / `1,100 B` / `328` cyc | `193` insns / `772 B` / `302` cyc | **`-29.8%`** | **`-7.9%`** | `IPC_MAC_REJ_MMU_OK` | Shared `wc_mac61` subroutine, fused PTE/PMP stepping, 4-byte packed UART emits |

> **11 Rejected Security & Correctness Mutants:** Across the 19-candidate autonomous loop, the Lean 4 kernel rejects every unsafe shortcut with concrete counterexamples — including dropping `L=1` PMP locks (`cand3`, `cand8`, `cand9`), leaking Vault canary or OTP keys via omitted register scrubs (`cand4`, `cand5`, `cand6`, `cand10`), skipping OTP zeroization (`cand7`), and corrupting the RV64M `mulhu` fold in $\mathbb{F}_{2^{61}-1}$ (`cand11`).

---

## Module & Subsystem Tour

`lean-os` spans **12 Lean 4 modules (`13,783` lines, zero Mathlib)**, **2 `#![no_std]` Rust crates**, and **3 Python verification/emission scripts**, gated by **148 CI `#print axioms` checks** (`135` standalone + `13` Aeneas):

| Module / Component | Lines | CI-Gated Thms | Core Responsibilities & Headline Theorems |
| :--- | :---: | :---: | :--- |
| [`LeanOS/Rv64Isa.lean`](LeanOS/Rv64Isa.lean) | 1,154 | 10 | `BitVec 64` RV64I + Zicsr + `mret`/`ecall`/`wfi` + 4-entry NAPOT/TOR/NA4 PMP (`SecureState`, `stage1_napot0_iff..3_iff`) |
| [`LeanOS/BootProof.lean`](LeanOS/BootProof.lean) | 431 | 13 | Phase-1 (`17→12` insns) & Stage-1 (`58→44` insns) ROM proofs (`superopt_equiv_baseline`, `isolation_superopt_traps_and_boots_ok`) |
| [`LeanOS/SecurityProof.lean`](LeanOS/SecurityProof.lean) | 1,448 | 16 *(35 pub)* | Universal `P=NP`/`P=BQP`-invariant isolation (`locked_pmp_immutable`, `wx_enforced_umode`, `umode_vault_integrity`, `umode_secret_noninterference`) |
| [`LeanOS/ItsCrypto.lean`](LeanOS/ItsCrypto.lean) | 1,598 | 28 *(30 pub)* | Zero-Mathlib OTP bijectivity, kernel Pocklington primality for $P_{61}=2^{61}-1$ (`p61_prime`), single- & multi-block Wegman–Carter bounds (`wcPolyMac61_forgery_keys_le` $\le d/P_{61}$) |
| [`LeanOS/Sv39Mmu.lean`](LeanOS/Sv39Mmu.lean) | 1,246 | 15 *(41 pub)* | 3-level Sv39 MMU (4 KB/2 MB/1 GB), SMEP/SMAP, W^X, `SFENCE.VMA` TLB coherence, and PMP defense-in-depth (`sv39_vault_unmapped_pmp_layered`) |
| [`LeanOS/Microkernel.lean`](LeanOS/Microkernel.lean) | 1,132 | 14 | Stage-2 capability `ECALL` microkernel, `roundtrip_ecall_noninterference`, `two_domain_ipc_isolation`, and Stage-2 ROMs (`96→72` insns) |
| [`LeanOS/Stage3Isa.lean`](LeanOS/Stage3Isa.lean) | 948 | 7 *(8 pub)* | RV64M (`mul`/`mulhu`/`divu`/`remu`) + RV64W + `sfence.vma` + 8-entry locked PMP (`pmp6` RO PT arena) + live Sv39 (`mcause 12/13/15` vs `1/5/7`) |
| [`LeanOS/P61Rv64Mac.lean`](LeanOS/P61Rv64Mac.lean) | 1,463 | 10 *(22 pub)* | Branchless constant-time RV64M $\mathbb{F}_{2^{61}-1}$ multiply (`16` insns), MAC (`21` insns), & verifier (`23` insns): `wcMac61Routine_universal_unique_key`, `routines_are_pure_constant_time_alu` |
| [`LeanOS/RustcValidation.lean`](LeanOS/RustcValidation.lean) | 1,820 | 11 | Universal translation validation over all 10 live `rustc 1.100.0` RV64GC ELF64 functions (`90` insns / `360 B`, `rustc_stage1_contract_end_to_end`) |
| [`LeanOS/Stage3Sv39Ipc.lean`](LeanOS/Stage3Sv39Ipc.lean) | 1,513 | 11 | Stage-3 live Sv39 + 2-domain ASID + authenticated IPC ROMs (`stage3_superopt_boots_ok`, `stage3_booted_pmp_blocks_adversarial_vault_pte`, `rv64m_mersenne61_mac_exact`) |
| [`LeanOS/Firmware.lean`](LeanOS/Firmware.lean) & [`FirmwareRefinement.lean`](LeanOS/FirmwareRefinement.lean) | 772 + 258 | 13 *(Aeneas)* | Zero-axiom Charon + Aeneas extraction of `firmware/src/lib.rs` (26 globals, 53 fns) + 13 functional refinement theorems (`rust_wc_mac_block_refines_wcMac61`, CI-gated via `lakefile-aeneas.toml`) |
| [`firmware/`](firmware/) & [`scripts/`](scripts/) | 507 Rust · 2,230 Py | CI-gated | `#![no_std]` firmware + `rv64-bin` staticlib, pure-Python ELF64 extractor (`extract_rustc_rv64.py`), 8-ROM emitter (`emit_roms.py`), and 19-candidate superopt loop (`lean_os_superopt.py`) |

---

## Honest Trust Boundary

We keep every assumption and scope boundary explicit:

- **Dual Rust → Hardware Coverage:** `firmware/src/lib.rs` is verified both at the source/MIR level via zero-axiom Charon + Aeneas extraction (`LeanOS/FirmwareRefinement.lean`, CI-gated on every push) and at the compiled binary level via live `rustc 1.100.0` (`riscv64gc-unknown-none-elf`) ELF64 extraction (`LeanOS/RustcValidation.lean`, CI byte-for-byte parity checked across all 10 exported pure firmware helpers — `90` instructions / `360 B`, `0` relocations). Full trap-vector LLVM codegen is outside `rustc` translation validation; the 8 full boot ROMs are verified directly as exact RV64GC machine-word lists in Lean 4 (`BootProof`, `Microkernel`, `Stage3Sv39Ipc`).
- **Strict Pure-Kernel Axiom Gate:** CI enforces `#print axioms` on all **148 theorems** (`135` standalone + `13` Aeneas), rejecting `sorryAx`, `Lean.ofReduceBool` / `native_decide`, and any custom axioms (strictly `⊆ {propext, Classical.choice, Quot.sound}`). Twelve headline theorems are additionally exported via `lean4export v3.1.0` and independently re-checked in browser WebAssembly by upstream Rust `nanoda_lib 0.4.33`.
- **Loader Wrapper:** `scripts/emit_roms.py` wraps the exact verified ROM machine words in minimal static ELF64 headers solely for `qemu-system-riscv64 -kernel` loading.
- **Architectural vs. Physical Side Channels:** Noninterference (`umode_secret_noninterference`, `roundtrip_ecall_noninterference`) holds at the architectural RV64GC ISA level (`SecureState` / `Stage3State`). Microarchitectural cache, power, and EM side channels on physical silicon lie outside the ISA model — though `LeanOS/P61Rv64Mac.lean` additionally proves zero secret-dependent branches, jumps, divisions, or memory accesses (`routines_are_pure_constant_time_alu`), and downstream [`physproof-soc`](https://github.com/mischa-thisness/physproof-soc) refines these invariants down to RTL gates and SKY130A silicon.

---

## Reproduce & Verify

Prerequisites: **Lean 4 (`elan` — `lean-toolchain` pins `v4.36.0`)**, **Rust (`cargo` + `rustc 1.100.0` with `riscv64gc-unknown-none-elf`)**, **Python 3.10+**, and **QEMU (`qemu-system-riscv64`)**.

```bash
# 1. Standalone verification of all 10 LeanOS modules (zero Mathlib, 0 sorryAx, 0 ofReduceBool)
lake build

# 2. Test #![no_std] Rust firmware & verify live rustc 1.100.0 RV64GC ELF64 binary parity
(cd firmware && cargo test && cargo test --features aeneas)
python3 scripts/extract_rustc_rv64.py --verify-against LeanOS/RustcValidation.lean

# 3. Full Charon + Aeneas refinement verification (LeanOS.Firmware + 13 LeanOS.FirmwareRefinement theorems)
lake -f lakefile-aeneas.toml build LeanOS.Firmware LeanOS.FirmwareRefinement

# 4. Emit all 8 byte-identical Phase-1, Stage-1, Stage-2 & Stage-3 ROMs + ELF64 images
python3 scripts/emit_roms.py

# 5. Boot all 8 verified ROMs in QEMU virt ("OK" / "PMP_OK" / "SYS_OK" / "IPC_MAC_REJ_MMU_OK")
for rom in boot_baseline boot_superopt boot_isolation boot_isolation_superopt \
           boot_microkernel boot_microkernel_superopt boot_stage3 boot_stage3_superopt; do
  printf "%-28s -> " "$rom"
  timeout 2 qemu-system-riscv64 -machine virt -bios none -nographic -monitor none -serial stdio -kernel "build/${rom}.elf"
done

# 6. Run the 19-candidate autonomous superoptimization loop (add --stream --publish to live-sync physproof.thisness.us)
python3 scripts/lean_os_superopt.py --out build/lean-os.json
```

---

## PhysProof Ecosystem

| Repository | Role |
| :--- | :--- |
| [**`mischa-thisness/PhysProof`**](https://github.com/mischa-thisness/PhysProof) | Parent Lean 4 + Mathlib mathematical physics & computational metatheory library motivating `P=NP`-invariant isolation and certified superoptimization. |
| [**`mischa-thisness/physproof-live`**](https://github.com/mischa-thisness/physproof-live) | Bare-metal Rust `no_std` Wasm SIMD128 observatory hosting the live `lean-os` `rv64gc` cockpit at [`physproof.thisness.us/#riscv`](https://physproof.thisness.us/#riscv) and `nanoda_lib` Wasm kernel verifier. |
| [**`mischa-thisness/physproof-soc`**](https://github.com/mischa-thisness/physproof-soc) | Downstream Proof-to-Transistor RTL SoC refining `LeanOS` (`RV64I` + Locked PMP + CE-Gated Vault + $\mathbb{F}_{2^{61}-1}$ MAC + Landauer telemetry) to Verilog-2005, Lattice ECP5, and SKY130A silicon. |

---

## AI Authorship & Provenance

This repository was designed, formalized, and verified by **Mischa** (`mischa-thisness`) in direct collaboration with AI research and coding agents (Google Antigravity / Gemini). Every Lean 4 proof, 148-theorem CI kernel `#print axioms` gate, Charon + Aeneas Rust→Lean refinement, live `rustc 1.100.0` RV64GC machine-code translation validation, `nanoda_lib` Wasm independent kernel check, 19-candidate autonomous superoptimization verdict, and 8-ROM QEMU `virt` serial boot is mechanically verified with **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, and **0 custom axioms**.

---

## Metadata, Changelog & License

- **Formalization Manifest (`v0.4`):** [formalization.yaml](formalization.yaml) (`mathlib-initiative/formalization.yaml` v0.4 schema)
- **Release History:** [CHANGELOG.md](CHANGELOG.md)
- **License:** [MIT](LICENSE)
