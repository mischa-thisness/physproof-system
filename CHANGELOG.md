# Changelog

All notable changes to `physproof-system` will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added
- **OLED × Google Neon Visual Suite & AAA+ Repository Presentation (`docs/assets/`, `README.md`, `CITATION.cff`, `formalization.yaml`, `.github/`):**
  - Added true-`#000000` OLED × Google Neon Volt Amber-Gold (`#FFB800`) visual suite: bespoke 4-package diamond + silicon core vector emblem (`docs/assets/logo.svg`, `docs/assets/icon.png`), `1600×520` hero banner (`docs/assets/hero-banner.png`), `1280×640` GitHub Social Preview (`docs/assets/social-preview.png`), `1600px` 4-package diamond architecture blueprint (`docs/assets/architecture.png`), and three live Phase-3 Observatory showcases (`docs/assets/showcase-os.png`, `docs/assets/showcase-silicon.png`, `docs/assets/showcase-silicon-die.png`).
  - Expanded root `README.md` to full PhysProof documentation parity: 7-layer ecosystem map, 4-package diamond & isolated `os-aeneas/` architecture, Stage-1→3 PMP/Sv39 hardware contract, live `IPC_MAC_REJ_MMU_OK` execution walkthrough, complete 5-package 20-module / 179 CI axiom-gated theorem inventory, collapsible 10-ROM / 9-mutant / 23-`nanoda_lib`-closure / 16-edge-chain ledgers, verified LibreLane `3.0.17` SKY130A & Lattice ECP5 PPA tables, 3-tier honest trust boundary, and reproducible verification & CI commands.
  - Added root `CITATION.cff`, unified `v0.4` `formalization.yaml`, `.github/dependabot.yml`, `.github/pull_request_template.md`, and `.github/ISSUE_TEMPLATE/` issue forms.
- **Phase 3 L6 ↔ L2/L3 Kernel Bridge Grounding (`silicon/PhysProofSoC/SiliconScopeLedger.lean`, `integration/PhysProofSystem/EmitMain.lean`):**
  - Expanded compile-time `theoremToSiliconChain` from `13` to `16` verified edges (`chain_count_exact : theoremToSiliconChain.length = 16`, `chain_physproof_modules_nodup`, `chain_proof_keys_valid`, `chain_theorems_exist_in_env`), adding `PhysProof.Foundations.InformationTheory.SourceCoding` (`PhysProofISA.ItsCrypto.otp_unique_key`, `PP-0028`), `PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge` (`PhysProofSoC.LandauerTile.bitErasures_zeroize_exact`, `PP-0027`), and `PhysProof.Foundations.InformationTheory.SourceCodingItsCryptoBridge` (`PhysProofISA.ItsCrypto.wcMac61_universal_unique_key`, `PP-0028`).

## [0.6.0] - 2026-12-06

### Added
- **Strict 4-Package Diamond Architecture + Isolated Aeneas Package:**
  - `isa/` (`PhysProofISA`, zero deps): `Rv64Isa`, pure `Sv39Mmu`, `Stage3Isa`, `ItsCrypto` — clean Layer 3 foundation ready for direct Phase 3 import from `mischa-thisness/PhysProof` without pulling OS or Aeneas dependencies.
  - `os/` (`PhysProofOS`, depends strictly on `../isa`): `BootProof`, `SecurityProof` (now owning Stage-1 PMP Sv39 defense-in-depth theorems), `Microkernel`, `P61Rv64Mac`, `RustcValidation`, `Stage3Sv39Ipc`, `#![no_std]` Rust firmware, and verified ROM binaries.
  - `os-aeneas/` (`PhysProofOSAeneas`, isolated `lakefile.toml` + committed `lake-manifest.json`): `PhysProofOS.Firmware` & `PhysProofOS.FirmwareRefinement` (13 theorems) cleanly isolated from zero-Mathlib packages so CI never mutates manifests (`rm -f lake-manifest.json && lake update` eliminated).
  - `silicon/` (`PhysProofSoC`, depends strictly on `../isa`, **zero dependency on `os/`**): generalized `RefinementProof.lean` (`hwSv39VaultTestPt` / `rtl_sv39_separates_page_fault_from_vault_pmp_fault`) and decoupled `Mutant08_Sv39BypassVaultPmpCheck.lean` off `Stage3Sv39Ipc` using hardware-local `pmp6` page-table fixtures.
  - `integration/` (`PhysProofSystem`, depends on `../isa`, `../os`, `../silicon`): `BootVerification` (all 10 ROMs verified on RTL, plus `rtl_domB_sv39_separates_page_fault_from_vault_pmp_fault` instantiating the generalized silicon theorem on Domain B) and `EmitMain` (`emit_soc`).
- **Automated `lean4export 3.1.0` + `nanoda_lib 0.4.33` Proof Regeneration Pipeline (`.github/workflows/ci-proofs.yml`, `scripts/export_proofs.py`, `scripts/nanoda-verify/`):**
  - Exports all 23 ISA/OS/SoC proof closures reproducibly via Lean `v4.36.0`'s built-in `leanexport` (`lean4export 3.1.0`), typechecks every closure with native upstream `nanoda_lib 0.4.33` (`rev = 7aa17cf6d5aca6a298db935f5a317076db2d1e25`), writes deterministic gzip archives + `SHA256SUMS.txt` + merged 26-proof `proofs.json`, and publishes to Cloudflare R2 (`https://physproof.thisness.us/`) and GitHub Releases.

### Changed
- **Clean Full Namespace Rename (`LeanOS.*` -> `PhysProofISA.*` / `PhysProofOS.*` / `PhysProofSystem.*`):** Dropped legacy `LeanOS` Lean module prefixes across all source files, CI axiom gates (135 core + 13 Aeneas + 31 SoC/integration = 179 theorems), `SiliconScopeLedger`, superopt/ROM/SoC scripts, and `physproof-system.code-workspace`, while preserving backward-compatible telemetry room and R2 keys (`room=lean-os`, `/lean-os.json`, `proof_key` identifiers).
- **CI Diamond Isolation & 5-Package Toolchain Parity Gates (`.github/workflows/ci-os.yml`, `.github/workflows/ci-silicon.yml`, `.github/workflows/ci-proofs.yml`):** Enforced plain-text `lean-toolchain` byte parity across root and all 5 packages plus automated assertion that `silicon/` contains zero `os/` or `PhysProofOS` dependencies.

## [0.5.0] - 2026-12-06

### Added
- **Unified Zero-Mathlib MIT Systems Repository (`mischa-thisness/physproof-system`):** Consolidated `mischa-thisness/lean-os` into `os/` and `mischa-thisness/physproof-soc` into `silicon/` via history-preserving `git subtree add` (zero lost commits), aligned on `leanprover/lean4:v4.36.0` with CI-checked plain-text `lean-toolchain` parity (no Windows Git symlinks).
- **Zero-Drift Local Lake Path Dependency (`silicon/lakefile.toml`):** Switched `silicon/` from a pinned remote Git SHA (`a395053b`) to `path = "../os"` while preserving all `LeanOS.*` module namespaces intact in Wave 1 (`0/26` in-browser `nanoda_lib` Wasm proofs broken).
- **Hardened Path-Filtered Monorepo CI (`.github/workflows/ci-os.yml`, `.github/workflows/ci-silicon.yml`):** Added SHA-pinned, least-privilege (`permissions: contents: read`, `persist-credentials: false`) workflows with `lean-toolchain` parity verification, `~/.elan`/`.lake` + `Swatinem/rust-cache` caching, 135 core + 13 Aeneas OS axiom gates, 8-ROM QEMU `virt` verification, 31 SoC axioms, 9/9 killed HW mutants, 8/8 compositional `yosys equiv`, and RTL-gated 30-minute SKY130A LibreLane tapeout builds.
- **Root Engineering Charter & Workspace (`AGENTS.md`, `physproof-system.code-workspace`, `.gitattributes`, `.gitignore`, `LICENSE`):** Added package-scoped `.gitignore` (preserving the 11 tracked files in `os/build/`), cross-OS LF + binary `.gitattributes`, uniform MIT license, and a fast zero-Mathlib multi-root workspace.
