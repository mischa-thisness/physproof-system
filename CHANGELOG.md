# Changelog

All notable changes to `physproof-system` will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.5.0] - 2026-12-06

### Added
- **Unified Zero-Mathlib MIT Systems Repository (`mischa-thisness/physproof-system`):** Consolidated `mischa-thisness/lean-os` into `os/` and `mischa-thisness/physproof-soc` into `silicon/` via history-preserving `git subtree add` (zero lost commits), aligned on `leanprover/lean4:v4.36.0` with CI-checked plain-text `lean-toolchain` parity (no Windows Git symlinks).
- **Zero-Drift Local Lake Path Dependency (`silicon/lakefile.toml`):** Switched `silicon/` from a pinned remote Git SHA (`a395053b`) to `path = "../os"` while preserving all `LeanOS.*` module namespaces intact in Wave 1 (`0/26` in-browser `nanoda_lib` Wasm proofs broken).
- **Hardened Path-Filtered Monorepo CI (`.github/workflows/ci-os.yml`, `.github/workflows/ci-silicon.yml`):** Added SHA-pinned, least-privilege (`permissions: contents: read`, `persist-credentials: false`) workflows with `lean-toolchain` parity verification, `~/.elan`/`.lake` + `Swatinem/rust-cache` caching, 135 core + 13 Aeneas OS axiom gates, 8-ROM QEMU `virt` verification, 31 SoC axioms, 9/9 killed HW mutants, 8/8 compositional `yosys equiv`, and RTL-gated 30-minute SKY130A LibreLane tapeout builds.
- **Root Engineering Charter & Workspace (`AGENTS.md`, `physproof-system.code-workspace`, `.gitattributes`, `.gitignore`, `LICENSE`):** Added package-scoped `.gitignore` (preserving the 11 tracked files in `os/build/`), cross-OS LF + binary `.gitattributes`, uniform MIT license, and a fast zero-Mathlib multi-root workspace.
