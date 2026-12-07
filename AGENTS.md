# PhysProof System — Agent Charter (`mischa-thisness/physproof-system`)

Unified zero-Mathlib Lean 4 (`leanprover/lean4:v4.36.0`), `#![no_std]` Rust, Verilog-2005, and SKY130A formal verification stack covering Layers 1–4 of the PhysProof ecosystem.

## 1. Epistemic Integrity Rules (Non-Negotiable)
- **Zero `sorryAx`, Zero `ofReduceBool`, Zero Custom Axioms:** Every verified theorem in `os/` (135 core + 13 Aeneas) and `silicon/` (31 SoC) must depend strictly on `{propext, Classical.choice, Quot.sound}`. Never weaken a statement or add vacuous premises.
- **Keep Zero-Mathlib Fast Local Builds:** Never add `mathlib` to any package in `physproof-system`. Mathematical physics bridges live in [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof) (Layer 6), which imports `physproof-system` via versioned Lake `[[require]]`.
- **Adversarial Mutant Gate:** All 9 hardware mutants in `silicon/PhysProofSoC/Mutants/` MUST fail Lean 4 elaboration.

## 2. Toolchain & Cross-OS Hygiene
- **No Git Symlinks for `lean-toolchain`:** Keep identical plain-text `lean-toolchain` files in root and each sub-package, enforced by CI parity checks.
- **Package-Scoped `.gitignore`:** Never add an unanchored `build/` rule to root `.gitignore` (`os/build/` intentionally tracks verified ROM binaries and manifests).
- **Maintain `CHANGELOG.md`:** Record notable proof, RTL, firmware, or CI updates under `## [Unreleased]` (Keep a Changelog 1.1.0).
- **Zero PII / Zero Secrets:** First-name-only (`Mischa`), zero surnames, zero personal emails, zero tokens, zero local home paths or private IPs.
