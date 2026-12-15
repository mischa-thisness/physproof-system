# PhysProof System — Agent Charter (`mischa-thisness/physproof-system`)

Unified zero-Mathlib Lean 4 (`leanprover/lean4:v4.36.0`), `#![no_std]` Rust, Verilog-2005, and SKY130A formal verification stack covering Layers 1–4 of the PhysProof ecosystem.

## 1. Epistemic Integrity Rules (Non-Negotiable)
- **Zero `sorryAx`, Zero `ofReduceBool`, Zero Custom Axioms, Zero Escape Hatches ([`TRUST.md`](TRUST.md)):** Every verified theorem across `isa/`, `os/`, `os-aeneas/`, `silicon/`, and `integration/` must depend strictly on `{propext, Classical.choice, Quot.sound}` with strictly `0` `implemented_by`, `csimp`, `@[extern]`, `unsafe`, `debug.skipKernelTC`, `trustedArith`, and `native_decide` (gated in CI by `python scripts/check_trust_surface.py`). Never weaken a statement or add vacuous premises.
- **Strict 4-Package Diamond + Zero-Mathlib Core (`CNL-20261207-D1C5`):** Never add `mathlib` to `isa/`, `os/`, `silicon/`, or `integration/` (Aeneas/Mathlib stays strictly isolated in `os-aeneas/`). Verified numeric primitives (dyadic/rational intervals, `Q16.16`/`Q32.32`) live as clean-room `Init`/`Std`-only tiles in `isa/` (never importing `FloatLib`/`SymLean`). Never re-introduce an `os/` dependency into `silicon/lakefile.toml` (`silicon/` depends strictly on `../isa`). Mathematical physics bridges live in [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof) (Layer 6).
- **Adversarial Mutant Gate:** All 17 hardware mutants (`11/11` RTL mutants in `silicon/PhysProofSoC/Mutants/Mutant01..Mutant11` incl. `Mutant10`/`Mutant11`, plus `6/6` pure-`CIC_0` CMOS mutants in `silicon/PhysProofSoC/CmosMutants0.lean`) MUST fail/be refuted (fail-closed against timeouts, missing imports, and syntax errors in `silicon/scripts/soc_loop.py`), and `SiliconScopeLedger` enforces all `14` entries (`SOC-001..SOC-014`).

## 2. Toolchain & Cross-OS Hygiene
- **No Git Symlinks for `lean-toolchain`:** Keep identical plain-text `lean-toolchain` files in root and all 5 sub-packages (`isa/`, `os/`, `os-aeneas/`, `silicon/`, `integration/`), enforced by CI parity checks.
- **Package-Scoped `.gitignore`:** Never add an unanchored `build/` rule to root `.gitignore` (`os/build/` intentionally tracks verified ROM binaries and manifests).
- **Reproducible Independent Proof Closures & 3-Axis Wasm Gate:** Any change to exported ISA/OS/SoC theorem names or proofs must pass `scripts/export_proofs.py` (`lean4export 3.1.0` + native `nanoda_lib 0.4.33` + single-threaded `kernel.wasm` 3-axis gate: raw `<= 25 MiB`, peak 1T RAM `<= 256 MB`, 1T verify `<= 5,000 ms`) and stay in lockstep with `physproof-live/public/data/proofs.json`.
- **Maintain `CHANGELOG.md`:** Record notable proof, RTL, firmware, or CI updates under `## [Unreleased]` (Keep a Changelog 1.1.0).
- **Zero PII / Zero Secrets:** First-name-only (`Mischa`), zero surnames, zero personal emails, zero tokens, zero local home paths or private IPs.
