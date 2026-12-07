## Summary
- Briefly describe what changed and which package(s) (`isa/`, `os/`, `os-aeneas/`, `silicon/`, `integration/`, `scripts/`) are affected.

## Epistemic & Verification Checklist
- [ ] Zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, zero custom axioms (strictly `⊆ {propext, Classical.choice, Quot.sound}`)
- [ ] Plain-text `lean-toolchain` parity preserved across root and all 5 sub-packages (`isa/`, `os/`, `os-aeneas/`, `silicon/`, `integration/`)
- [ ] Strict 4-package diamond preserved: zero `mathlib` in core packages; zero `os/` or `PhysProofOS` imports in `silicon/`
- [ ] All 9 adversarial hardware mutants in `silicon/PhysProofSoC/Mutants/` still fail Lean 4 elaboration (if `silicon/` touched)
- [ ] Exported proof closures pass `scripts/export_proofs.py` (`lean4export 3.1.0` + `nanoda_lib 0.4.33`) if theorem names/proofs changed
- [ ] Zero secrets, personal paths, private IPs, or PII introduced
- [ ] Updated `CHANGELOG.md` (and `README.md` / `formalization.yaml` if user-facing metrics or APIs changed)
