# `silicon/` (`PhysProofSoC`) — Agent Context

> **Canonical Charter:** Follow the repository-wide epistemic, zero-Mathlib, diamond-isolation, and mutant-gate charter in [`../AGENTS.md`](../AGENTS.md) and [`../TRUST.md`](../TRUST.md).

- **Strict Diamond Isolation:** Never add `os/` or `mathlib` to `silicon/lakefile.toml` (`silicon/` depends strictly on `../isa`).
- **Pure-`CIC_0` & Mutant Gates:** Keep `Cmos0.lean`, `CmosMutants0.lean`, and `Lrat0.lean` strictly axiom-free (`0` axioms / `0` `Quot` / `0` `opaque`), keep `11/11` RTL + `6/6` CMOS mutants killed, and keep `SiliconScopeLedger.lean` (`SOC-001..SOC-014`) honest.
