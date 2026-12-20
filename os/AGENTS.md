# `os/` (`PhysProofOS`) — Agent Context

> **Canonical Charter:** Follow the repository-wide epistemic, zero-Mathlib, and verification charter in [`../AGENTS.md`](../AGENTS.md) and [`../TRUST.md`](../TRUST.md).

- Keep `os/lakefile.toml` strictly zero-Mathlib (depending only on `../isa`; Aeneas/Mathlib stays isolated in `../os-aeneas/`).
- Preserve byte-identical ROM parity across `os/PhysProofOS/`, `os/build/`, and `physproof-live/public/data/lean-os.json`, as well as live `rustc 1.100.0` ELF64 parity (`12` helpers / `140` insns) and pure-`CIC_0` `Stage0LratValidation.lean`.
