# PhysProof System (`mischa-thisness/physproof-system`)

Unified, zero-Mathlib, MIT-licensed Lean 4 (`leanprover/lean4:v4.36.0`) formal verification stack for the **RISC-V ISA contract (Layer 3)**, **bare-metal firmware & Stage-3 Sv39 microkernel (Layer 4)**, and **verified RTL System-on-Chip + SKY130A open silicon (Layers 1–2)**.

- **Live Observatory:** [https://physproof.thisness.us/#os](https://physproof.thisness.us/#os) · [https://physproof.thisness.us/#soc](https://physproof.thisness.us/#soc)
- **Companion Repositories (3-Repo Cohesion-Aligned Stack):**
  - **Layer 6 (Formal Physics, CC0-1.0):** [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof)
  - **Layers 1–4 (Silicon, ISA, Firmware & OS, MIT):** `mischa-thisness/physproof-system` *(this repository)*
  - **Layers 5 & 7 (`nanoda_lib` Wasm Kernel & Observatory, MIT):** [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live)
- **Release History:** [CHANGELOG.md](CHANGELOG.md)

## Repository Layout (Wave 1 Consolidation)

```text
physproof-system/
├── lean-toolchain               # Pinned leanprover/lean4:v4.36.0 (CI-checked parity across packages)
├── physproof-system.code-workspace
├── .github/workflows/           # Path-filtered, SHA-pinned CI (ci-os.yml, ci-silicon.yml)
├── os/                          # Layer 3–4: RV64GC ISA, Stage-1..3 Boot ROMs & Sv39 Microkernel,
│                                #   F_{2^61-1} ITS MACs, Aeneas Rust refinement, rustc 1.100.0 TV, QEMU virt
└── silicon/                     # Layer 1–2: PhysProofSoC RtlIr -> Verilog-2005, 9/9 killed HW mutants,
                                 #   Yosys ECP5 + 8/8 equiv, crates/soc-wasm, SKY130A LibreLane 3.0.17
```

> **Wave 2 Roadmap:** Decouple `silicon/PhysProofSoC/RefinementProof.lean` and `Mutant08` from Stage-3 OS constants, split `os/` and `silicon/` into a strict 4-package diamond (`isa/` [`PhysProofISA`] ← `{os/ [PhysProofOS], silicon/ [PhysProofSoC]}` ← `integration/` [`PhysProofSystem`] + isolated `os-aeneas/`), and gate the clean `PhysProofISA.*` + `PhysProofOS.*` rename behind automated CI `lean4export 3.1.0` + `nanoda_lib 0.4.33` R2 proof regeneration.

## Local Build & Verification (Zero-Mathlib, Fast Local Builds)

```bash
# Layer 3–4: OS & Firmware (135 core axioms + 13 Aeneas + 8 QEMU ROMs + rustc parity)
cd os
lake build
cargo test --manifest-path firmware/Cargo.toml

# Layer 1–2: Silicon RTL & SoC (31 axioms + 9/9 mutants + Verilog + soc-wasm + Yosys)
cd ../silicon
lake build
cargo test --manifest-path crates/soc-wasm/Cargo.toml
```

## License

All packages in `physproof-system` are released under the [MIT License](LICENSE).
