# PhysProof System (`mischa-thisness/physproof-system`)

Unified, zero-Mathlib, MIT-licensed Lean 4 (`leanprover/lean4:v4.36.0`) formal verification stack for the **RISC-V ISA contract (Layer 3)**, **bare-metal firmware & Stage-3 Sv39 microkernel (Layer 4)**, and **verified RTL System-on-Chip + SKY130A open silicon (Layers 1–2)**.

- **Live Observatory:** [https://physproof.thisness.us/#os](https://physproof.thisness.us/#os) · [https://physproof.thisness.us/#soc](https://physproof.thisness.us/#soc)
- **Companion Repositories (3-Repo Cohesion-Aligned Stack):**
  - **Layer 6 (Formal Physics, CC0-1.0):** [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof)
  - **Layers 1–4 (Silicon, ISA, Firmware & OS, MIT):** `mischa-thisness/physproof-system` *(this repository)*
  - **Layers 5 & 7 (`nanoda_lib` Wasm Kernel & Observatory, MIT):** [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live)
- **Release History:** [CHANGELOG.md](CHANGELOG.md)

## Repository Layout (Wave 2 Strict Diamond Split)

```text
physproof-system/
├── lean-toolchain               # Pinned leanprover/lean4:v4.36.0 (CI-checked plain-text parity across all 5 packages)
├── physproof-system.code-workspace
├── .github/workflows/           # Path-filtered, SHA-pinned CI (ci-os.yml, ci-silicon.yml, ci-proofs.yml)
├── scripts/
│   ├── export_proofs.py         # Reproducible lean4export 3.1.0 + nanoda_lib 0.4.33 export/verify/R2 publisher (23 closures)
│   └── nanoda-verify/           # Native Rust verifier pinned to upstream nanoda_lib 0.4.33
├── isa/                         # Layer 3 (`PhysProofISA`, zero deps): Rv64Isa, pure Sv39Mmu, Stage3Isa, ItsCrypto
├── os/                          # Layer 4 (`PhysProofOS`, depends ONLY on ../isa): BootProof, SecurityProof, Microkernel,
│                                #   Stage3Sv39Ipc, P61Rv64Mac, RustcValidation, #![no_std] firmware, QEMU virt ROMs
├── os-aeneas/                   # Isolated Aeneas refinement package (`PhysProofOSAeneas`, depends on ../isa + aeneas):
│                                #   PhysProofOS.Firmware & PhysProofOS.FirmwareRefinement (13 theorems)
├── silicon/                     # Layer 1–2 (`PhysProofSoC`, depends ONLY on ../isa — ZERO os/ dep): RtlIr -> Verilog-2005,
│                                #   Mac61Tile, LandauerTile, SocCore, RefinementProof, SiliconScopeLedger, 9/9 killed mutants,
│                                #   Yosys ECP5 + 8/8 equiv, crates/soc-wasm, SKY130A LibreLane 3.0.17
└── integration/                 # Cross-layer bridge (`PhysProofSystem`, depends on ../isa, ../os, ../silicon):
                                 #   BootVerification (all 10 ROMs on RTL) & emit_soc Verilog/manifest emitter
```

## Local Build & Verification (Zero-Mathlib Core Diamond)

```bash
# Layer 3: Pure ISA & ITS Crypto (zero deps)
(cd isa && lake build)

# Layer 4: OS & Firmware (135 core axioms + 8 QEMU ROMs + rustc 1.100.0 TV)
(cd os && lake build && cargo test --manifest-path firmware/Cargo.toml)

# Layer 4 (Isolated): Aeneas Rust->Lean Firmware Refinement (13 theorems)
(cd os-aeneas && lake build)

# Layer 1–2: Silicon RTL & SoC (zero os/ dep, 24 SoC + 7 integration = 31 axioms, 9/9 killed mutants)
(cd silicon && lake build && cargo test --manifest-path crates/soc-wasm/Cargo.toml)
(cd integration && lake build)

# Reproducible Independent Kernel Export (23 ISA/OS/SoC closures via lean4export 3.1.0 + nanoda_lib 0.4.33)
python3 scripts/export_proofs.py --out-dir build/proofs
```

## License

All packages in `physproof-system` are released under the [MIT License](LICENSE).
