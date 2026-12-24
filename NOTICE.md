# Third-party software

The code of this repository is under the [MIT licence](LICENSE). It copies no third-party source file. It builds with, or publishes binaries of, the following works, under their own licences.

| Work | Used by | Shipped from here? | Licence |
| :--- | :--- | :--- | :--- |
| [Lean 4](https://github.com/leanprover/lean4) v4.37.0 | All Lean packages | No | Apache-2.0 |
| [Mathlib](https://github.com/leanprover-community/mathlib4) v4.37.0 | `os-aeneas/` only | No | Apache-2.0 |
| [Aeneas](https://github.com/AeneasVerif/aeneas), revision `ab0f2177` | `os-aeneas/` only: its Lean library, and the tool that generated `os-aeneas/PhysProofOS/Firmware.lean` | No. `os-aeneas/lakefile.toml` fetches the [fork](https://github.com/mischa-thisness/aeneas) at `ed8622ce`, which changes one line for Lean v4.37.0 | Apache-2.0 |
| [`nanoda_lib`](https://github.com/ammkrn/nanoda_lib) 0.4.33, revision `7aa17cf6`, by ammkrn | `scripts/nanoda-verify/`, `scripts/nanoda-wasm/` | Only as part of programs that you build | Apache-2.0 |
| Rust crates that those two programs need: `adler2`, `cfg-if`, `crc32fast`, `equivalent`, `flate2`, `hashbrown`, `indexmap`, `itoa`, `memchr`, `miniz_oxide`, `num-bigint`, `num-integer`, `num-traits`, `rustc-hash`, `semver`, `serde`, `serde_core`, `serde_json`, `simd-adler32`, `zmij` | `scripts/nanoda-verify/`, `scripts/nanoda-wasm/` | Only as part of programs that you build | MIT, most also Apache-2.0 |
| [Sail RISC-V model](https://github.com/riscv/sail-riscv) 0.17.1 | The CI job that compares the machine models with it | No, CI downloads its release | BSD-2-Clause |
| [SKY130 process design kit](https://github.com/google/skywater-pdk) and [LibreLane](https://github.com/librelane/librelane) | The layout flow of `silicon/` | Only the positions and names of its cells, in the layout data that the site shows | Apache-2.0 |

If you publish a program that contains `nanoda_lib` or the crates, include their licence texts. `physproof-live` does this in [`public/licenses/`](https://github.com/mischa-thisness/physproof-live/tree/main/public/licenses).
