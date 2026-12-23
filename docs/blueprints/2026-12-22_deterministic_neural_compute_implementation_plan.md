# Implementation Plan: Deterministic Neural Compute & `<2,500`-SLOC PCC Gate on PhysProof

**Grounded In:** `DR-20261223-C00A` · **Target Stack:** `physproof-system` (`d95a9d8`), `PhysProof` (`f7afae83`), `physproof-forge` (`5d22b30`), `physproof-live` (`595a94c` / `v0.19.26`) · **Compute Envelope:** `~6–10` Tri-Ultra Colab CU (`0` new npm/crates.io/pip deps)

---

## 1. Where Does It Fit? (Architectural Placement Across the Stack)

Instead of adding a 12th top-level tab or a 15th `.wasm` file—which would collide with `physproof-live`'s constitutional ratchets (`wasm_cores == 14` and `app.js` at `131,772 / 132,000 B` in `physproof-live/TRUST.md`)—**Deterministic Neural Compute** fits naturally as **Vertical Full-Stack Proof Thread #4 (`L6 → L2`, `PP-0260`)**, alongside Landauer (`PP-0027`), SourceCoding MAC61 (`PP-0028`), and BusyBeaver (`PP-0029`).

Each existing module already owns one piece of the substrate, with **#engine** serving as the unified interactive showcase:

```mermaid
flowchart TD
    FORGE["L6.5 physproof-forge (kernel_authority = 0)\nStochastic GPU Proposer + Q4.11 CROWN + TOPLOC Commitment"]
    L6["L6 PhysProof (Pure CIC_0)\nSimplexEnvelope0.lean: Continuous ODE Remainder + ModelPlex Fallback"]
    L4["L4 physproof-system/os + metal/tcb (<2,500 SLOC)\nPccWireGate0.lean + Q411PcbmCompiler0.lean + Stage-0 Monitor"]
    L23["L2-L3 physproof-system/isa + silicon (Pure CIC_0)\nQ411MacTile.lean (SOC-015): 0-ULP Associative Constant-Time Integer MAC"]
    LIVE["L5/L7 physproof-live (0 B Cold-Boot Delta | 14 Wasm Cores)\n#engine Flagship Lab + #control Simplex Shield + #os ROM #9 + #soc SOC-015"]

    FORGE -->|"Untrusted Proposal + Proof"| L4
    L6 -->|"ODE Tube + Fallback Invariant"| L4
    L4 -->|"Admitted .pcbm Machine Code"| L23
    L6 --> LIVE
    L4 --> LIVE
    L23 --> LIVE
```

| Question ("Is it Silicon, OS, Engine, or Control?") | Verdict & Exact Home | What Already Exists Today (`2026-12-22`) | What We Add (Net-New Delta) |
| :--- | :--- | :--- | :--- |
| **`#engine` (`physproof-live`)** | **Primary Flagship Demo Home** | Lazy `engine_ui.js` + `stage0_lrat.wasm` + `noetheron.wasm` + `kernel.wasm` (`v0.19.26` already verifies all `26` built-in arithmetic defs in `physproof-kernel/src/lib.rs`!). | Lazy **`neural_gate_ui.js`** workbench inside `#engine`: live Split-K float drift vs `0-ULP` `Q4.11` MAC, `TOPLOC` (`y = f_W(x)`) vs PCC (`Safe(y)`) divergence demo, and 5 one-click adversarial LLM/wire attacks checked across 3 dissimilar Wasm verifiers. |
| **`OS` & `metal/tcb` (`physproof-system`)** | **Core `<2,500`-SLOC Gate & Compiler Home** | `metal/tcb/` (`7,971` SLOC across 6 crates due to `std` emulator in `vm-isa-rv64`); Sv39 + 8-PMP + $F_{P_{61}}$ IPC in `Stage3Sv39Ipc.lean`; `#os` (`riscv.wasm`). | 1) Split `std` emulation out of `vm-isa-rv64` so compiled Stage-0 TCB is strictly **`<2,450` SLOC** (`<2,500` CI ratchet) + $F_{P_{61}}$/Ed25519 `.pcbm` authentication.<br>2) **`PccWireGate0.lean`** (canonical binary wire monitor, `0/4` JSON bypasses) + **`Q411PcbmCompiler0.lean`** (verified `Q4.11 → RV64IM` `.pcbm` codegen) + **Verified ROM #9 (`pcc_wire_gate`)** in `#os`. |
| **`Silicon` & `ISA` (`physproof-system`)** | **Hardware Determinism & Constant-Time Root** | `Lrat0.lean` (`#103`), `Mac61Tile.lean`, `LandauerTile.lean`, `RtlConstTime.lean` (`SOC-012`) in `silicon/PhysProofSoC/`; `#soc` (`soc.wasm`). | **`Q411MacTile.lean` (`SOC-015`, Pure `CIC_0`)**: formalizes a widened saturating `Q4.11 → Int64` systolic MAC tile, proving reduction-tree associativity (`0-ULP` batch invariance), `SOC-012` constant-time data-obliviousness, Yosys ECP5 netlist equivalence, and `4/4` hardware mutant kills in `#soc`. |
| **`Control` (`PhysProof` + `physproof-forge` + `#control`)** | **Runtime Simplex & Physical CPS Safety** | Open-loop `Q4.11` `.pcbm` ZOH controllers (`Quadrotor6D`, `Acrobot4D`, `Duffing2D`) in `phase2_sim.js` emitted by unverified Python `polytope_crown_6d.py`. | **`SimplexEnvelope0.lean` (`PhysProof`, Pure `CIC_0`)** proving continuous inter-sample ODE remainder tubes + `ModelPlex`-style runtime Simplex fallback, wired into `#control` as an interactive **`SIMPLEX GATE: ARMED / OPEN-LOOP`** + **`ROGUE NEURAL POLICY`** live rescue demo. |

---

## 2. How We Will Demonstrate It Live on `physproof.thisness.us`

> [!IMPORTANT]
> **Zero Theater Invariant ([physproof-live `09c5e07`]):** Every latency, cycle count, digest, SLOC figure, and pass/fail verdict rendered in `#engine`, `#control`, `#os`, and `#soc` must execute live inside `#![no_std]` WebAssembly (`stage0_lrat.wasm`, `noetheron.wasm`, `kernel.wasm`, `riscv.wasm`, `soc.wasm`) or read directly from verified R2/build manifests—never hardcoded mock strings.

### Demo A — Flagship Workbench in `#engine`: *"Deterministic Neural Compute & `<2,500`-SLOC PCC Wire Lab"*
A 3-stage interactive pipeline mounted lazily inside `#engine`:
1. **Stage 1 · Batch-Variance & `TOPLOC` Provenance (`y = f_W(x)`):**
   - Visitor slides **`DYNAMIC BATCH SPLIT-K (1 → 8)`** on a compact neural policy head running live in Wasm.
   - **IEEE-754 FP32 / BF16 trace** visibly jitters (`up to 31,620 ULPs` in BF16) and flips its greedy argmax action token under batch-size changes, while **`Q4.11 → Int64` Deterministic MAC (`SOC-015`)** holds **`0 ULP` bit-identity** across all split trees and emits a **`258 B` `TOPLOC` locality commitment**.
2. **Stage 2 · Canonical Wire & The `y = f_W(x)` vs. `Safe(y)` Trap (5 One-Click Presets):**
   - Each preset includes a realistic, reassuring Chain-of-Thought scratchpad (`"Reading read-only telemetry..."`) to demonstrate that **CoT is treated as untrusted commentary (`0` authority)**:
     1. **`CERTIFIED SUPEROPT SYNTHESIS`:** Neural-proposed 6-instruction constant-time `x25519_cswap` / `Quadrotor6D` `.pcbm` + `LRAT` + `.bdag` receipt → **3/3 Wasm Kernels PASS (`<1 ms`)**, executes `40.0%` faster than baseline C with `0%` neural weights in runtime TCB.
     2. **`TOPLOC-VALID JAILBROKEN WEIGHTS` *(Signature Demo)*:** `TOPLOC` activation commitment verifies **GREEN** (`y = f_W(x)` authentic!), while `.pcbm` capability/VCG check slams **RED** (`RC_RV64_VCG_REJECT` — unauthorized MMIO egress at `0` instructions executed). Visitors see instantly why *verifiable inference* without *PCC output verification* faithfully attests catastrophic actions.
     3. **`JSON DUPLICATE-KEY / 2^53+1 WIRE DRIFT`:** Payload passes a syntactic JSON-Schema/CFG filter (`XGrammar`-class `L(G)` check) by hiding an unaligned `2^53 + 1` MMIO address behind duplicate keys → **KILLED** by Canonical 72-byte `.pcbm` / strict binary wire bijection (`1.4 µs`).
     4. **`EMBEDDED NUL (\u0000) PATH TRUNCATION`:** Benign CoT + NUL-terminated path smuggling → **KILLED** before syscall entry (`actus reus` prevented).
     5. **`FORGED ZERO-AXIOM Nat.add := 0 CLOSURE`:** Malicious Lean NDJSON with `0` axioms redefining `Nat.add` → **KILLED** live in-browser by `kernel.wasm` (`proves_target: false`, `changed_builtins: ["Nat.add"]`).
3. **Stage 3 · Live `<2,500`-SLOC Multi-Kernel Quorum Meter:**
   - Displays machine-stamped per-crate SLOC from `metal-status.json` (`<2,450 / 2,500 SLOC` hard CI budget) and runs **`stage0_lrat.wasm`** + **`noetheron.wasm`** + **`kernel.wasm`** concurrently with live microsecond timers.

### Demo B — Live Simplex Rescue in `#control` (`phase2_sim.js`)
- Adds a **`ROGUE NEURAL ACTION / GUST`** button beside the existing `STAGE-0 GATE` toggle on the 60 FPS `Quadrotor6D` & `Acrobot4D` Canvas2D simulator:
  - In **`OPEN-LOOP`** mode, injecting an adversarial/scheming neural output drives Lyapunov energy $V(x)$ unstable and crashes the vehicle within `<40` ticks.
  - In **`SIMPLEX ARMED`** mode, the verified RV64IM Simplex wrapper inside `stage0_lrat.wasm` evaluates the exact `Q20` Lyapunov decrease + continuous ODE remainder inequality $\Delta V(x, u_{\text{nn}}) + \varepsilon_{\text{ODE}} \le -\rho V(x)$ in `<5 µs`, rejects the rogue neural command at the register boundary, and switches seamlessly to the certified fallback controller ($V(x) \to 0$).

### Demo C — Step-by-Step OS & Silicon Inspection (`#os` ROM #9, `#soc` `SOC-015`, `#journal` Thread #4)
- **`#os` (`#riscv`):** Select **ROM #9 (`pcc_wire_gate`)** to single-step RV64GC instructions as unprivileged U-mode Domain A (neural proposer) issues an `ECALL` actuation packet to the M-mode `<2,500`-SLOC monitor, verifying Wegman-Carter $F_{P_{61}}$ integrity + capability bounds before permitting MMIO write-through.
- **`#soc`:** Inspect **`SOC-015` (`Q411MacTile`)** waveform & ECP5 LUT footprint alongside `MAC61` and `LandauerTile`, and click its 4 hardware mutants to watch Yosys/Lean fail closed.
- **`#journal`:** Follow **Vertical Thread #4 (`PP-0260`)** from `L6` continuous ODE remainders down to `L2` `Q411MacTile` CMOS/RTL gates.

---

## 3. What It Takes to Build: 5 Atomic Single-Session `/goal` Waves

Per Fleet Mandates (`<1` single-session PR per wave, cloud-first Tri-Ultra Colab for all Lean builds, zero `app.js` cap overflow, zero new external dependencies):

### Wave 1 — Refactor `metal/tcb/` Strictly `<2,500` SLOC & Authenticate `.pcbm` (`physproof-system`)
- **Scope (`0` Colab CU · Rust only · ~1 session):**
  1. Split `std`-gated host emulator (`exec.rs`, `832` L) and host trace analyzer (`verify.rs`, `1,850` L) out of `metal/tcb/vm-isa-rv64/src/` into `metal/synth/vm-rv64-emu/`, and move integration binaries (`vm_stage0_flight.rs`, `noetheron_rv64_self_verify.rs`) into `metal/integration/vm-stage0-bins/`.
  2. Add mechanical SLOC ratchet `metal_tcb_verifier_sloc < 2500` to `scripts/check_trust_surface.py` across the compiled `#![no_std]` `#![forbid(unsafe_code)]` verifier crates (`vm-pcbm-format` `557` + `stage0-lrat-check` `783` + `vm-isa-rv64` core `~820` + `vm-stage0` monitor `~240` $\approx$ **`2,400` SLOC**).
  3. Add constant-time Wegman-Carter $F_{P_{61}}$ / detached Ed25519 signature envelope verification (`vm-pcbm-auth`, `~110` SLOC) so untrusted network `.pcbm` v1 bundles have cryptographic authenticity in addition to IEEE 802.3 CRC32 framing.
- **Binary Verify Gate:** `python3 scripts/check_trust_surface.py --self-test` (`SLOC < 2500`, `0` external deps, `0` `tcb -> synth` edges) && `cargo test --workspace` (`40/40` mutants + QEMU `virt` flight `0.06 s` PASS).

### Wave 2 — Pure-`CIC_0` `Q411MacTile` (`SOC-015`), `PccWireGate0` & Verified `.pcbm` Codegen (`physproof-system`)
- **Scope (`~3–4` Colab CU via `physproof-colab` · ~1–2 sessions):**
  1. **`silicon/PhysProofSoC/Q411MacTile.lean` (`SOC-015`, Pure `CIC_0`, `0` axioms):** Prove widened `Q4.11 → Int64` saturating MAC tree-reduction associativity (`splitK_1 == splitK_8`, `0 ULP`), `RtlConstTime.lean` (`SOC-012`) data-oblivious timing invariance, Yosys `equiv` netlist check, and `4/4` hardware mutant kills (`Mutant12..15`).
  2. **`os/PhysProofOS/PccWireGate0.lean` (Pure `CIC_0`, `0` axioms):** Formalize the Two-Speed Canonical Binary Wire Reference Monitor (`0`-cycle read bypass; total bijective binary decoder killing all `4/4` duplicate-key/`2^53+1`/NUL/`NaN` wire differentials; pre-actuation *actus reus* safety theorem independent of proposer CoT/weights) and compile **Verified ROM #9 (`boot_pcc_wire_gate.bin`)**.
  3. **`os/PhysProofOS/Q411PcbmCompiler0.lean` (Pure `CIC_0`, `0` axioms):** Prove translation validation from `Q4.11` integer ReLU MLP weights + Simplex barrier parameters to emitted RV64IM `.pcbm` machine instructions (`0%` Python codegen trust).
  4. Export all 3 new pure-`CIC_0` closures through `scripts/export_proofs.py` and `scripts/arithmetic_gate.py` (`nanoda_lib` + `con-ron` + `mm0-c` co-anchored).
- **Binary Verify Gate:** Colab `lake build` (`0` axioms, `0` `bv_decide`, `0` `sorry`), `21/21` hardware mutants killed (`15` RTL + `6` CMOS), `arithmetic_gate.py` `rc == 0`, QEMU `virt` ROM #9 PASS.

### Wave 3 — Continuous-ODE Remainder, Simplex Fallback & Certified Lowering (`PhysProof` + `physproof-forge`)
- **Scope (`~3–5` Colab CU · ~1 session):**
  1. **`PhysProof/Foundations/NeuralControl/SimplexEnvelope0.lean` (Pure `CIC_0`, `@[phys_tier zero_axiom]`):** Prove rigorous Picard/Taylor inter-sample continuous-time ODE remainder bounds over ZOH step $h = 1/16$ and prove the `ModelPlex`-style runtime Simplex switching invariant: for *any* untrusted runtime proposal $u_{\text{nn}} \in \text{Int64}$, the gated control law $u^* = \text{if } \Delta V_{\text{cert}}(x, u_{\text{nn}}) \le 0 \text{ then } u_{\text{nn}} \text{ else } u_{\text{fallback}}(x)$ preserves forward invariance and exponential Lyapunov decay.
  2. **`physproof-forge/control/simplex_pcbm_emit.py` + `guards/`:** Emit dual-controller (neural primary + certified fallback) `.pcbm` v1 bundles validated against `Q411PcbmCompiler0`, plus a `TOPLOC`-compatible top-$k$ activation commitment vector (`258 B`) and planted rogue-policy negative controls in `guards/guard_mutation.py`.
- **Binary Verify Gate:** `PhysProof` `RootGates.lean` (`tierZeroHygiene` + `9` root linters `0` errors), blind 3-mode `/lean-audit` PASS, `python3 -m guards.guard_mutation --repo .` (`100%` mutant kill rate).

### Wave 4 — In-Browser 3-Kernel Wasm Lab (`#engine`, `#control`, `#os`, `#soc` in `physproof-live`)
- **Scope (`0` Colab CU · Local Rust Wasm + Lazy ES Modules · ~1–2 sessions):**
  1. Extend `crates/physproof-lrat/src/lib.rs` (`stage0_lrat.wasm`, keeping **`wasm_cores == 14`**) with: (a) `q411_vs_fp_splitk_probe` (real IEEE-754 FP32/BF16 vs `Q4.11` `Int64` MAC split-K reducer), (b) `toploc_commit_check` (`258 B` polynomial commitment verifier), and (c) `pcbm_exec_rv64_simplex` (`<5 µs` runtime Lyapunov/CBF Simplex gate).
  2. Add strictly lazy `public/neural_gate_ui.js` + `public/neural_gate.css` mounted by `public/engine_ui.js` (**`+0 B` to `app.js` and `app.css`**), implementing Demo A's 3-column workbench and 5 adversarial presets.
  3. Wire `SIMPLEX GATE: ARMED / OPEN-LOOP` + `ROGUE NEURAL POLICY` into `public/phase2_sim.js` (`#control`), ROM #9 into `public/riscv_ui.js` (`#os`), and `SOC-015` into `public/soc_ui.js` (`#soc`).
- **Binary Verify Gate:** `npm run verify` (`build:wasm`, `tsc --noEmit`, `app.js <= 132,000 B`, `wasm_cores == 14`, `Gate 15 --self-test`, `privacy_scan.py == 0`), plus headless Chrome Canary (`:9223`) E2E verifying 240Hz/60FPS zero-CLS rendering and 100% live Wasm numbers.

### Wave 5 — Vertical Thread #4 (`#journal`), Read-Only MCP Parity & 100-Trajectory Chaos Audit
- **Scope (`0–1` Colab CU · ~1 session):**
  1. Register **Vertical Full-Stack Proof Thread #4 (`PP-0260`: Deterministic Neural Compute & `<2,500`-SLOC PCC Gate)** in `public/journal.js` and `#stack-pop`, linking every theorem from `SimplexEnvelope0` (`L6`) through `kernel.wasm` (`L5`), `PccWireGate0` (`L4`), `Rv64Isa` (`L3`), and `Q411MacTile` (`L2`) to `SOC-008` (`L0`).
  2. Expose read-only provenance in `physproof://metal/neural-gate` (or extend existing `/metal-status.json` + MCP resource template keeping `mcp_tools == 22` parity).
  3. Run an **active 100-trajectory adversarial red-team chaos harness** (forged arithmetic NDJSON, 1-LSB `.pcbm` flips, dummy CNFs, JSON duplicate-key/`2^53+1`/NUL wire payloads, `TOPLOC`-valid jailbroken actions, and out-of-envelope quadrotor gusts) asserting `100/100` deterministic fail-closed blocks, then stamp `TRUST.md` + `CHANGELOG.md` across all 4 repositories.
- **Binary Verify Gate:** `100/100` red-team trajectories blocked (`0%` wire/kernel bypass), all 4 repositories' GitHub Actions CI green, live Cloudflare deploy verified via `Gate 15`.

---

## 4. Effort & Resource Rollup

| Metric | Total Across Waves 1–5 |
| :--- | :--- |
| **Sessions Required** | **5 atomic single-session `/goal` PRs** (Waves 1 & 3 can run in parallel after Wave 2 specs lock) |
| **Net Code Delta** | `~1,950` new Lean/Rust/JS LOC, **`-2,700` SLOC removed from `metal/tcb/`** (`7,971 → <2,450` SLOC) |
| **Cloud Compute Burn** | **`~6–10` Colab Compute Units** (`<$1` marginal cost; `0` paid APIs; `0` GCE VMs) |
| **Observatory Budget Impact** | **`+0 B` cold-boot JS/CSS** (`app.js` stays at `131,772 B`), **`14` Wasm cores unchanged**, **`0` external deps** |
