# PhysProof System — Executive Council Decisions, Deep Research & Blueprints

Public archive of adversarial Executive Council deliberations, primary-source Deep Research dossiers, and hardware/OS blueprints governing **`mischa-thisness/physproof-system`** (Layers 1–4: zero-Mathlib `PhysProofISA`, `PhysProofOS`, `PhysProofSoC`, consolidated `metal/`, and `PhysProofSystem`), made by Mischa with AI models ([who does what](../README.md#ai-authorship-provenance-metadata--license)).

What to work on next, with a check for each step: [ROADMAP.md](ROADMAP.md).

All documents in this archive have been scrubbed of local workstation paths, hostnames, private endpoints, and personal metadata.

---

## 1. Executive Council Decision Records (`docs/council/`)

| ID / Date | Verdict | Consensus | Paired Dossier | Document |
| :--- | :--- | :---: | :--- | :--- |
| `CNL-20261220-BC75` (2026-12-19) | `APPROVE_WITH_GATES` (91%) | 7/7 | [DR-20261220-1C48](research/DR-20261220-1C48_verified_metal_physproof_synthesis.md) | [Consolidate Verified Metal via Modified Option A+ Behind Hard PR-0 Gate](council/CNL-20261220-BC75_verified_metal_consolidation.md) |
| `CNL-20261209-2612` (2026-12-09) | `APPROVE_WITH_GATES` (91%) | 6/7 | [DR-20261209-0407](research/DR-20261209-0407_alphaproof_code_physproof.md) | [AlphaProof Code Clean-Room Integration Charter Across the PhysProof Stack](council/CNL-20261209-2612_alphaproof_code_charter.md) |
| `CNL-20261212-8DD8` (2026-12-12) | `DEFER_FOR_TEST` (88%) | 5/7 *(2/7 `REJECT` trigger)* | [DR-20261209-9BB2](research/DR-20261209-9BB2_agentic_verified_rsi_nl_lean_kernel.md) | [Defer Four-Plane Kernel RSI; Hold Option C, Then 3-Card RV64 Spike](council/CNL-20261212-8DD8_verified_kernel_rsi_charter.md) |
| `CNL-20261209-F1FD` (2026-12-08) | `REJECT` (94%) | 7/7 | [DR-20261209-7728](research/DR-20261209-7728_nocompiler_physproof_integration.md) | [Reject NoCompiler Integration & Pattern A; Ship Indigenous PhysProof Epistemic Gates](council/CNL-20261209-F1FD_nocompiler_rejection_epistemic_gates.md) |
| `CNL-20261207-3370` (2026-12-07) | `APPROVE_WITH_GATES` (92%) | 7/7 | [DR-20261206-TACIT](research/DR-20261206-TACIT_tacit_research_physproof_nullg.md) | [Lock Zero-Churn `physproof-system` Phase 1; Defer `nullg-vane` H16/H17 Search](council/CNL-20261207-3370_phase1_physproof_nullg_tacit.md) |

---

## 2. Deep Research Dossiers (`docs/research/`)

| ID / Date | Grade · Conf | Primary Ratio | Document |
| :--- | :---: | :---: | :--- |
| `DR-20261223-C00A` (2026-12-22) | `B` · 82% | 99% | [<2,500-SLOC Multi-Kernel PCC Gates & Certified Deterministic Neural Compute](research/DR-20261223-C00A_pcc_deterministic_neural_compute.md) |
| `DR-20261220-1C48` (2026-12-19) | `A` · 91% | 88% | [Verified Metal & PhysProof: Architecture, Mission, Systems SOTA & Engine Synthesis](research/DR-20261220-1C48_verified_metal_physproof_synthesis.md) |
| `DR-20261213-D264` (2026-12-13) | `A` · 92% | 91% | [Proof-Carrying Global Compute: Engineering, Citizen-PoVW & Statutory Policy Blueprint](research/DR-20261213-D264_proof_carrying_global_compute_blueprint.md) |
| `DR-20261209-0407` (2026-12-09) | `B` · 88% | 100% | [AlphaProof Code (Signal) Primary Due Diligence Across the PhysProof Stack](research/DR-20261209-0407_alphaproof_code_physproof.md) |
| `DR-20261209-9BB2` (2026-12-09) | `B` · 82% | 99% | [End-to-End Agentic Verified Recursive Self-Improvement: Natural Language → Lean 4 → Kernel Machine Code](research/DR-20261209-9BB2_agentic_verified_rsi_nl_lean_kernel.md) |
| `DR-20261209-7728` (2026-12-08) | `A` · 95% | 95% | [Integrating `nullg-NoCompiler` (`v0.1.5`) with the PhysProof 4-Repo Verified Stack](research/DR-20261209-7728_nocompiler_physproof_integration.md) |
| `DR-20261206-TACIT` (2026-12-07) | `A` · 91% | 95% | [Tacit Research Kernel-Checked Machine-Code Optimization: Applicability to PhysProof & NullG](research/DR-20261206-TACIT_tacit_research_physproof_nullg.md) |

---

## 3. Companion Blueprints (`docs/blueprints/`)

- [Deterministic Neural Compute & `<2,500`-SLOC PCC Gate — 4-Repo Implementation Plan (2026-12-22)](blueprints/2026-12-22_deterministic_neural_compute_implementation_plan.md)
- [PhysProof-SoC — Initial Architectural Blueprint (`v0.1` → `v1.0`, 2026-12-05)](blueprints/2026-12-05_physproof_soc_blueprint.md)

---

## 4. Consolidated Bare-Metal Specifications & Receipts (`docs/metal/`)

Migrated from the archived `verified-metal` repository into `physproof-system` per `CNL-20261220-BC75`:

| Date | Type | Document |
| :--- | :--- | :--- |
| 2026-12-18 | Receipt | [Bare-Metal 3-ISA Control Flight & Real Headless QEMU `qtest` Interleaved BBC Receipt](metal/BARE_METAL_FLIGHT_AND_QTEST_BBC_RECEIPT.md) |
| 2026-12-17 | Receipt | [3-ISA `x86_64` (`EPT`+`VT-d`), Interleaved BBC Active $L^*$ & `U3` Scale-Up Fuzzing Receipt](metal/X86_64_BBC_AND_U3_SCALE_RECEIPT.md) |
| 2026-12-17 | Receipt | [Dual-ISA AArch64 (`EL2`) & `U3` `metal-smt` Differential Fuzzing Receipt](metal/AARCH64_AND_U3_FUZZ_RECEIPT.md) |
| 2026-12-16 | Blueprint | [Verified Metal — Deep Architectural Specification (`v0.1.0`)](metal/ARCHITECTURE.md) |
| 2026-12-16 | Blueprint | [Top 90% Global Hardware Target Matrix (`HARDWARE_90PCT.md`)](metal/HARDWARE_90PCT.md) |
| 2026-12-16 | Blueprint | [Custom `QF_ABV` SMT Solver (`metal-smt`) — From-Scratch Engineering Plan](metal/SMT_SOLVER_PLAN.md) |
| 2026-12-16 | Blueprint | [Custom Automated Hypervisor Trace Learning (`Trace2FSM`) — Engineering Build Plan](metal/TRACE2FSM_PLAN.md) |

---

## 5. Cross-Stack Research & Council Archives

- **[`PhysProof/docs/`](https://github.com/mischa-thisness/PhysProof/blob/main/docs/README.md)** — Includes `CNL-20261207-D1C5` (locking `physproof-system` to permanent zero-Mathlib 2A), `DR-20261207-LPDE` (LeanPDE audit), `DR-20261208-35C9` (8-layer RSI), `DR-20261208-DDFC` / `CNL-20261208-CE02` (2026 stack upgrades), `2026-12-06_ergodis_council_evaluation.md`, `2026-12-06_physproof_monorepo_council_audit.md` (which created `physproof-system`), and the 8-layer full-stack report.
- **[`physproof-live/docs/`](https://github.com/mischa-thisness/physproof-live/blob/main/docs/README.md)** — Observatory UI Council, bare-metal benchmark dossier, and live telemetry audits.
- **[`physproof-forge/docs/`](https://github.com/mischa-thisness/physproof-forge/blob/main/docs/README.md)** — Layer 6.5 off-kernel CEGIS, CROWN BaB, Waves 0–3 empirical campaign blueprints, and Gate-0 anti-Goodhart guard specifications.
- **[`nullg/docs/`](https://github.com/mischa-thisness/nullg/blob/main/docs/README.md)** — Companion Apple Silicon distro Council audits and Gate 0A–0C hardware qualification records.
