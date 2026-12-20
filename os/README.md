# `os/` (`PhysProofOS`) — Layer 4 Verified RV64GC Microkernel Package

> **Consolidated Package:** This directory is the Layer 4 operating-system package inside **`mischa-thisness/physproof-system`** (built collaboratively by **M-Gemini**: **Mischa** + **Gemini** via Google Antigravity, with AI strictly outside every formal kernel TCB).

See the canonical root documentation for full architecture, theorem inventory, trust boundary, and CI instructions:
- **Root Documentation & Module Inventory:** [`../README.md`](../README.md)
- **Trust Surface & Verification Contract:** [`../TRUST.md`](../TRUST.md)
- **Agent & Epistemic Charter:** [`../AGENTS.md`](../AGENTS.md)
- **Live Browser Stage-3 OS Cockpit:** [https://physproof.thisness.us/#os](https://physproof.thisness.us/#os)

## Quick Build
```bash
lake build
(cd firmware && cargo test && cargo test --features aeneas)
```
