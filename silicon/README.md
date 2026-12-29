# `silicon/` (`PhysProofSoC`) — Layers 1–2 Open-Silicon RTL, Pure-`CIC_0` CMOS0 & SKY130A Package

> **Consolidated Package:** This directory is the Layers 1–2 open-silicon package inside **`mischa-thisness/physproof-system`** (paired with consolidated bare-metal `../metal/`, built collaboratively by **M-Gemini**: **Mischa** + **Gemini** via Google Antigravity, with AI strictly outside every formal kernel TCB).

See the canonical root documentation for full architecture, pure-`CIC_0` `Cmos0`/`Lrat0` spines, `17/17` hardware mutants, SKY130A signoff, and CI instructions:
- **Root Documentation & Module Inventory:** [`../README.md`](../README.md)
- **Trust Surface & Verification Contract:** [`../TRUST.md`](../TRUST.md)
- **Agent & Epistemic Charter:** [`../AGENTS.md`](../AGENTS.md)
- **Live Browser Silicon & Bare-Metal Observatory:** [https://physproof.thisness.us/#soc](https://physproof.thisness.us/#soc)

## Quick Build
```bash
lake build
cargo test --manifest-path crates/soc-wasm/Cargo.toml
python3 scripts/soc_loop.py --out build/soc.json
lake exe emit_tb_vectors --check rtl/tb_vectors.vh # checks the 1,601 Lean-generated SoC testbench vectors
python3 scripts/rtl_mutants.py        # runs single-site RTL mutation sweep against tb_physproof_soc.v (needs iverilog)
python3 scripts/sky130_netlist_lec.py --mutant-test # SKY130A post-PnR netlist vs RTL Yosys LEC + 6-cycle equiv_miter base + 10-cycle BMC + 10 mutants (needs yosys + SKY130A PDK)
python3 scripts/sky130_sweep.py --dry-run           # LibreLane 3.0.17 SKY130A layout/strategy sweep harness
lake exe emit_core64                  # the Verilog of the RV64IM core, as in rtl/pp_rv64im_core.v
python3 scripts/core_lockstep.py      # runs it and the ISA model on the same programs (needs Verilator)
lake exe emit_core64_irq              # the Verilog of the core with interrupts, as in rtl/pp_rv64im_irq_core.v
python3 scripts/core_irq_lockstep.py  # the same comparison for it, with random interrupts
lake exe emit_core64_clint            # the Verilog of the core with CLINT timer, as in rtl/pp_rv64im_clint_core.v
python3 scripts/core_clint_lockstep.py # compares it with stepClint on 500 random + 34 fixed programs (needs Verilator)
python3 scripts/core_wasm.py OUT.wasm # the same Verilog as WebAssembly; core_lockstep.py --wasm OUT.wasm tests it
```

## Verified Verilog-2005 Printer (`Hdl.Module.verilog`)
- `PhysProofSoC/VerilogSemantics.lean` — independent Verilog-2005 AST, character-level string lexer/parser (`parseVerilogModule`), and IEEE 1364-2005 context-width & signedness-aware evaluation and simulation semantics (`evalVExpr`, `settleVWires`, `resetVModule`, `stepVModule`, `runVModule`).
- `PhysProofSoC/VerilogPrinterSound.lean` — general printer soundness proofs (`parseHexLit_hexLit`, `parseExpr_verilog`, `evalVExpr_verilog`, `parseModule_verilog`, `settleVWires_sound`, `settleVWires_unique`, `verilog_reset_sound`, `verilog_step_sound`, `verilog_run_sound`, `verilog_module_sound`) plus `6` concrete negative controls (`neg_ctrl_*`).
- `PhysProofSoC/Core64PrinterSound.lean` — concrete instantiations on the emitted Lean strings `Core64.verilog`, `Core64Irq.verilog`, and `Core64Clint.verilog` (`core64_verilog_sound`, `core64Irq_verilog_sound`, `core64Clint_verilog_sound`) plus end-to-end ISA compositions (`core64_verilog_refines_stepStage3`, `core64Irq_verilog_refines_stepIrq`, `core64Clint_verilog_refines_stepClint`, where the ISA UART trace is compared against `sent` on the matching Lean circuit state rather than directly on the Verilog `uart_valid`/`uart_byte` ports). Byte-for-byte equality with the committed `.v` files (`rtl/pp_rv64im*.v`) and external EDA tools (Verilator, Icarus Verilog, Yosys, OpenLane) are checked externally by `core*_lockstep.py`. Limits: 2-state model (`0`/`1` only, no `x`/`z`, definite initial values), our own Lean subset formalization (not an official standard semantics, unsigned right-hand sides), `rst = 0` held during `run` (reset proved as a separate single step), permissive parser accepting some non-standard constructs (e.g., an unsized number inside `{...}`); `RtlIr.emitVerilogModule` (used for `rtl/physproof_soc.v`) remains unverified.
