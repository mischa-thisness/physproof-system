import PhysProofSoC.VerilogPrinterSound
import PhysProofSoC.Core64
import PhysProofSoC.Core64Correct
import PhysProofSoC.Core64IrqPrint
import PhysProofSoC.Core64IrqCorrect
import PhysProofSoC.Core64ClintPrint
import PhysProofSoC.Core64ClintCorrect

/-!
# PhysProofSoC.Core64PrinterSound — Verified Verilog-2005 Printer Soundness for All Three RV64IM Cores

Instantiates the general Verilog-2005 printer soundness theorem (`VerilogPrinterSound.verilog_module_sound`)
on all three real emitted RV64IM processor cores in this repository, and composes each result with
the corresponding ISA refinement theorem (`Core64.core64_correct`, `Core64Irq.core64_irq_correct`,
`Core64Clint.core64_clint_correct`) end-to-end from parsed Verilog-2005 text to `runStage3`/`stepStage3`,
`runIrq`/`stepIrq`, and `runClint`/`stepClint`:
- `Core64.core` → `Core64.verilog` (`core64_verilog_sound`, `core64_verilog_refines_stepStage3`)
- `Core64Irq.coreIrq` → `Core64Irq.verilog` (`core64Irq_verilog_sound`, `core64Irq_verilog_refines_stepIrq`)
- `Core64Clint.coreClint` → `Core64Clint.verilog` (`core64Clint_verilog_sound`, `core64Clint_verilog_refines_stepClint`)

For each core, this module discharges every static side condition required by `NamesWf` and `ModuleWf`
(valid non-keyword IEEE 1364-2005 identifiers, global declaration uniqueness, completeness of all
register/wire/memory lists, strict bit-width positivity, combinational acyclicity, and expression
printability), and proves that parsing the exact emitted Lean Verilog string under `parseVerilogModule`
succeeds and matches both synchronous reset and arbitrary `n`-cycle simulation of the corresponding
Lean `Hdl.Module` bit-for-bit on every register, memory cell, combinational wire, and output port.

**Scope boundary (what is NOT proved here):**
- Each theorem here is about the emitted Lean string (`Core64.verilog`, `Core64Irq.verilog`,
  `Core64Clint.verilog`); byte-for-byte equality with the committed `.v` files
  (`silicon/rtl/pp_rv64im_core.v`, `pp_rv64im_irq_core.v`, `pp_rv64im_clint_core.v`) and external
  EDA simulator/synthesizer behavior (Verilator, Icarus Verilog, Yosys, OpenLane) are checked
  externally by `core_lockstep.py`, `core_irq_lockstep.py`, and `core_clint_lockstep.py`.
- `PhysProofSoC.Verilog` is our own formalization of the IEEE 1364-2005 subset written in Lean,
  not an official standard semantics.
- It is a 2-state model (`0`/`1` only, no `x`/`z`) starting from a definite value in every register
  and memory cell (power-on unknown state is not covered).
- The `run` theorems hold `rst = 0` in every cycle; reset is proved as a separate single step
  (`resetVModule` / `verilog_reset_sound`).
- The parser accepts some constructs the standard forbids (e.g., an unsized number inside `{...}`),
  so `"parses"` does not mean `"legal Verilog-2005"`.
-/

namespace PhysProofSoC.Core64PrinterSound

open PhysProofSoC.Hdl
open PhysProofSoC.Verilog
open PhysProofSoC.VerilogPrinterSound

/-! ### Helper for Decidable Universal List Side Conditions -/

private theorem forall_of_all_true {α : Type} {l : List α} {p : α → Bool}
    (h : l.all p = true) : ∀ a ∈ l, p a = true :=
  fun a ha => List.all_eq_true.mp h a ha

private theorem no_nl_of_all {l : List String}
    (h : l.all (fun s => !s.toList.contains '\n') = true) :
    ∀ s ∈ l, ¬('\n' ∈ s.toList) := by
  intro s hs hmem
  have h1 := List.all_eq_true.mp h s hs
  simp at h1
  exact h1 hmem

/-! ### 1. Base RV64IM Core (`Core64.core` → `pp_rv64im_core.v`) -/

/-- Well-formedness of `Core64.names`: valid non-keyword Verilog-2005 identifiers,
    global uniqueness across all ports/registers/wires/memories, completeness, and positive widths. -/
theorem core64_namesWf : NamesWf Core64.names [] where
  modValid := by decide +kernel
  headerNoNl := no_nl_of_all (by decide +kernel)
  declsNodup := by decide +kernel
  inputRegsNodup := by decide +kernel
  allIdentsValid := forall_of_all_true (by decide +kernel)
  regsComplete := Core64.names_complete.1
  wiresComplete := Core64.names_complete.2.1
  memsComplete := Core64.names_complete.2.2
  regsPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : Σ w, Core64.R w => decide (0 < q.1)) (by decide +kernel) p hp)
  wiresPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : Σ w, Core64.W w => decide (0 < q.1)) (by decide +kernel) p hp)
  memsPos := fun p hp => by
    have h := forall_of_all_true (p := fun q : Σ a, Σ d, Core64.M a d => decide (0 < q.1) && decide (0 < q.2.1))
      (by decide +kernel) p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  outputsPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : String × Σ w, Ref Core64.R Core64.W w => decide (0 < q.2.1)) (by decide +kernel) p hp)
  inputsPos := fun _ hp => nomatch hp

/-- Well-formedness of `Core64.core`: acyclic combinational DAG and printable expressions. -/
theorem core64_moduleWf : ModuleWf Core64.core where
  acyclic := Core64.core_acyclic
  nextPrintable := Core64.core_printable.1
  wirePrintable := Core64.core_printable.2.1
  writePrintable := Core64.core_printable.2.2

/-- Empty external input environment (for modules with no external input ports besides `clk`/`rst`). -/
def emptyInputEnv : VInputEnv := fun _ => none

theorem emptyInputEnv_valid : InputsValid (R := Core64.R) [] emptyInputEnv :=
  ⟨(fun _ h => nomatch h), (fun _ _ => rfl)⟩

/-- With no external input port overrides, `Core64.core.stepWithInputs` equals `Core64.core.step`. -/
theorem core64_stepWithInputs_eq (inps : VInputEnv) (st : State Core64.R Core64.M) :
    Core64.core.stepWithInputs Core64.names [] inps st = Core64.core.step st := by
  rfl

/-- With no external input port overrides, `Core64.core.runWithInputs` equals `Core64.core.run`. -/
theorem core64_runWithInputs_eq (n : Nat) (inps : Nat → VInputEnv) (st : State Core64.R Core64.M) :
    Core64.core.runWithInputs Core64.names [] n inps st = Core64.core.run n st := by
  induction n generalizing inps st with
  | zero => rfl
  | succ n ih => exact ih (fun i => inps (i + 1)) (Core64.core.step st)

/-- Parsing the exact emitted string `Core64.verilog` succeeds under `parseVerilogModule`. -/
theorem core64_verilog_parse :
    parseVerilogModule Core64.verilog = some (moduleToVModule Core64.core Core64.names []) :=
  parseModule_verilog Core64.core core64_namesWf core64_moduleWf

/-- Headline printer soundness for `Core64.verilog` (`pp_rv64im_core.v`):
    the exact emitted Verilog-2005 text parses under `parseVerilogModule`, matches synchronous
    reset (`rst = true`), and matches arbitrary `n`-cycle simulation `Core64.core.run n st`
    bit-for-bit on every register, memory cell, combinational wire, and output port. -/
theorem core64_verilog_sound :
    ∃ vm,
      parseVerilogModule Core64.verilog = some vm ∧
      (∀ (st : State Core64.R Core64.M) (vst : VState),
        StateMatchesClean Core64.names st vst →
        ∃ vst', resetVModule vm emptyInputEnv vst = some vst' ∧
          StateMatchesClean Core64.names (Core64.core.resetState st) vst') ∧
      (∀ (n : Nat) (st : State Core64.R Core64.M) (vst : VState),
        StateMatchesClean Core64.names st vst →
        ∃ vst',
          runVModule vm n (fun _ => emptyInputEnv) vst = some vst' ∧
          StateMatchesClean Core64.names (Core64.core.run n st) vst' ∧
          (∀ {w} (x : Core64.W w),
            settleVWires vm vst' emptyInputEnv false (Core64.names.wire x) =
              some ⟨w, Core64.core.settle (Core64.core.run n st) x⟩) ∧
          (∀ p ∈ Core64.names.outputs,
            outputVModule vm vst' emptyInputEnv false p.1 =
              some ⟨p.2.1, p.2.2.val (Core64.core.run n st)
                (Core64.core.settle (Core64.core.run n st))⟩)) := by
  obtain ⟨vm, hparse, hreset, hrun⟩ := verilog_module_sound core64_namesWf core64_moduleWf
  refine ⟨vm, hparse, fun st vst hst => hreset st vst emptyInputEnv hst emptyInputEnv_valid,
    fun n st vst hst => ?_⟩
  obtain ⟨vst', hvrun, hmatch, hwire, hout⟩ :=
    hrun n (fun _ => emptyInputEnv) st vst hst (fun _ => emptyInputEnv_valid)
  rw [core64_runWithInputs_eq] at hmatch hwire hout
  exact ⟨vst', hvrun, hmatch, hwire, hout⟩

/-! ### 2. Interrupt-Capable RV64IM Core (`Core64Irq.coreIrq` → `pp_rv64im_irq_core.v`) -/

/-- Well-formedness of `Core64Irq.names` and `Core64Irq.inputs`. -/
theorem core64Irq_namesWf : NamesWf Core64Irq.names Core64Irq.inputs where
  modValid := by decide +kernel
  headerNoNl := no_nl_of_all (by decide +kernel)
  declsNodup := by decide +kernel
  inputRegsNodup := by decide +kernel
  allIdentsValid := forall_of_all_true (by decide +kernel)
  regsComplete := Core64Irq.names_complete.1
  wiresComplete := Core64Irq.names_complete.2.1
  memsComplete := Core64Irq.names_complete.2.2
  regsPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : Σ w, Core64Irq.RI w => decide (0 < q.1)) (by decide +kernel) p hp)
  wiresPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : Σ w, Core64Irq.WI w => decide (0 < q.1)) (by decide +kernel) p hp)
  memsPos := fun p hp => by
    have h := forall_of_all_true (p := fun q : Σ a, Σ d, Core64.M a d => decide (0 < q.1) && decide (0 < q.2.1))
      (by decide +kernel) p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  outputsPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : String × Σ w, Ref Core64Irq.RI Core64Irq.WI w => decide (0 < q.2.1)) (by decide +kernel) p hp)
  inputsPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : String × Σ w, Core64Irq.RI w => decide (0 < q.2.1)) (by decide +kernel) p hp)

/-- Well-formedness of `Core64Irq.coreIrq`. -/
theorem core64Irq_moduleWf : ModuleWf Core64Irq.coreIrq where
  acyclic := Core64Irq.coreIrq_acyclic
  nextPrintable := Core64Irq.coreIrq_printable.1
  wirePrintable := Core64Irq.coreIrq_printable.2.1
  writePrintable := Core64Irq.coreIrq_printable.2.2

/-- External input valuation driving `irq_lines` with 3-bit value `l`. -/
def irqInputEnv (l : BitVec 3) : VInputEnv :=
  fun s => if s == "irq_lines" then some ⟨3, l⟩ else none

theorem irqInputEnv_valid (l : BitVec 3) : InputsValid Core64Irq.inputs (irqInputEnv l) := by
  refine ⟨fun p hp => ?_, fun s hs => ?_⟩
  · simp only [Core64Irq.inputs, List.mem_singleton] at hp
    subst hp
    exact ⟨l, by simp [irqInputEnv]⟩
  · simp only [Core64Irq.inputs, List.map_cons, List.map_nil, List.mem_singleton] at hs
    simp [irqInputEnv, hs]

/-- Exact 1-cycle input-latching step correspondence for `Core64Irq`:
    clocking `stepWithInputs` with port value `nextL` from state `drive curL s` produces
    `drive nextL (coreIrq.step (drive curL s))`. -/
theorem core64Irq_stepWithInputs_drive (curL nextL : BitVec 3) (s : State Core64Irq.RI Core64.M) :
    Core64Irq.coreIrq.stepWithInputs Core64Irq.names Core64Irq.inputs (irqInputEnv nextL)
      (Core64Irq.drive curL s) =
    Core64Irq.drive nextL (Core64Irq.coreIrq.step (Core64Irq.drive curL s)) := by
  cases s with | mk regs mems =>
  dsimp only [Module.stepWithInputs, Core64Irq.drive, Module.step]
  congr 1
  funext w r
  cases r with
  | lines =>
    simp [inputPortFor, Core64Irq.inputs, Core64Irq.names, irqInputEnv]
  | core r' =>
    have hne : Core64Irq.names.reg .lines ≠ Core64Irq.names.reg (.core r') :=
      fun h => by have := core64Irq_namesWf.reg_inj h; cases this
    simp [inputPortFor, Core64Irq.inputs, beq_false_of_ne hne]
  | held =>
    simp [inputPortFor, Core64Irq.inputs, Core64Irq.names]
  | mie =>
    simp [inputPortFor, Core64Irq.inputs, Core64Irq.names]
  | soft =>
    simp [inputPortFor, Core64Irq.inputs, Core64Irq.names]

/-- Multi-cycle correspondence between `Core64Irq.coreIrq.runWithInputs` and `Core64Irq.run`:
    starting from `drive (lines 0) s` and driving `irq_lines` with `lines (t + 1)` at cycle `t`
    yields `drive (lines n) (Core64Irq.run n lines s)` after `n` cycles. -/
theorem core64Irq_runWithInputs_eq (n : Nat) (lines : Nat → BitVec 3)
    (s : State Core64Irq.RI Core64.M) :
    Core64Irq.coreIrq.runWithInputs Core64Irq.names Core64Irq.inputs n
      (fun t => irqInputEnv (lines (t + 1))) (Core64Irq.drive (lines 0) s) =
    Core64Irq.drive (lines n) (Core64Irq.run n lines s) := by
  induction n generalizing lines s with
  | zero => rfl
  | succ n ih =>
    simp only [Module.runWithInputs, Core64Irq.run]
    rw [core64Irq_stepWithInputs_drive]
    exact ih (fun i => lines (i + 1)) (Core64Irq.coreIrq.step (Core64Irq.drive (lines 0) s))

/-- Parsing the exact emitted string `Core64Irq.verilog` succeeds under `parseVerilogModule`. -/
theorem core64Irq_verilog_parse :
    parseVerilogModule Core64Irq.verilog =
      some (moduleToVModule Core64Irq.coreIrq Core64Irq.names Core64Irq.inputs) :=
  parseModule_verilog Core64Irq.coreIrq core64Irq_namesWf core64Irq_moduleWf

/-- Headline printer soundness for `Core64Irq.verilog` (`pp_rv64im_irq_core.v`):
    the exact emitted Verilog-2005 text parses under `parseVerilogModule`, matches synchronous
    reset (`rst = true`), and matches arbitrary `n`-cycle interrupt-driven simulation
    `Core64Irq.run n lines st` bit-for-bit on every register, memory cell, combinational wire,
    and output port (accounting for the 1-cycle input latch on `irq_lines → lines`). -/
theorem core64Irq_verilog_sound :
    ∃ vm,
      parseVerilogModule Core64Irq.verilog = some vm ∧
      (∀ (st : State Core64Irq.RI Core64.M) (vst : VState) (l : BitVec 3),
        StateMatchesClean Core64Irq.names st vst →
        ∃ vst', resetVModule vm (irqInputEnv l) vst = some vst' ∧
          StateMatchesClean Core64Irq.names (Core64Irq.coreIrq.resetState st) vst') ∧
      (∀ (n : Nat) (lines : Nat → BitVec 3) (st : State Core64Irq.RI Core64.M) (vst : VState),
        StateMatchesClean Core64Irq.names (Core64Irq.drive (lines 0) st) vst →
        ∃ vst',
          runVModule vm n (fun t => irqInputEnv (lines (t + 1))) vst = some vst' ∧
          StateMatchesClean Core64Irq.names (Core64Irq.drive (lines n) (Core64Irq.run n lines st)) vst' ∧
          (∀ {w} (x : Core64Irq.WI w),
            settleVWires vm vst' (irqInputEnv (lines (n + 1))) false (Core64Irq.names.wire x) =
              some ⟨w, Core64Irq.coreIrq.settle (Core64Irq.drive (lines n) (Core64Irq.run n lines st)) x⟩) ∧
          (∀ p ∈ Core64Irq.names.outputs,
            outputVModule vm vst' (irqInputEnv (lines (n + 1))) false p.1 =
              some ⟨p.2.1, p.2.2.val (Core64Irq.drive (lines n) (Core64Irq.run n lines st))
                (Core64Irq.coreIrq.settle (Core64Irq.drive (lines n) (Core64Irq.run n lines st)))⟩)) := by
  obtain ⟨vm, hparse, hreset, hrun⟩ := verilog_module_sound core64Irq_namesWf core64Irq_moduleWf
  refine ⟨vm, hparse, fun st vst l hst => hreset st vst (irqInputEnv l) hst (irqInputEnv_valid l),
    fun n lines st vst hst => ?_⟩
  obtain ⟨vst', hvrun, hmatch, hwire, hout⟩ :=
    hrun n (fun t => irqInputEnv (lines (t + 1))) (Core64Irq.drive (lines 0) st) vst hst
      (fun t => irqInputEnv_valid (lines (t + 1)))
  rw [core64Irq_runWithInputs_eq] at hmatch hwire hout
  exact ⟨vst', hvrun, hmatch, hwire, hout⟩

/-! ### 3. CLINT + Timer RV64IM Core (`Core64Clint.coreClint` → `pp_rv64im_clint_core.v`) -/

/-- Well-formedness of `Core64Clint.names` and `Core64Clint.inputs`. -/
theorem core64Clint_namesWf : NamesWf Core64Clint.names Core64Clint.inputs where
  modValid := by decide +kernel
  headerNoNl := no_nl_of_all (by decide +kernel)
  declsNodup := Core64Clint.names_unique
  inputRegsNodup := by decide +kernel
  allIdentsValid := forall_of_all_true (by decide +kernel)
  regsComplete := Core64Clint.names_complete.1
  wiresComplete := Core64Clint.names_complete.2.1
  memsComplete := Core64Clint.names_complete.2.2
  regsPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : Σ w, Core64Clint.RC w => decide (0 < q.1)) (by decide +kernel) p hp)
  wiresPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : Σ w, Core64Clint.WC w => decide (0 < q.1)) (by decide +kernel) p hp)
  memsPos := fun p hp => by
    have h := forall_of_all_true (p := fun q : Σ a, Σ d, Core64.M a d => decide (0 < q.1) && decide (0 < q.2.1))
      (by decide +kernel) p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  outputsPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : String × Σ w, Ref Core64Clint.RC Core64Clint.WC w => decide (0 < q.2.1)) (by decide +kernel) p hp)
  inputsPos := fun p hp => of_decide_eq_true
    (forall_of_all_true (p := fun q : String × Σ w, Core64Clint.RC w => decide (0 < q.2.1)) (by decide +kernel) p hp)

/-- Well-formedness of `Core64Clint.coreClint`. -/
theorem core64Clint_moduleWf : ModuleWf Core64Clint.coreClint where
  acyclic := Core64Clint.coreClint_acyclic
  nextPrintable := Core64Clint.coreClint_printable.1
  wirePrintable := Core64Clint.coreClint_printable.2.1
  writePrintable := Core64Clint.coreClint_printable.2.2

/-- External input valuation driving `irq_ext` with 1-bit value `e`. -/
def clintInputEnv (e : BitVec 1) : VInputEnv :=
  fun s => if s == "irq_ext" then some ⟨1, e⟩ else none

theorem clintInputEnv_valid (e : BitVec 1) : InputsValid Core64Clint.inputs (clintInputEnv e) := by
  refine ⟨fun p hp => ?_, fun s hs => ?_⟩
  · simp only [Core64Clint.inputs, List.mem_singleton] at hp
    subst hp
    exact ⟨e, by simp [clintInputEnv]⟩
  · simp only [Core64Clint.inputs, List.map_cons, List.map_nil, List.mem_singleton] at hs
    simp [clintInputEnv, hs]

/-- Exact 1-cycle input-latching step correspondence for `Core64Clint`. -/
theorem core64Clint_stepWithInputs_drive (curE nextE : BitVec 1) (s : State Core64Clint.RC Core64.M) :
    Core64Clint.coreClint.stepWithInputs Core64Clint.names Core64Clint.inputs (clintInputEnv nextE)
      (Core64Clint.drive curE s) =
    Core64Clint.drive nextE (Core64Clint.coreClint.step (Core64Clint.drive curE s)) := by
  cases s with | mk regs mems =>
  dsimp only [Module.stepWithInputs, Core64Clint.drive, Module.step]
  congr 1
  funext w r
  cases r with
  | ext =>
    simp [inputPortFor, Core64Clint.inputs, Core64Clint.names, clintInputEnv]
  | irq r' =>
    have hne : Core64Clint.names.reg .ext ≠ Core64Clint.names.reg (.irq r') :=
      fun h => by have := core64Clint_namesWf.reg_inj h; cases this
    simp [inputPortFor, Core64Clint.inputs, beq_false_of_ne hne]
  | tick =>
    simp [inputPortFor, Core64Clint.inputs, Core64Clint.names]
  | tickHeld =>
    simp [inputPortFor, Core64Clint.inputs, Core64Clint.names]
  | msip =>
    simp [inputPortFor, Core64Clint.inputs, Core64Clint.names]
  | mtimecmp =>
    simp [inputPortFor, Core64Clint.inputs, Core64Clint.names]
  | offset =>
    simp [inputPortFor, Core64Clint.inputs, Core64Clint.names]

/-- Multi-cycle correspondence between `Core64Clint.coreClint.runWithInputs` and `Core64Clint.run`. -/
theorem core64Clint_runWithInputs_eq (n : Nat) (ext : Nat → BitVec 1)
    (s : State Core64Clint.RC Core64.M) :
    Core64Clint.coreClint.runWithInputs Core64Clint.names Core64Clint.inputs n
      (fun t => clintInputEnv (ext (t + 1))) (Core64Clint.drive (ext 0) s) =
    Core64Clint.drive (ext n) (Core64Clint.run n ext s) := by
  induction n generalizing ext s with
  | zero => rfl
  | succ n ih =>
    simp only [Module.runWithInputs, Core64Clint.run]
    rw [core64Clint_stepWithInputs_drive]
    exact ih (fun i => ext (i + 1)) (Core64Clint.coreClint.step (Core64Clint.drive (ext 0) s))

/-- Parsing the exact emitted string `Core64Clint.verilog` succeeds under `parseVerilogModule`. -/
theorem core64Clint_verilog_parse :
    parseVerilogModule Core64Clint.verilog =
      some (moduleToVModule Core64Clint.coreClint Core64Clint.names Core64Clint.inputs) :=
  parseModule_verilog Core64Clint.coreClint core64Clint_namesWf core64Clint_moduleWf

/-- Headline printer soundness for `Core64Clint.verilog` (`pp_rv64im_clint_core.v`):
    the exact emitted Verilog-2005 text parses under `parseVerilogModule`, matches synchronous
    reset (`rst = true`), and matches arbitrary `n`-cycle CLINT+timer simulation
    `Core64Clint.run n ext st` bit-for-bit on every register, memory cell, combinational wire,
    and output port (accounting for the 1-cycle input latch on `irq_ext → ext`). -/
theorem core64Clint_verilog_sound :
    ∃ vm,
      parseVerilogModule Core64Clint.verilog = some vm ∧
      (∀ (st : State Core64Clint.RC Core64.M) (vst : VState) (e : BitVec 1),
        StateMatchesClean Core64Clint.names st vst →
        ∃ vst', resetVModule vm (clintInputEnv e) vst = some vst' ∧
          StateMatchesClean Core64Clint.names (Core64Clint.coreClint.resetState st) vst') ∧
      (∀ (n : Nat) (ext : Nat → BitVec 1) (st : State Core64Clint.RC Core64.M) (vst : VState),
        StateMatchesClean Core64Clint.names (Core64Clint.drive (ext 0) st) vst →
        ∃ vst',
          runVModule vm n (fun t => clintInputEnv (ext (t + 1))) vst = some vst' ∧
          StateMatchesClean Core64Clint.names (Core64Clint.drive (ext n) (Core64Clint.run n ext st)) vst' ∧
          (∀ {w} (x : Core64Clint.WC w),
            settleVWires vm vst' (clintInputEnv (ext (n + 1))) false (Core64Clint.names.wire x) =
              some ⟨w, Core64Clint.coreClint.settle (Core64Clint.drive (ext n) (Core64Clint.run n ext st)) x⟩) ∧
          (∀ p ∈ Core64Clint.names.outputs,
            outputVModule vm vst' (clintInputEnv (ext (n + 1))) false p.1 =
              some ⟨p.2.1, p.2.2.val (Core64Clint.drive (ext n) (Core64Clint.run n ext st))
                (Core64Clint.coreClint.settle (Core64Clint.drive (ext n) (Core64Clint.run n ext st)))⟩)) := by
  obtain ⟨vm, hparse, hreset, hrun⟩ := verilog_module_sound core64Clint_namesWf core64Clint_moduleWf
  refine ⟨vm, hparse, fun st vst e hst => hreset st vst (clintInputEnv e) hst (clintInputEnv_valid e),
    fun n ext st vst hst => ?_⟩
  obtain ⟨vst', hvrun, hmatch, hwire, hout⟩ :=
    hrun n (fun t => clintInputEnv (ext (t + 1))) (Core64Clint.drive (ext 0) st) vst hst
      (fun t => clintInputEnv_valid (ext (t + 1)))
  rw [core64Clint_runWithInputs_eq] at hmatch hwire hout
  exact ⟨vst', hvrun, hmatch, hwire, hout⟩

/-! ### 4. End-to-End Composition: Parsed Verilog-2005 → ISA Refinement (`stepStage3` / `stepIrq` / `stepClint`) -/

/-- **End-to-end Verilog-to-ISA refinement for `Core64.verilog`:**
    parsing the emitted Lean string `Core64.verilog` succeeds under `parseVerilogModule`,
    synchronous reset (`rst = true`) succeeds from any clean matching state `vst0`, and for every
    number `n` of ISA steps in `runStage3` (iterating `stepStage3`), there is a cycle count
    `c ∈ [n, 75 * n]` where `runVModule` (with `rst = false`) reaches a Verilog state `vst'`
    matching the circuit state `Core64.core.run c (Core64.core.resetState s0)` bit-for-bit on
    every register and memory cell, which is in `Core64.Sync` with `runStage3 n (Core64.modelOf s0)`
    with the ISA UART trace equal to `Core64.sent` computed on that matching Lean circuit state
    (not directly on the Verilog `uart_valid`/`uart_byte` output ports). -/
theorem core64_verilog_refines_stepStage3 :
    ∃ vm,
      parseVerilogModule Core64.verilog = some vm ∧
      ∀ (s0 : State Core64.R Core64.M) (vst0 : VState),
        StateMatchesClean Core64.names s0 vst0 →
        ∃ vst_rst,
          resetVModule vm emptyInputEnv vst0 = some vst_rst ∧
          ∀ (n : Nat),
            ∃ c vst',
              n ≤ c ∧ c ≤ 75 * n ∧
              runVModule vm c (fun _ => emptyInputEnv) vst_rst = some vst' ∧
              StateMatchesClean Core64.names (Core64.core.run c (Core64.core.resetState s0)) vst' ∧
              Core64.Sync (Core64.core.run c (Core64.core.resetState s0))
                (PhysProofISA.Stage3Isa.runStage3 n (Core64.modelOf s0)) ∧
              (PhysProofISA.Stage3Isa.runStage3 n (Core64.modelOf s0)).uartTx =
                Core64.sent c (Core64.core.resetState s0) := by
  obtain ⟨vm, hparse, hreset, hrun⟩ := core64_verilog_sound
  refine ⟨vm, hparse, fun s0 vst0 hst0 => ?_⟩
  obtain ⟨vst_rst, hrst, hmatch_rst⟩ := hreset s0 vst0 hst0
  refine ⟨vst_rst, hrst, fun n => ?_⟩
  obtain ⟨c, hc1, hc2, hsync, huart⟩ :=
    Core64.core64_correct (s := Core64.core.resetState s0) (fun _ => rfl) n
  obtain ⟨vst', hvrun, hmatch', _, _⟩ :=
    hrun c (Core64.core.resetState s0) vst_rst hmatch_rst
  exact ⟨c, vst', hc1, hc2, hvrun, hmatch', hsync, huart⟩

/-- 1-cycle post-reset latch schedule for `irq_lines`: after synchronous reset `lines` is `0#3`,
    and the external port value `portLines k` driven during cycle `k` takes effect in cycle `k + 1`. -/
def latchedLines (portLines : Nat → BitVec 3) : Nat → BitVec 3
  | 0 => 0#3
  | k + 1 => portLines k

private theorem core64Irq_drive_zero_reset (s0 : State Core64Irq.RI Core64.M) :
    Core64Irq.drive 0#3 (Core64Irq.coreIrq.resetState s0) = Core64Irq.coreIrq.resetState s0 := by
  cases s0 with | mk regs mems =>
  dsimp only [Core64Irq.drive, Module.resetState]
  congr 1
  funext w r
  cases r <;> rfl

private theorem syncIrq_drive (l : BitVec 3) {s : State Core64Irq.RI Core64.M}
    {m : PhysProofISA.Stage3Irq.IrqState} (h : Core64Irq.SyncIrq s m) :
    Core64Irq.SyncIrq (Core64Irq.drive l s) m :=
  ⟨h.core, h.mie, h.soft⟩

/-- **End-to-end Verilog-to-ISA refinement for `Core64Irq.verilog`:**
    parsing `Core64Irq.verilog` succeeds under `parseVerilogModule`, synchronous reset succeeds
    from any clean matching state `vst0`, and for every external `irq_lines` input stream
    `portLines : Nat → BitVec 3`, there is a step schedule `t : Nat → Nat` (`t 0 = 0`,
    `t i < t (i + 1) ≤ t i + 75`) such that for every `n`, running `runVModule` for `t n` cycles
    with `irq_lines` driven by `portLines` reaches a Verilog state `vst'` matching a circuit state
    in `Core64Irq.SyncIrq` with `runIrq n` (iterating `stepIrq` on the 1-cycle-latched stream
    `latchedLines portLines`), with the ISA UART trace equal to `Core64Irq.sent` computed on the
    matching Lean circuit state (not directly on the Verilog `uart_valid`/`uart_byte` output ports). -/
theorem core64Irq_verilog_refines_stepIrq :
    ∃ vm,
      parseVerilogModule Core64Irq.verilog = some vm ∧
      ∀ (s0 : State Core64Irq.RI Core64.M) (vst0 : VState) (l_rst : BitVec 3)
        (portLines : Nat → BitVec 3),
        StateMatchesClean Core64Irq.names s0 vst0 →
        ∃ (vst_rst : VState) (t : Nat → Nat),
          resetVModule vm (irqInputEnv l_rst) vst0 = some vst_rst ∧
          t 0 = 0 ∧ (∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) ∧
          ∀ (n : Nat),
            let lines := latchedLines portLines
            let s_k := Core64Irq.drive (lines (t n))
              (Core64Irq.run (t n) lines (Core64Irq.coreIrq.resetState s0))
            ∃ vst',
              runVModule vm (t n) (fun k => irqInputEnv (portLines k)) vst_rst = some vst' ∧
              StateMatchesClean Core64Irq.names s_k vst' ∧
              Core64Irq.SyncIrq s_k
                (PhysProofISA.Stage3Irq.runIrq n (fun i => lines (t i)) (Core64Irq.modelOf s0)) ∧
              (PhysProofISA.Stage3Irq.runIrq n (fun i => lines (t i)) (Core64Irq.modelOf s0)).base.uartTx =
                Core64Irq.sent (t n) lines (Core64Irq.coreIrq.resetState s0) := by
  obtain ⟨vm, hparse, hreset, hrun⟩ := core64Irq_verilog_sound
  refine ⟨vm, hparse, fun s0 vst0 l_rst portLines hst0 => ?_⟩
  obtain ⟨vst_rst, hrst, hmatch_rst⟩ := hreset s0 vst0 l_rst hst0
  obtain ⟨t, ht0, htstep, htn⟩ :=
    Core64Irq.core64_irq_correct (s := Core64Irq.coreIrq.resetState s0) (fun _ => rfl)
      (latchedLines portLines)
  refine ⟨vst_rst, t, hrst, ht0, htstep, fun n => ?_⟩
  have hmatch0 : StateMatchesClean Core64Irq.names
      (Core64Irq.drive (latchedLines portLines 0) (Core64Irq.coreIrq.resetState s0)) vst_rst := by
    rw [latchedLines, core64Irq_drive_zero_reset]
    exact hmatch_rst
  obtain ⟨vst', hvrun, hmatch', _, _⟩ :=
    hrun (t n) (latchedLines portLines) (Core64Irq.coreIrq.resetState s0) vst_rst hmatch0
  obtain ⟨hsync, huart⟩ := htn n
  exact ⟨vst', hvrun, hmatch', syncIrq_drive _ hsync, huart⟩

/-- 1-cycle post-reset latch schedule for `irq_ext`: after synchronous reset `ext` is `0#1`,
    and the external port value `portExt k` driven during cycle `k` takes effect in cycle `k + 1`. -/
def latchedExt (portExt : Nat → BitVec 1) : Nat → BitVec 1
  | 0 => 0#1
  | k + 1 => portExt k

private theorem core64Clint_drive_zero_reset (s0 : State Core64Clint.RC Core64.M) :
    Core64Clint.drive 0#1 (Core64Clint.coreClint.resetState s0) = Core64Clint.coreClint.resetState s0 := by
  cases s0 with | mk regs mems =>
  dsimp only [Core64Clint.drive, Module.resetState]
  congr 1
  funext w r
  cases r <;> rfl

private theorem syncClint_drive (e : BitVec 1) {s : State Core64Clint.RC Core64.M}
    {m : PhysProofISA.Stage3Clint.ClintState} (h : Core64Clint.SyncClint s m) :
    Core64Clint.SyncClint (Core64Clint.drive e s) m :=
  ⟨⟨h.irq.core, h.irq.mie, h.irq.soft⟩, h.msip, h.mtimecmp, h.offset⟩

/-- **End-to-end Verilog-to-ISA refinement for `Core64Clint.verilog`:**
    parsing `Core64Clint.verilog` succeeds under `parseVerilogModule`, synchronous reset succeeds
    from any clean matching state `vst0`, and for every external `irq_ext` input stream
    `portExt : Nat → BitVec 1`, there is a step schedule `t : Nat → Nat` (`t 0 = 0`,
    `t i < t (i + 1) ≤ t i + 75`) such that for every `n`, running `runVModule` for `t n` cycles
    with `irq_ext` driven by `portExt` reaches a Verilog state `vst'` matching a circuit state
    in `Core64Clint.SyncClint` with `runClint n` (iterating `stepClint` on the 1-cycle-latched
    external stream `latchedExt portExt` and cycle counter `t k`), with the ISA UART trace equal to
    `Core64Clint.sent` computed on the matching Lean circuit state (not directly on the Verilog
    `uart_valid`/`uart_byte` output ports). -/
theorem core64Clint_verilog_refines_stepClint :
    ∃ vm,
      parseVerilogModule Core64Clint.verilog = some vm ∧
      ∀ (s0 : State Core64Clint.RC Core64.M) (vst0 : VState) (e_rst : BitVec 1)
        (portExt : Nat → BitVec 1),
        StateMatchesClean Core64Clint.names s0 vst0 →
        ∃ (vst_rst : VState) (t : Nat → Nat),
          resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
          t 0 = 0 ∧ (∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) ∧
          ∀ (n : Nat),
            let ext := latchedExt portExt
            let samples := fun k => (⟨ext (t k), BitVec.ofNat 64 (t k)⟩ : PhysProofISA.Stage3Clint.Sample)
            let s_k := Core64Clint.drive (ext (t n))
              (Core64Clint.run (t n) ext (Core64Clint.coreClint.resetState s0))
            ∃ vst',
              runVModule vm (t n) (fun k => clintInputEnv (portExt k)) vst_rst = some vst' ∧
              StateMatchesClean Core64Clint.names s_k vst' ∧
              Core64Clint.SyncClint s_k
                (PhysProofISA.Stage3Clint.runClint n samples (Core64Clint.modelOf s0)) ∧
              (PhysProofISA.Stage3Clint.runClint n samples (Core64Clint.modelOf s0)).irq.base.uartTx =
                Core64Clint.sent (t n) ext (Core64Clint.coreClint.resetState s0) := by
  obtain ⟨vm, hparse, hreset, hrun⟩ := core64Clint_verilog_sound
  refine ⟨vm, hparse, fun s0 vst0 e_rst portExt hst0 => ?_⟩
  obtain ⟨vst_rst, hrst, hmatch_rst⟩ := hreset s0 vst0 e_rst hst0
  obtain ⟨t, ht0, htstep, htn⟩ :=
    Core64Clint.core64_clint_correct (s := Core64Clint.coreClint.resetState s0) (fun _ => rfl)
      (latchedExt portExt)
  refine ⟨vst_rst, t, hrst, ht0, htstep, fun n => ?_⟩
  have hmatch0 : StateMatchesClean Core64Clint.names
      (Core64Clint.drive (latchedExt portExt 0) (Core64Clint.coreClint.resetState s0)) vst_rst := by
    rw [latchedExt, core64Clint_drive_zero_reset]
    exact hmatch_rst
  obtain ⟨vst', hvrun, hmatch', _, _⟩ :=
    hrun (t n) (latchedExt portExt) (Core64Clint.coreClint.resetState s0) vst_rst hmatch0
  obtain ⟨hsync, huart⟩ := htn n
  exact ⟨vst', hvrun, hmatch', syncClint_drive _ hsync, huart⟩

end PhysProofSoC.Core64PrinterSound
