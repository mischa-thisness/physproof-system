import PhysProofSoC.Core64Irq

/-!
# PhysProofSoC.Core64IrqPrint — the processor with interrupts as Verilog

`verilog` is `coreIrq` as text. The register `lines` gets its next value from the port `irq_lines`: bit 0 is the software line,
bit 1 the timer and bit 2 the external one. So the processor sees a line one clock edge after the port has it, which is the
cycle that `run` counts. Printer soundness for the emitted Lean string `verilog` against our Lean IEEE 1364-2005
subset model is proved in `PhysProofSoC.Core64PrinterSound` (`core64Irq_verilog_sound`, `core64Irq_verilog_refines_stepIrq`);
equality with `silicon/rtl/pp_rv64im_irq_core.v` and Verilator execution are checked by `silicon/scripts/core_irq_lockstep.py`.
-/

namespace PhysProofSoC.Core64Irq

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M)

def names : Names RI WI M where
  module := "pp_rv64im_irq_core"
  header :=
    [ "RV64IM processor as pp_rv64im_core, with software, timer and external interrupts for machine mode."
    , "irq_lines: bit 0 software (MSIP), bit 1 timer (MTIP), bit 2 external (MEIP)."
    , "Printed from PhysProofSoC.Core64Irq.coreIrq (Lean). Do not edit." ]
  reg := fun
    | .core r => Core64.names.reg r
    | .lines => "lines" | .held => "held" | .mie => "mie" | .soft => "mip_soft"
  wire := fun
    | .core x => Core64.names.wire x
    | .mip => "mip" | .pend => "irq_pend" | .somePend => "irq_some" | .irqOn => "irq_on" | .take => "irq_take"
    | .wake => "irq_wake" | .code => "irq_code" | .access => "irq_access" | .mipHeld => "mip_held" | .old => "irq_old"
    | .new => "irq_new" | .we => "irq_we"
  mem := Core64.names.mem
  regs := Core64.names.regs.map (fun ⟨_, r⟩ => ⟨_, .core r⟩) ++ [⟨_, .lines⟩, ⟨_, .held⟩, ⟨_, .mie⟩, ⟨_, .soft⟩]
  wires := Core64.names.wires.map (fun ⟨_, x⟩ => ⟨_, .core x⟩) ++
    [⟨_, .mip⟩, ⟨_, .pend⟩, ⟨_, .somePend⟩, ⟨_, .irqOn⟩, ⟨_, .take⟩, ⟨_, .wake⟩, ⟨_, .code⟩, ⟨_, .access⟩, ⟨_, .mipHeld⟩,
     ⟨_, .old⟩, ⟨_, .new⟩, ⟨_, .we⟩]
  mems := Core64.names.mems
  outputs := Core64.names.outputs.map (fun (n, ⟨_, x⟩) => (n, ⟨_, x.map (fun r => .core r) (fun x => .core x)⟩)) ++
    [ ("irq_take_o", ⟨_, wi .take⟩), ("irq_wake_o", ⟨_, wi .wake⟩), ("irq_code_o", ⟨_, wi .code⟩)
    , ("lines_o", ⟨_, re .lines⟩), ("mie_o", ⟨_, re .mie⟩), ("mip_o", ⟨_, wi .mip⟩) ]

/-- The input port and its register. -/
def inputs : List (String × Σ w, RI w) := [("irq_lines", ⟨_, .lines⟩)]

/-- The lists above are complete, so the printer leaves no signal out. -/
theorem names_complete :
    (∀ {w} (r : RI w), (⟨w, r⟩ : Σ w, RI w) ∈ names.regs) ∧ (∀ {w} (x : WI w), (⟨w, x⟩ : Σ w, WI w) ∈ names.wires) ∧
    (∀ {a d} (m : M a d), (⟨a, d, m⟩ : Σ a, Σ d, M a d) ∈ names.mems) := by
  obtain ⟨h1, h2, h3⟩ := Core64.names_complete
  refine ⟨fun r => ?_, fun x => ?_, h3⟩
  · cases r
    case core r => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h1 r, rfl⟩)
    all_goals exact List.mem_append_right _ (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
  · cases x
    case core x => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h2 x, rfl⟩)
    all_goals exact List.mem_append_right _ (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

theorem printable_lift {w : Nat} (e : Core64.E w) : (lift e).printable = e.printable := by
  induction e <;> simp_all [Expr.map, Expr.printable]

/-- Every expression of the circuit has a form that Verilog can express. -/
theorem coreIrq_printable :
    (∀ {w} (r : RI w), (coreIrq.next r).printable = true) ∧ (∀ {w} (x : WI w), (coreIrq.wire x).printable = true) ∧
    (∀ {a d} (m : M a d), ((coreIrq.write m).en.printable && (coreIrq.write m).addr.printable &&
      (coreIrq.write m).data.printable) = true) := by
  have h1 {w : Nat} (r : R w) : (Core64.next r).printable = true := Core64.core_printable.1 r
  have h2 {w : Nat} (x : W w) : (Core64.wire x).printable = true := Core64.core_printable.2.1 x
  have h3 {a d : Nat} (m : M a d) : ((Core64.write m).en.printable && (Core64.write m).addr.printable &&
      (Core64.write m).data.printable) = true := Core64.core_printable.2.2 m
  have both {w : Nat} (a : EI w) (c : EI 1) (e : Core64.E w) (hc : c.printable = true) (ha : a.printable = true)
      (he : e.printable = true) : (Expr.mux c a (lift e)).printable = true := by
    simp only [Expr.printable, hc, ha, printable_lift, he, Bool.and_self]
  refine ⟨fun r => ?_, fun x => ?_, fun m => ?_⟩
  · cases r
    case core r =>
      cases r
      case phase => exact both _ _ _ rfl rfl (h1 .phase)
      case physical => exact both _ _ _ rfl rfl (h1 .physical)
      case pc => exact both _ _ _ rfl rfl (h1 .pc)
      case priv => exact both _ _ _ rfl rfl (h1 .priv)
      case csr c => exact both _ _ _ rfl (by cases c <;> rfl) (h1 (.csr c))
      all_goals exact (printable_lift _).trans (h1 _)
    all_goals rfl
  · cases x
    case core x => exact (printable_lift _).trans (h2 x)
    all_goals rfl
  · cases m
    case regs =>
      have h := h3 .regs
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨(printable_lift _).trans h.1.1, (printable_lift _).trans h.1.2⟩, both _ _ _ rfl rfl h.2⟩
    case bank i =>
      have h := h3 (.bank i)
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨(printable_lift _).trans h.1.1, (printable_lift _).trans h.1.2⟩, (printable_lift _).trans h.2⟩

def verilog : String := coreIrq.verilog names inputs

end PhysProofSoC.Core64Irq
