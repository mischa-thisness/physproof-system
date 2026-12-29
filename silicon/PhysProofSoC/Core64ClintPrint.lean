import PhysProofSoC.Core64Clint
import PhysProofSoC.Core64IrqPrint

/-!
# PhysProofSoC.Core64ClintPrint — the processor with a programmable timer as Verilog

`verilog` is `coreClint` as text. The register `ext` gets its next value from the port `irq_ext` (external interrupt MEIP);
the software (`msip`) and timer (`mtime >= mtimecmp`) lines are driven internally from the CLINT registers mapped at
`0x0200_0000`, `0x0200_4000` and `0x0200_BFF8`. Printer soundness for the emitted Lean string `verilog` against our
Lean IEEE 1364-2005 subset model is proved in `PhysProofSoC.Core64PrinterSound` (`core64Clint_verilog_sound`,
`core64Clint_verilog_refines_stepClint`); equality with `silicon/rtl/pp_rv64im_clint_core.v` and Verilator execution
are checked by `silicon/scripts/core_clint_lockstep.py`.
-/

namespace PhysProofSoC.Core64Clint

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M)
open PhysProofSoC.Core64Irq (RI WI EI)

def names : Names RC WC M where
  module := "pp_rv64im_clint_core"
  header :=
    [ "RV64IM processor as pp_rv64im_irq_core, with a memory-mapped CLINT (msip, mtimecmp, mtime)."
    , "irq_ext: external interrupt input (MEIP); MSIP and MTIP come from the CLINT registers."
    , "Printed from PhysProofSoC.Core64Clint.coreClint (Lean). Do not edit." ]
  reg := fun
    | .irq .lines => "irq_lines_unused"
    | .irq r      => Core64Irq.names.reg r
    | .ext        => "ext"
    | .tick       => "tick"
    | .tickHeld   => "tick_held"
    | .msip       => "msip"
    | .mtimecmp   => "mtimecmp"
    | .offset     => "offset"
  wire := fun
    | .irq x  => Core64Irq.names.wire x
    | .mtime  => "clint_mtime"
    | .mtip   => "clint_mtip"
    | .lines  => "lines"
    | .atMsip => "clint_at_msip"
    | .atCmp  => "clint_at_cmp"
    | .atTime => "clint_at_time"
    | .dev    => "clint_dev"
    | .old    => "clint_old"
    | .word   => "clint_word"
    | .loaded => "clint_loaded"
    | .new    => "clint_new"
    | .put    => "clint_put"
  mem := Core64.names.mem
  regs := Core64Irq.names.regs.map (fun ⟨_, r⟩ => ⟨_, .irq r⟩) ++
    [⟨_, .ext⟩, ⟨_, .tick⟩, ⟨_, .tickHeld⟩, ⟨_, .msip⟩, ⟨_, .mtimecmp⟩, ⟨_, .offset⟩]
  wires := Core64Irq.names.wires.map (fun ⟨_, x⟩ => ⟨_, .irq x⟩) ++
    [⟨_, .mtime⟩, ⟨_, .mtip⟩, ⟨_, .lines⟩, ⟨_, .atMsip⟩, ⟨_, .atCmp⟩, ⟨_, .atTime⟩,
     ⟨_, .dev⟩, ⟨_, .old⟩, ⟨_, .word⟩, ⟨_, .loaded⟩, ⟨_, .new⟩, ⟨_, .put⟩]
  mems := Core64.names.mems
  outputs := Core64Irq.names.outputs.map (fun (n, ⟨_, x⟩) => (n, ⟨_, place x⟩)) ++
    [ ("clint_dev_o", ⟨_, wi .dev⟩), ("clint_put_o", ⟨_, wi .put⟩)
    , ("ext_o", ⟨_, re .ext⟩), ("tick_o", ⟨_, re .tick⟩)
    , ("mtime_o", ⟨_, wi .mtime⟩), ("mtimecmp_o", ⟨_, re .mtimecmp⟩)
    , ("msip_o", ⟨_, re .msip⟩), ("offset_o", ⟨_, re .offset⟩) ]

/-- The input port and its register. -/
def inputs : List (String × Σ w, RC w) := [("irq_ext", ⟨_, .ext⟩)]

/-- The lists above are complete, so the printer leaves no signal out. -/
theorem names_complete :
    (∀ {w} (r : RC w), (⟨w, r⟩ : Σ w, RC w) ∈ names.regs) ∧ (∀ {w} (x : WC w), (⟨w, x⟩ : Σ w, WC w) ∈ names.wires) ∧
    (∀ {a d} (m : M a d), (⟨a, d, m⟩ : Σ a, Σ d, M a d) ∈ names.mems) := by
  obtain ⟨h1, h2, h3⟩ := Core64Irq.names_complete
  refine ⟨fun r => ?_, fun x => ?_, h3⟩
  · cases r
    case irq r => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h1 r, rfl⟩)
    all_goals exact List.mem_append_right _ (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
  · cases x
    case irq x => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h2 x, rfl⟩)
    all_goals exact List.mem_append_right _ (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- No two declared identifiers collide in the emitted Verilog module. -/
theorem names_unique :
    let decls :=
      ["clk", "rst"] ++
      inputs.map (·.1) ++
      names.outputs.map (·.1) ++
      names.regs.map (fun ⟨_, r⟩ => names.reg r) ++
      names.wires.map (fun ⟨_, x⟩ => names.wire x) ++
      names.mems.map (fun ⟨_, _, m⟩ => names.mem m)
    decls.Nodup := by
  decide +kernel

theorem printable_lift {w : Nat} (e : EI w) : (lift e).printable = e.printable := by
  induction e <;> simp_all [Expr.subst, Expr.printable]

/-- Every expression of the circuit has a form that Verilog can express. -/
theorem coreClint_printable :
    (∀ {w} (r : RC w), (coreClint.next r).printable = true) ∧ (∀ {w} (x : WC w), (coreClint.wire x).printable = true) ∧
    (∀ {a d} (m : M a d), ((coreClint.write m).en.printable && (coreClint.write m).addr.printable &&
      (coreClint.write m).data.printable) = true) := by
  have h1 {w : Nat} (r : RI w) : (Core64Irq.next r).printable = true := Core64Irq.coreIrq_printable.1 r
  have h2 {w : Nat} (x : WI w) : (Core64Irq.wire x).printable = true := Core64Irq.coreIrq_printable.2.1 x
  have h3 {a d : Nat} (m : M a d) : ((Core64Irq.write m).en.printable && (Core64Irq.write m).addr.printable &&
      (Core64Irq.write m).data.printable) = true := Core64Irq.coreIrq_printable.2.2 m
  have both {w : Nat} (a : EC w) (c : EC 1) (e : EI w) (hc : c.printable = true) (ha : a.printable = true)
      (he : e.printable = true) : (Expr.mux c a (lift e)).printable = true := by
    simp only [Expr.printable, hc, ha, printable_lift, he, Bool.and_self]
  refine ⟨fun r => ?_, fun x => ?_, fun m => ?_⟩
  · cases r
    case irq r =>
      cases r
      case core r =>
        cases r
        case phase => exact both _ _ _ rfl rfl (h1 (.core .phase))
        case pc => exact both _ _ _ rfl rfl (h1 (.core .pc))
        all_goals exact (printable_lift _).trans (h1 (.core _))
      all_goals exact (printable_lift _).trans (h1 _)
    all_goals rfl
  · cases x
    case irq x => exact (printable_lift _).trans (h2 x)
    all_goals rfl
  · cases m
    case regs =>
      have h := h3 .regs
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨by simp only [coreClint, write, Expr.printable, printable_lift, h.1.1]; rfl,
              (printable_lift _).trans h.1.2⟩,
             both _ _ _ rfl rfl h.2⟩
    case bank i =>
      have h := h3 (.bank i)
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨(printable_lift _).trans h.1.1, (printable_lift _).trans h.1.2⟩, (printable_lift _).trans h.2⟩

def verilog : String := coreClint.verilog names inputs

end PhysProofSoC.Core64Clint
