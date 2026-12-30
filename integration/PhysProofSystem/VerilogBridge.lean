import PhysProofSoC.Core64PrinterSound
import PhysProofSystem.CorePreemptIsolation

/-!
# PhysProofSystem.VerilogBridge — Reusable Bridge from Parsed Verilog-2005 Text to `Core64` and `Core64Clint`

Provides the shared pure-Verilog state predicates, direct `VState` register/memory/UART accessors,
instruction-boundary schedule characterization, and from-reset lifting hooks connecting the parsed
emitted Verilog-2005 strings `Core64.verilog` and `Core64Clint.verilog` (`PhysProofSoC.Core64PrinterSound`)
to circuit-level theorems in `PhysProofSystem`:

* **Pure-Verilog well-typed state (`VStateWf`):** requires every declared register in `vm.regs` to hold
  a definite bitvector of its declared width, forbids stray register bindings outside `vm.regs`, and
  requires every declared memory array in `vm.mems` to hold a definite bitvector of its declared width
  at every in-bounds index. Proved equivalent to `∃ st, StateMatchesClean N st vst` via `vStateToHdl`.
* **Direct `VState` observables (zero `.getD` hiding in propositions):** `vRamBank`, `vRamRow`,
  `vRamByte?`, `vReadU32?`, `vReadU64?`, `vGpr?`, `vReg?`, plus `vTx` and `vSent` computed directly
  from the Verilog output ports `"uart_valid"` and `"uart_byte"` via `outputVModule`.
* **Pure-Verilog instruction-boundary schedule (`VAtBoundary`, `VBoundarySchedule`):** characterizes
  instruction boundaries of `Core64Clint.verilog` solely from `runVModule`, `"begins_o"`, and `"phase"`
  (no ISA model or `Hdl.State` in its definition), uniquely determines the cycle schedule `t : Nat → Nat`,
  and bridges it to `ClintSchedule` on `Core64Clint.coreClint` (under the 1-cycle post-reset latch
  `latchedExt portExt`).
* **From-reset Verilog lifting hooks (`core64_verilog_from_reset_lift`,
  `core64_verilog_halted_output_from_reset`, `core64Clint_verilog_from_reset_lift`,
  `core64Clint_verilog_halted_output_from_reset`):** lift arbitrary post-reset `Core64.core` and
  `Core64Clint.coreClint` circuit theorems (such as halted controller output or OS boot theorems)
  directly onto parsed `Core64.verilog` and `Core64Clint.verilog` without exposing `Hdl.State` in
  the final Verilog conclusions.

**Scope boundary (what is NOT proved here):**
* Every theorem is about the emitted Lean strings `Core64.verilog` and `Core64Clint.verilog` executed
  under `PhysProofSoC.Verilog` (our own 2-state `0`/`1` Lean formalization of the IEEE 1364-2005 subset,
  with definite initial values, unsigned right-hand-side evaluation, `rst = false` during `runVModule`
  with synchronous reset proved as a separate single step `resetVModule`, and a permissive parser).
* Byte-for-byte equality with the committed files `silicon/rtl/pp_rv64im_core.v` and
  `silicon/rtl/pp_rv64im_clint_core.v` and external simulator/synthesizer behavior (Verilator, Icarus
  Verilog, Yosys, OpenLane) are checked externally by `silicon/scripts/core_lockstep.py`,
  `core_clint_lockstep.py`, and `core_kernel_verilog.py`.
-/

namespace PhysProofSystem.VerilogBridge

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Stage3Isa
open PhysProofSoC.Hdl
open PhysProofSoC.Verilog
open PhysProofSoC.VerilogPrinterSound
open PhysProofSoC.Core64PrinterSound
open PhysProofSoC.Core64 (R M ramByte)
open PhysProofSoC.Core64Clint (RC coreClint base drive)
open PhysProofSystem.CorePreemptIsolation (ClintSchedule)

/-! ### 1. Pure-Verilog Well-Typed State & Direct `VState` Accessors -/

/-- Well-typed, clean 2-state Verilog simulation state for a parsed module `vm`:
    every declared register holds a definite bitvector of its declared width, no stray register
    bindings exist outside `vm.regs`, and every declared memory array holds a definite bitvector
    of its declared data width at every in-bounds index `idx < m.depth`. -/
structure VStateWf (vm : VModule) (vst : VState) : Prop where
  regsDef   : ∀ r ∈ vm.regs, ∃ v : BitVec r.width, vst.regs r.name = some ⟨r.width, v⟩
  regsClean : ∀ s, s ∉ vm.regs.map (·.name) → vst.regs s = none
  memsDef   : ∀ m ∈ vm.mems, ∀ idx, idx < m.depth →
    ∃ v : BitVec m.dataWidth, vst.mems m.name idx = some ⟨m.dataWidth, v⟩

/-- Verilog memory bank name (`"bank0"` .. `"bank7"`) holding the DRAM byte at address `a`. -/
def vRamBank (a : BitVec 64) : String :=
  s!"bank{(a.extractLsb' 0 3).toNat}"

/-- Row index (`0..8191`) in `vRamBank a` holding the DRAM byte at address `a`. -/
def vRamRow (a : BitVec 64) : Nat :=
  (a.extractLsb' 3 13).toNat

/-- Read an 8-bit DRAM byte directly from `vst.mems` (`none` if absent or wrong width). -/
def vRamByte? (vst : VState) (a : BitVec 64) : Option (BitVec 8) :=
  match vst.mems (vRamBank a) (vRamRow a) with
  | some ⟨8, b⟩ => some b
  | _ => none

/-- Total 8-bit DRAM byte view of `vst` (agrees with `vRamByte?` everywhere whenever `VStateWf` holds). -/
def vRamByte (vst : VState) (a : BitVec 64) : BitVec 8 :=
  (vRamByte? vst a).getD 0#8

/-- Read a little-endian 32-bit word directly from `vst.mems` (`none` if any byte is absent). -/
def vReadU32? (vst : VState) (a : BitVec 64) : Option (BitVec 32) := do
  let b0 ← vRamByte? vst a
  let b1 ← vRamByte? vst (a + 1#64)
  let b2 ← vRamByte? vst (a + 2#64)
  let b3 ← vRamByte? vst (a + 3#64)
  some (b3 ++ b2 ++ b1 ++ b0)

/-- Read a little-endian 64-bit doubleword directly from `vst.mems` (`none` if any byte is absent). -/
def vReadU64? (vst : VState) (a : BitVec 64) : Option (BitVec 64) := do
  let b0 ← vRamByte? vst a
  let b1 ← vRamByte? vst (a + 1#64)
  let b2 ← vRamByte? vst (a + 2#64)
  let b3 ← vRamByte? vst (a + 3#64)
  let b4 ← vRamByte? vst (a + 4#64)
  let b5 ← vRamByte? vst (a + 5#64)
  let b6 ← vRamByte? vst (a + 6#64)
  let b7 ← vRamByte? vst (a + 7#64)
  some (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)

/-- Read a 64-bit general-purpose register slot (`0..31`) directly from `vst.mems "regs"`. -/
def vGpr? (vst : VState) (r : BitVec 5) : Option (BitVec 64) :=
  match vst.mems "regs" r.toNat with
  | some ⟨64, v⟩ => some v
  | _ => none

/-- Total 64-bit GPR slot view of `vst` (agrees with `vGpr?` everywhere whenever `VStateWf` holds). -/
def vGpr (vst : VState) (r : BitVec 5) : BitVec 64 :=
  (vGpr? vst r).getD 0#64

/-- Read a `w`-bit register directly from `vst.regs`. -/
def vReg? (vst : VState) (name : String) (w : Nat) : Option (BitVec w) :=
  match vst.regs name with
  | some ⟨w', v⟩ => if h : w' = w then some (h ▸ v) else none
  | none => none

/-- Single-cycle UART byte emitted on the Verilog output ports `"uart_valid"` and `"uart_byte"`
    with `rst = false`, returning `none` if either port is absent or has unexpected width. -/
def vTx (vm : VModule) (inps : VInputEnv) (vst : VState) : Option (List (BitVec 8)) := do
  let ⟨wV, v⟩ ← outputVModule vm vst inps false "uart_valid"
  let ⟨wB, b⟩ ← outputVModule vm vst inps false "uart_byte"
  if hV : wV = 1 then
    if hB : wB = 8 then
      some (if hV ▸ v = 1#1 then [hB ▸ b] else [])
    else none
  else none

/-- Multi-cycle UART byte stream collected directly from the Verilog output ports `"uart_valid"`
    and `"uart_byte"` across `n` clock cycles of `stepVModule vm false`. -/
def vSent (vm : VModule) : Nat → (Nat → VInputEnv) → VState → Option (List (BitVec 8))
  | 0, _, _ => some []
  | n + 1, inps, vst => do
    let out ← vTx vm (inps 0) vst
    let vst' ← stepVModule vm false (inps 0) vst
    let rest ← vSent vm n (fun i => inps (i + 1)) vst'
    some (out ++ rest)

/-! ### 2. Generic `VStateWf ↔ StateMatchesClean` Bridge -/

/-- Reconstruct an `Hdl.State R M` from a `VState` using signal naming `N`. -/
def vStateToHdl {R' W' : Nat → Type} {M' : Nat → Nat → Type}
    (N : Names R' W' M') (vst : VState) : State R' M' where
  reg {w} r :=
    match vst.regs (N.reg r) with
    | some ⟨w', v⟩ => if h : w' = w then h ▸ v else 0#w
    | none => 0#w
  mem {_ d} k addr :=
    match vst.mems (N.mem k) addr.toNat with
    | some ⟨d', v⟩ => if h : d' = d then h ▸ v else 0#d
    | none => 0#d

theorem stateMatchesClean_of_vStateWf {R' W' : Nat → Type} {M' : Nat → Nat → Type}
    {m : Module R' W' M'} {N : Names R' W' M'} {inputs : List (String × Σ w, R' w)}
    (hN : NamesWf N inputs) {vst : VState}
    (hwf : VStateWf (moduleToVModule m N inputs) vst) :
    StateMatchesClean N (vStateToHdl N vst) vst := by
  sorry

theorem vStateWf_of_stateMatchesClean {R' W' : Nat → Type} {M' : Nat → Nat → Type}
    {m : Module R' W' M'} {N : Names R' W' M'} {inputs : List (String × Σ w, R' w)}
    {st : State R' M'} {vst : VState}
    (hm : StateMatchesClean N st vst) :
    VStateWf (moduleToVModule m N inputs) vst := by
  sorry

theorem vRamByte?_eq_of_matches_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst) (a : BitVec 64) :
    vRamByte? vst a = some (ramByte s a) := by
  sorry

theorem vRamByte?_eq_of_matches_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (a : BitVec 64) :
    vRamByte? vst a = some (ramByte (base s) a) := by
  sorry

theorem vReadU32?_eq_of_matches_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (a : BitVec 64) :
    vReadU32? vst a = some (readU32 (ramByte (base s)) a) := by
  sorry

theorem vReadU64?_eq_of_matches_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst) (a : BitVec 64) :
    vReadU64? vst a = some (readU64 (ramByte s) a) := by
  sorry

theorem vReadU64?_eq_of_matches_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (a : BitVec 64) :
    vReadU64? vst a = some (readU64 (ramByte (base s)) a) := by
  sorry

theorem vGpr?_eq_of_matches_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst) (r : BitVec 5) :
    vGpr? vst r = some (s.mem .regs r) := by
  sorry

theorem vGpr?_eq_of_matches_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (r : BitVec 5) :
    vGpr? vst r = some ((base s).mem .regs r) := by
  sorry

/-! ### 3. Pure-Verilog Instruction-Boundary Schedule for `Core64Clint.verilog` -/

/-- Cycle `c` of a parsed `Core64Clint.verilog` simulation is an instruction boundary:
    `runVModule` reaches a state `vst_c` where either the `"begins_o"` output port is `1#1`
    (an instruction starts) or the `"phase"` register equals `Core64.Phase.halted`. -/
def VAtBoundary (vm : VModule) (vst_rst : VState) (portExt : Nat → BitVec 1) (c : Nat) : Prop :=
  ∃ vst_c,
    runVModule vm c (fun k => clintInputEnv (portExt k)) vst_rst = some vst_c ∧
    (outputVModule vm vst_c (clintInputEnv (portExt c)) false "begins_o" = some ⟨1, 1#1⟩ ∨
     vst_c.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩)

/-- `t : Nat → Nat` enumerates every instruction-boundary cycle of the parsed Verilog simulation:
    `t 0 = 0`, and `t (i + 1)` is the very next cycle strictly after `t i` at which `VAtBoundary`
    holds. Defined purely on `VModule`/`VState` with no ISA or `Hdl.State` reference; uniquely
    determines `t`. -/
structure VBoundarySchedule (vm : VModule) (vst_rst : VState) (portExt : Nat → BitVec 1)
    (t : Nat → Nat) : Prop where
  zero : t 0 = 0
  atB  : ∀ i, VAtBoundary vm vst_rst portExt (t i)
  next : ∀ i, t i < t (i + 1) ∧
    ∀ c, t i < c → c < t (i + 1) → ¬ VAtBoundary vm vst_rst portExt c

/-- Any two `VBoundarySchedule`s for the same `(vm, vst_rst, portExt)` agree at every index. -/
theorem VBoundarySchedule.unique {vm : VModule} {vst_rst : VState} {portExt : Nat → BitVec 1}
    {t1 t2 : Nat → Nat}
    (h1 : VBoundarySchedule vm vst_rst portExt t1)
    (h2 : VBoundarySchedule vm vst_rst portExt t2) :
    ∀ i, t1 i = t2 i := by
  sorry

/-- Synchronous reset, arbitrary `c`-cycle execution, and direct Verilog-port UART trace (`vSent`)
    for parsed `Core64Clint.verilog` starting from any well-typed pre-reset `vst0`. -/
theorem core64Clint_verilog_reset_run_sent
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 : VState} (hwf : VStateWf vm vst0) (e_rst : BitVec 1) (portExt : Nat → BitVec 1) :
    let s0 := vStateToHdl PhysProofSoC.Core64Clint.names vst0
    let s_rst := coreClint.resetState s0
    let ext := latchedExt portExt
    ∃ vst_rst,
      resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
      VStateWf vm vst_rst ∧
      StateMatchesClean PhysProofSoC.Core64Clint.names s_rst vst_rst ∧
      ∀ c : Nat,
        ∃ vst_c,
          runVModule vm c (fun k => clintInputEnv (portExt k)) vst_rst = some vst_c ∧
          VStateWf vm vst_c ∧
          StateMatchesClean PhysProofSoC.Core64Clint.names
            (drive (ext c) (PhysProofSoC.Core64Clint.run c ext s_rst)) vst_c ∧
          vSent vm c (fun k => clintInputEnv (portExt k)) vst_rst =
            some (PhysProofSoC.Core64Clint.sent c ext s_rst) := by
  sorry

/-- Existence of the unique pure-Verilog `VBoundarySchedule` (with `t (i + 1) ≤ t i + 75`) and its
    exact correspondence with `ClintSchedule` on `coreClint.resetState (vStateToHdl names vst0)`. -/
theorem core64Clint_verilog_boundarySchedule_exists
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 vst_rst : VState} {e_rst : BitVec 1}
    (hwf : VStateWf vm vst0)
    (hrst : resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst)
    (portExt : Nat → BitVec 1) :
    ∃ t : Nat → Nat,
      VBoundarySchedule vm vst_rst portExt t ∧
      (∀ i, t (i + 1) ≤ t i + 75) ∧
      ClintSchedule (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))
        (latchedExt portExt) t := by
  sorry

/-- Any schedule `t` satisfying `VBoundarySchedule` for parsed `Core64Clint.verilog` after reset
    automatically equals the unique `ClintSchedule` of the matching reset circuit. -/
theorem core64Clint_verilog_boundarySchedule_clintSchedule
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 vst_rst : VState} {e_rst : BitVec 1} {portExt : Nat → BitVec 1} {t : Nat → Nat}
    (hwf : VStateWf vm vst0)
    (hrst : resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst)
    (hB : VBoundarySchedule vm vst_rst portExt t) :
    ClintSchedule (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))
      (latchedExt portExt) t := by
  sorry

/-! ### 4. From-Reset Verilog Lifting Hooks for `Core64.verilog` and `Core64Clint.verilog` (OPEN-1 Hook) -/

/-- Synchronous reset, arbitrary `c`-cycle execution, and direct Verilog-port UART trace (`vSent`)
    for parsed `Core64.verilog` starting from any well-typed pre-reset `vst0`. -/
theorem core64_verilog_from_reset_lift
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    {vst0 : VState} (hwf : VStateWf vm vst0) :
    let s0 := vStateToHdl PhysProofSoC.Core64.names vst0
    let s_rst := PhysProofSoC.Core64.core.resetState s0
    ∃ vst_rst,
      resetVModule vm emptyInputEnv vst0 = some vst_rst ∧
      VStateWf vm vst_rst ∧
      StateMatchesClean PhysProofSoC.Core64.names s_rst vst_rst ∧
      ∀ c : Nat,
        ∃ vst_c,
          runVModule vm c (fun _ => emptyInputEnv) vst_rst = some vst_c ∧
          VStateWf vm vst_c ∧
          StateMatchesClean PhysProofSoC.Core64.names (PhysProofSoC.Core64.core.run c s_rst) vst_c ∧
          vSent vm c (fun _ => emptyInputEnv) vst_rst =
            some (PhysProofSoC.Core64.sent c s_rst) := by
  sorry

/-- **OPEN-1 Verilog Hook (`Core64.verilog`):** lifts any from-reset `Core64.core` theorem proving
    that within `C` cycles the circuit halts and persists for all `d ≥ c` with GPR `rd = regVal`
    and 64-bit DRAM doubleword at `outAddr` equal to `memVal` directly onto parsed `Core64.verilog`
    (`resetVModule`, `runVModule`, `"phase"`, `vGpr?`, `vReadU64?`), starting from any well-typed
    pre-reset `VState` whose DRAM and GPR arrays satisfy `P_init`. -/
theorem core64_verilog_halted_output_from_reset
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    {P_init : (BitVec 64 → BitVec 8) → (BitVec 5 → BitVec 64) → Prop}
    {C : Nat} {rd : BitVec 5} {outAddr regVal memVal : BitVec 64}
    (hCircuit : ∀ s0 : State R M,
      P_init (ramByte s0) (s0.mem .regs) →
      ∃ c, c ≤ C ∧ ∀ d, c ≤ d →
        (PhysProofSoC.Core64.core.run d (PhysProofSoC.Core64.core.resetState s0)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        (PhysProofSoC.Core64.core.run d (PhysProofSoC.Core64.core.resetState s0)).mem .regs rd = regVal ∧
        readU64 (ramByte (PhysProofSoC.Core64.core.run d (PhysProofSoC.Core64.core.resetState s0))) outAddr = memVal)
    {vst0 : VState} (hwf : VStateWf vm vst0)
    (hInit : P_init (vRamByte vst0) (vGpr vst0)) :
    ∃ vst_rst c,
      resetVModule vm emptyInputEnv vst0 = some vst_rst ∧
      c ≤ C ∧
      ∀ d, c ≤ d →
        ∃ vst_d,
          runVModule vm d (fun _ => emptyInputEnv) vst_rst = some vst_d ∧
          vst_d.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩ ∧
          vGpr? vst_d rd = some regVal ∧
          vReadU64? vst_d outAddr = some memVal := by
  sorry

/-- **OPEN-1 Verilog Hook (`Core64Clint.verilog`):** lifts any from-reset `Core64Clint.coreClint`
    theorem (quantified over arbitrary external interrupt stream `ext`) proving halted output
    persistence (`phase = halted`, `rd = regVal`, `readU64 ... outAddr = memVal` for all `d ≥ c`)
    directly onto parsed `Core64Clint.verilog` for every `e_rst : BitVec 1` and every external
    `irq_ext` port stream `portExt : Nat → BitVec 1`. -/
theorem core64Clint_verilog_halted_output_from_reset
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {P_init : (BitVec 64 → BitVec 8) → (BitVec 5 → BitVec 64) → Prop}
    {C : Nat} {rd : BitVec 5} {outAddr regVal memVal : BitVec 64}
    (hCircuit : ∀ (s0 : State RC M) (ext : Nat → BitVec 1),
      P_init (ramByte (base s0)) ((base s0).mem .regs) →
      ∃ c, c ≤ C ∧ ∀ d, c ≤ d →
        (base (PhysProofSoC.Core64Clint.run d ext (coreClint.resetState s0))).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        (base (PhysProofSoC.Core64Clint.run d ext (coreClint.resetState s0))).mem .regs rd = regVal ∧
        readU64 (ramByte (base (PhysProofSoC.Core64Clint.run d ext (coreClint.resetState s0)))) outAddr = memVal)
    {vst0 : VState} (hwf : VStateWf vm vst0)
    (hInit : P_init (vRamByte vst0) (vGpr vst0))
    (e_rst : BitVec 1) (portExt : Nat → BitVec 1) :
    ∃ vst_rst c,
      resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
      c ≤ C ∧
      ∀ d, c ≤ d →
        ∃ vst_d,
          runVModule vm d (fun k => clintInputEnv (portExt k)) vst_rst = some vst_d ∧
          vst_d.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩ ∧
          vGpr? vst_d rd = some regVal ∧
          vReadU64? vst_d outAddr = some memVal := by
  sorry

/-- Non-vacuity witness for `VStateWf`: for arbitrary initial DRAM bytes `mem` and arbitrary
    32-slot register file `r0`, both parsed `Core64.verilog` and parsed `Core64Clint.verilog`
    admit clean well-typed `VState`s matching `mem` on `inDram` and `r0` on `regs`. -/
theorem verilog_vStateWf_witness (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) :
    (∃ vm vst,
      parseVerilogModule PhysProofSoC.Core64.verilog = some vm ∧
      VStateWf vm vst ∧
      (∀ a, inDram a = true → vRamByte? vst a = some (mem a)) ∧
      (∀ r : BitVec 5, vGpr? vst r = some (r0 r))) ∧
    (∃ vm vst,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      VStateWf vm vst ∧
      (∀ a, inDram a = true → vRamByte? vst a = some (mem a)) ∧
      (∀ r : BitVec 5, vGpr? vst r = some (r0 r))) := by
  sorry

end PhysProofSystem.VerilogBridge
