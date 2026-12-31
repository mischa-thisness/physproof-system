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
* **Direct `VState` observables (zero `.getD` hiding in conclusions; total helpers `vRamByte`/`vGpr`
  are used only under `VStateWf`):** `vRamBank`, `vRamRow`,
  `vRamByte?`, `vReadU32?`, `vReadU64?`, `vGpr?`, `vReg?`, plus `vTx` and `vSent` computed directly
  from the Verilog output ports `"uart_valid"` and `"uart_byte"` via `outputVModule`.
* **Pure-Verilog instruction-boundary schedule (`VAtBoundary`, `VBoundarySchedule`):** characterizes
  instruction boundaries of `Core64Clint.verilog` solely from `runVModule`, `"begins_o"`, and `"phase"`
  (no ISA model or `Hdl.State` in its definition), uniquely determines the cycle schedule `t : Nat → Nat`,
  and bridges it to `ClintSchedule` on `Core64Clint.coreClint` (under the 1-cycle post-reset latch
  `latchedExt portExt`).
* **From-reset Verilog lifting hooks:** two Hdl-bridge lift theorems
  (`core64_verilog_from_reset_lift`, `core64Clint_verilog_reset_run_sent`) relate parsed Verilog
  simulation (`runVModule`, `vSent`) to post-reset `Core64.core` / `Core64Clint.coreClint` states,
  and two pure-Verilog conclusion wrappers (`core64_verilog_halted_output_from_reset`,
  `core64Clint_verilog_halted_output_from_reset`) lift halted-output theorems (such as controller or
  OS boot theorems) directly onto parsed `Core64.verilog` and `Core64Clint.verilog` without exposing
  `Hdl.State` in the final Verilog conclusions.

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
  refine ⟨⟨fun {w} r => ?_, fun {a d} k addr => ?_⟩, fun s hs => ?_⟩
  · have hmem : ({ width := w, name := N.reg r } : VRegDecl) ∈ (moduleToVModule m N inputs).regs :=
      List.mem_map.mpr ⟨⟨w, r⟩, hN.regsComplete r, rfl⟩
    obtain ⟨v, hv⟩ := hwf.regsDef _ hmem
    simp [vStateToHdl, hv]
  · have hmem : ({ dataWidth := d, depth := 2 ^ a, name := N.mem k } : VMemDecl) ∈
        (moduleToVModule m N inputs).mems :=
      List.mem_map.mpr ⟨⟨a, d, k⟩, hN.memsComplete k, rfl⟩
    obtain ⟨v, hv⟩ := hwf.memsDef _ hmem addr.toNat addr.isLt
    simp [vStateToHdl, hv]
  · apply hwf.regsClean s
    simpa [moduleToVModule, List.map_map] using hs

theorem vStateWf_of_stateMatchesClean {R' W' : Nat → Type} {M' : Nat → Nat → Type}
    {m : Module R' W' M'} {N : Names R' W' M'} {inputs : List (String × Σ w, R' w)}
    {st : State R' M'} {vst : VState}
    (hm : StateMatchesClean N st vst) :
    VStateWf (moduleToVModule m N inputs) vst := by
  refine
    { regsDef := fun r hr => by
        rcases List.mem_map.mp hr with ⟨⟨w, r'⟩, _, rfl⟩
        exact ⟨st.reg r', hm.1.1 r'⟩
      regsClean := fun s hs => hm.2 s (by simpa [moduleToVModule, List.map_map] using hs)
      memsDef := fun md hmd idx hidx => by
        rcases List.mem_map.mp hmd with ⟨⟨a, d, k⟩, _, rfl⟩
        refine ⟨st.mem k (BitVec.ofNat a idx), ?_⟩
        have h := hm.1.2 k (BitVec.ofNat a idx)
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx] using h }

private theorem vRamBank_eq_mem (a : BitVec 64) :
    PhysProofSoC.Core64.names.mem (.bank (a.extractLsb' 0 3).toFin) = vRamBank a := by
  simp [PhysProofSoC.Core64.names, PhysProofSoC.Core64.bankName, vRamBank]

theorem vRamByte?_eq_of_matches_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst) (a : BitVec 64) :
    vRamByte? vst a = some (ramByte s a) := by
  have h := hm.1.2 (.bank (a.extractLsb' 0 3).toFin) (a.extractLsb' 3 13)
  rw [vRamBank_eq_mem] at h
  unfold vRamByte? vRamRow ramByte
  rw [h]; rfl

theorem vRamByte?_eq_of_matches_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (a : BitVec 64) :
    vRamByte? vst a = some (ramByte (base s) a) := by
  have h := hm.1.2 (.bank (a.extractLsb' 0 3).toFin) (a.extractLsb' 3 13)
  change vst.mems (PhysProofSoC.Core64.names.mem (.bank (a.extractLsb' 0 3).toFin)) (vRamRow a) =
    some ⟨8, ramByte (base s) a⟩ at h
  rw [vRamBank_eq_mem] at h
  simp [vRamByte?, h]

theorem vReadU32?_eq_of_matches_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (a : BitVec 64) :
    vReadU32? vst a = some (readU32 (ramByte (base s)) a) := by
  simp [vReadU32?, vRamByte?_eq_of_matches_clint hm, readU32]

theorem vReadU64?_eq_of_matches_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst) (a : BitVec 64) :
    vReadU64? vst a = some (readU64 (ramByte s) a) := by
  simp [vReadU64?, vRamByte?_eq_of_matches_core64 hm, readU64]

theorem vReadU64?_eq_of_matches_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (a : BitVec 64) :
    vReadU64? vst a = some (readU64 (ramByte (base s)) a) := by
  simp [vReadU64?, vRamByte?_eq_of_matches_clint hm, readU64]

theorem vGpr?_eq_of_matches_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst) (r : BitVec 5) :
    vGpr? vst r = some (s.mem .regs r) := by
  have h := hm.1.2 .regs r
  change vst.mems "regs" r.toNat = some ⟨64, s.mem .regs r⟩ at h
  unfold vGpr?
  rw [h]; rfl

theorem vGpr?_eq_of_matches_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (r : BitVec 5) :
    vGpr? vst r = some ((base s).mem .regs r) := by
  have h := hm.1.2 .regs r
  change vst.mems "regs" r.toNat = some ⟨64, (base s).mem .regs r⟩ at h
  simp [vGpr?, h]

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
  intro i
  induction i with
  | zero => exact h1.zero.trans h2.zero.symm
  | succ i ih =>
    have n1 := h1.next i
    have n2 := h2.next i
    rw [← ih] at n2
    have hle1 : t1 (i + 1) ≤ t2 (i + 1) :=
      Nat.le_of_not_lt fun hlt => n1.2 (t2 (i + 1)) n2.1 hlt (h2.atB (i + 1))
    have hle2 : t2 (i + 1) ≤ t1 (i + 1) :=
      Nat.le_of_not_lt fun hlt => n2.2 (t1 (i + 1)) n1.1 hlt (h1.atB (i + 1))
    omega

private theorem core64_uartValid_mem :
    ("uart_valid", ⟨1, .wire .uartValid⟩) ∈ PhysProofSoC.Core64.names.outputs := by
  simp [PhysProofSoC.Core64.names, PhysProofSoC.Core64.wi]

private theorem core64_uartByte_mem :
    ("uart_byte", ⟨8, .wire .uartByte⟩) ∈ PhysProofSoC.Core64.names.outputs := by
  simp [PhysProofSoC.Core64.names]

private theorem clint_uartValid_mem :
    ("uart_valid", ⟨1, .wire (.irq (.core .uartValid))⟩) ∈ PhysProofSoC.Core64Clint.names.outputs := by
  simp [PhysProofSoC.Core64Clint.names, PhysProofSoC.Core64Irq.names, PhysProofSoC.Core64.names,
    PhysProofSoC.Core64Clint.place, PhysProofSoC.Core64.wi, Ref.map]

private theorem clint_uartByte_mem :
    ("uart_byte", ⟨8, .wire (.irq (.core .uartByte))⟩) ∈ PhysProofSoC.Core64Clint.names.outputs := by
  simp [PhysProofSoC.Core64Clint.names, PhysProofSoC.Core64Irq.names, PhysProofSoC.Core64.names,
    PhysProofSoC.Core64Clint.place, Ref.map]

private theorem clint_begins_mem :
    ("begins_o", ⟨1, .wire (.irq (.core .begins))⟩) ∈ PhysProofSoC.Core64Clint.names.outputs := by
  simp [PhysProofSoC.Core64Clint.names, PhysProofSoC.Core64Irq.names, PhysProofSoC.Core64.names,
    PhysProofSoC.Core64Clint.place, Ref.map]

private theorem core64Clint_drive_zero_reset_aux (s0 : State RC M) :
    drive 0#1 (coreClint.resetState s0) = coreClint.resetState s0 := by
  cases s0 with | mk regs mems =>
  dsimp only [drive, Module.resetState]
  congr 1
  funext w r
  cases r <;> rfl

private theorem vSent_clint_aux (n : Nat) :
    ∀ (ext : Nat → BitVec 1) (st : State RC M) (vst : VState),
      StateMatchesClean PhysProofSoC.Core64Clint.names (drive (ext 0) st) vst →
      vSent (moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs) n
        (fun k => clintInputEnv (ext (k + 1))) vst =
      some (PhysProofSoC.Core64Clint.sent n ext st) := by
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro ext st vst hst
    obtain ⟨vst', hstep, hmatch', _, houts⟩ :=
      verilog_step_sound core64Clint_namesWf core64Clint_moduleWf hst (clintInputEnv_valid (ext 1))
    rw [core64Clint_stepWithInputs_drive] at hmatch'
    have hV := houts _ clint_uartValid_mem
    have hB := houts _ clint_uartByte_mem
    simp only [Ref.val, PhysProofSoC.Core64Clint.settle_base] at hV hB
    have hTx : vTx (moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs)
        (clintInputEnv (ext 1)) vst = some (PhysProofSoC.Core64.tx (base st)) := by
      unfold vTx PhysProofSoC.Core64.tx
      rw [hV, hB]
      rfl
    have hRec := ih (fun k => ext (k + 1)) (coreClint.step (drive (ext 0) st)) vst' hmatch'
    simp only [vSent, PhysProofSoC.Core64Clint.sent, bind, Option.bind, hTx, hstep, hRec]

private theorem vSent_core64_aux (n : Nat) :
    ∀ (st : State R M) (vst : VState),
      StateMatchesClean PhysProofSoC.Core64.names st vst →
      vSent (moduleToVModule PhysProofSoC.Core64.core PhysProofSoC.Core64.names []) n
        (fun _ => emptyInputEnv) vst =
      some (PhysProofSoC.Core64.sent n st) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro st vst hst
    obtain ⟨vst', hstep, hmatch', _, houts⟩ :=
      verilog_step_sound core64_namesWf core64_moduleWf hst emptyInputEnv_valid
    rw [core64_stepWithInputs_eq] at hmatch'
    have hV := houts _ core64_uartValid_mem
    have hB := houts _ core64_uartByte_mem
    have hTx : vTx (moduleToVModule PhysProofSoC.Core64.core PhysProofSoC.Core64.names [])
        emptyInputEnv vst = some (PhysProofSoC.Core64.tx st) := by
      unfold vTx PhysProofSoC.Core64.tx
      rw [hV, hB]
      rfl
    have hRec := ih (PhysProofSoC.Core64.core.step st) vst' hmatch'
    simp only [vSent, PhysProofSoC.Core64.sent, bind, Option.bind, hTx, hstep, hRec]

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
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  subst hvm
  dsimp only
  let s0 := vStateToHdl PhysProofSoC.Core64Clint.names vst0
  let s_rst := coreClint.resetState s0
  let ext := latchedExt portExt
  have hst0 : StateMatchesClean PhysProofSoC.Core64Clint.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64Clint_namesWf hwf
  obtain ⟨vst_rst, hrst, hmatch_rst⟩ :=
    verilog_reset_sound core64Clint_namesWf core64Clint_moduleWf hst0 (clintInputEnv_valid e_rst)
  have hmatch0 : StateMatchesClean PhysProofSoC.Core64Clint.names (drive (ext 0) s_rst) vst_rst := by
    rw [show ext 0 = 0#1 from rfl, core64Clint_drive_zero_reset_aux]
    exact hmatch_rst
  refine ⟨vst_rst, hrst, vStateWf_of_stateMatchesClean hmatch_rst, hmatch_rst, fun c => ?_⟩
  obtain ⟨vst_c, hvrun, hmatch_c, _, _⟩ :=
    verilog_run_sound core64Clint_namesWf core64Clint_moduleWf c
      (fun k => clintInputEnv (ext (k + 1))) (fun k => clintInputEnv_valid (ext (k + 1))) hmatch0
  rw [core64Clint_runWithInputs_eq] at hmatch_c
  exact ⟨vst_c, hvrun, vStateWf_of_stateMatchesClean hmatch_c, hmatch_c,
    vSent_clint_aux c ext s_rst vst_rst hmatch0⟩

private theorem irq_step_quiet_inside {x : State PhysProofSoC.Core64Irq.RI M}
    {i : PhysProofISA.Stage3Irq.IrqState}
    (h : PhysProofSoC.Core64Irq.SyncIrq x i) (lines : Nat → BitVec 3)
    (hn : i.base.halted = false → i.taken (lines 0) = none →
      PhysProofISA.Stage3Clint.clintAccess i.base = none) :
    ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
      PhysProofSoC.Core64Irq.SyncIrq (PhysProofSoC.Core64Irq.run c lines x)
        (PhysProofISA.Stage3Irq.stepIrq (lines 0) i) ∧
      (PhysProofISA.Stage3Irq.stepIrq (lines 0) i).base.uartTx =
        i.base.uartTx ++ PhysProofSoC.Core64Irq.sent c lines x ∧
      (∀ j, j < c → PhysProofSoC.Core64.hit (PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run j lines x)) = 0#1) ∧
      (∀ j, 0 < j → j < c →
        PhysProofSoC.Core64.val (PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run j lines x)) .begins = 0#1 ∧
        (PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run j lines x)).reg .phase ≠ PhysProofSoC.Core64.Phase.halted) := by
  have one (j : Nat) (hj : j < 1) :
      PhysProofSoC.Core64.hit (PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run j lines x)) = 0#1 := by
    obtain rfl : j = 0 := by omega
    exact PhysProofSoC.Core64Clint.first_quiet h
  cases hh : i.base.halted
  case true =>
    obtain ⟨a, b⟩ := PhysProofSoC.Core64Irq.irq_halted h lines hh
    refine ⟨1, Nat.le_refl _, by decide, a, ?_, one, fun _ h0 h1 => by omega⟩
    rw [b, List.append_nil]
    unfold PhysProofISA.Stage3Irq.stepIrq; rw [ite_eq_left hh]; split <;> rfl
  have e : PhysProofISA.Stage3Irq.stepIrq (lines 0) i = match i.taken (lines 0) with
    | some code => { i with base := PhysProofISA.Stage3Irq.enterIrq i.base code }
    | none => match PhysProofISA.Stage3Irq.irqAccess i.base with
      | some a => i.access (lines 0) a
      | none => { i with base := stepStage3 i.base } := by
    unfold PhysProofISA.Stage3Irq.stepIrq; rw [hh]; rfl
  rw [e]
  cases ht : i.taken (lines 0) with
  | some c =>
    obtain ⟨a, b⟩ := PhysProofSoC.Core64Irq.irq_taken h lines hh ht
    exact ⟨1, Nat.le_refl _, by decide, a, by rw [b, List.append_nil]; rfl, one, fun _ h0 h1 => by omega⟩
  | none =>
    cases ha : PhysProofISA.Stage3Irq.irqAccess i.base with
    | some a =>
      obtain ⟨y, z⟩ := PhysProofSoC.Core64Irq.irq_access_step h lines hh ht ha
      obtain ⟨w, hw, cw, hp, _⟩ := PhysProofSoC.Core64Irq.irqAccess_word ha
      obtain ⟨p1, r2, _, _⟩ := PhysProofSoC.Core64Irq.ready_direct h.core hh hp hw
      have i1 : PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run 1 lines x) =
          PhysProofSoC.Core64.core.step (PhysProofSoC.Core64Irq.inner x) :=
        PhysProofSoC.Core64Clint.ordinary_one h lines hh ht
      have i2 : PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run 2 lines x) =
          PhysProofSoC.Core64.core.step (PhysProofSoC.Core64.core.step (PhysProofSoC.Core64Irq.inner x)) := by
        rw [← i1] at p1 ⊢
        obtain ⟨b1, e1, _⟩ := PhysProofSoC.Core64.phase_decode p1
        exact PhysProofSoC.Core64Irq.inner_step (s := PhysProofSoC.Core64Irq.drive (lines 1) (PhysProofSoC.Core64Irq.run 1 lines x))
          (PhysProofSoC.Core64Irq.take_zero (by rw [PhysProofSoC.Core64Irq.inner_drive, PhysProofSoC.Core64.begins_eq, b1, BitVec.zero_and]))
          (PhysProofSoC.Core64Irq.wake_zero (by change (PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run 1 lines x)).reg .phase ≠ _; rw [p1]; decide))
          (PhysProofSoC.Core64Irq.access_zero e1)
      refine ⟨3, by decide, by decide, y, ?_, ?_, ?_⟩
      · rw [z, List.append_nil]; exact PhysProofSoC.Core64.writeReg3_uart _ _ _
      · intro j hj
        by_cases j0 : j < 1
        · exact one j j0
        by_cases j1 : j = 1
        · subst j1; rw [i1]; exact PhysProofSoC.Core64.hit_phase (by rw [p1]; decide)
        obtain rfl : j = 2 := by omega
        rw [i2]
        refine PhysProofSoC.Core64.hit_kind ?_ ?_
        · rw [PhysProofSoC.Core64.val_eq]; change BitVec.ofBool (PhysProofSoC.Core64.val _ .op == 0b0000011#7) &&& _ = _
          rw [show PhysProofSoC.Core64.val _ .op = _ from PhysProofSoC.Core64.op_val, r2.ir, cw.op]; exact BitVec.zero_and
        · rw [PhysProofSoC.Core64.val_eq]; change BitVec.ofBool (PhysProofSoC.Core64.val _ .op == 0b0100011#7) &&& _ = _
          rw [show PhysProofSoC.Core64.val _ .op = _ from PhysProofSoC.Core64.op_val, r2.ir, cw.op]; exact BitVec.zero_and
      · intro j h0 hj
        by_cases j1 : j = 1
        · subst j1; rw [i1]
          exact ⟨by rw [PhysProofSoC.Core64.begins_eq, (PhysProofSoC.Core64.phase_decode p1).1, BitVec.zero_and],
                 by rw [p1]; decide⟩
        · obtain rfl : j = 2 := by omega
          rw [i2]
          exact ⟨by rw [PhysProofSoC.Core64.begins_eq, (PhysProofSoC.Core64.phase_exec r2.phase).1, BitVec.zero_and],
                 by rw [r2.phase]; decide⟩
    | none =>
      obtain ⟨c, c1, c2, hi, hs, hu⟩ := PhysProofSoC.Core64.core_step_inside h.core hh
      obtain ⟨o1, o2, o3, o4⟩ := PhysProofSoC.Core64Clint.ordinary_run h lines hh ht ha c hi
      refine ⟨c, c1, c2, ⟨by rw [o1]; exact hs, o2.trans h.mie, o3.trans h.soft⟩, by rw [o4]; exact hu,
        fun j hj => ?_, fun j h0 hj => ?_⟩
      · rw [(PhysProofSoC.Core64Clint.ordinary_run h lines hh ht ha j fun u u0 u1 => hi u u0 (by omega)).inner]
        exact PhysProofSoC.Core64.no_hit h.core hh (hn hh ht) hi j hj
      · rw [(PhysProofSoC.Core64Clint.ordinary_run h lines hh ht ha j fun u u0 u1 => hi u u0 (by omega)).inner]
        exact ⟨(hi j h0 hj).begins, (hi j h0 hj).phase⟩

private theorem access_step_inside {s : State RC M} {m : PhysProofISA.Stage3Clint.ClintState}
    (h : PhysProofSoC.Core64Clint.SyncClint s m) (ext : Nat → BitVec 1) (hh : m.irq.base.halted = false)
    (ht : m.irq.taken (PhysProofSoC.Core64Clint.linesAt ext s 0) = none)
    {a : PhysProofISA.Stage3Clint.DataAccess} {r : PhysProofISA.Stage3Clint.ClintReg} {q : PhysProofISA.Stage3Clint.Part}
    (hc : PhysProofISA.Stage3Clint.clintAccess m.irq.base = some (a, r, q)) :
    ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
      PhysProofSoC.Core64Clint.SyncClint (PhysProofSoC.Core64Clint.run c ext s)
        (m.access ⟨ext 0, s.reg .tick⟩ a r q) ∧
      (PhysProofSoC.Core64Clint.run c ext s).reg .tick = s.reg .tick + BitVec.ofNat 64 c ∧
      (m.access ⟨ext 0, s.reg .tick⟩ a r q).irq.base.uartTx =
        m.irq.base.uartTx ++ PhysProofSoC.Core64Clint.sent c ext s ∧
      ∀ j, 0 < j → j < c →
        PhysProofSoC.Core64.val (base (PhysProofSoC.Core64Clint.run j ext s)) .begins = 0#1 ∧
        (base (PhysProofSoC.Core64Clint.run j ext s)).reg .phase ≠ PhysProofSoC.Core64.Phase.halted := by
  obtain ⟨n, pa, w, k, imm, n16, hs, hq, hi, hx, d, hd, p, hw, hb, hat⟩ := PhysProofSoC.Core64.the_hit h.irq.core hh hc
  have hfw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some w := by
    have := ((hi n (by
      apply Nat.pos_of_ne_zero; rintro rfl
      exact absurd ((PhysProofSoC.Core64Clint.first_quiet h.irq).symm.trans hx) (by decide)) (Nat.le_refl _)).exec p.phase).1
    rw [this, hw]
  have ha := PhysProofSoC.Core64Clint.no_irqAccess hfw hd
  have ord (j : Nat) (hj : j ≤ n) := PhysProofSoC.Core64Clint.ordinary_run h.irq (PhysProofSoC.Core64Clint.linesAt ext s) hh ht ha j
    fun u u0 u1 => hi u u0 (by omega)
  have quiet (j : Nat) (hj : j ≤ n) : PhysProofSoC.Core64Clint.Quiet j ext s :=
    PhysProofSoC.Core64Clint.quiet_run j ext s fun u hu => by
      rw [(ord u (by omega)).inner]; exact hq u (by omega)
  have bases (j : Nat) (hj : j ≤ n) : base (PhysProofSoC.Core64Clint.run j ext s) = PhysProofSoC.Core64.core.run j (base s) :=
    (quiet j hj).inner.inner.trans (ord j hj).inner
  have n0 : 0 < n := by
    apply Nat.pos_of_ne_zero; rintro rfl
    exact absurd ((PhysProofSoC.Core64Clint.first_quiet h.irq).symm.trans hx) (by decide)
  have held : (PhysProofSoC.Core64Clint.run n ext s).reg .tickHeld = s.reg .tick := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    exact PhysProofSoC.Core64Clint.held_run ext (h.irq.begins hh).2 u fun j j0 j1 => by
      rw [bases j (by omega)]; exact (hi j j0 (by omega)).begins
  have qn := quiet n (Nat.le_refl _)
  have on := ord n (Nat.le_refl _)
  obtain ⟨T, hT⟩ : ∃ T, T = drive (ext n) (PhysProofSoC.Core64Clint.run n ext s) := ⟨_, rfl⟩
  have bT : base T = PhysProofSoC.Core64.core.run n (base s) := by rw [hT]; exact bases n (Nat.le_refl _)
  have in_n := hi n n0 (Nat.le_refl _)
  change PhysProofSoC.Core64.Placed (PhysProofSoC.Core64.core.run n (base s)) _ _ _ _ at p
  change PhysProofSoC.Core64.hit (PhysProofSoC.Core64.core.run n (base s)) = _ at hx
  change (PhysProofSoC.Core64.core.run n (base s)).reg .ir = _ at hw
  change (PhysProofSoC.Core64.core.run n (base s)).reg .b = _ at hb
  change PhysProofSoC.Core64.Inside _ (PhysProofSoC.Core64.core.run n (base s)) at in_n
  rw [← bT] at p hx hw hb in_n
  have ha0 : PhysProofSoC.Core64Irq.coreIrq.settle (PhysProofSoC.Core64Clint.inner T) .access = 0#1 :=
    PhysProofSoC.Core64Irq.no_access ha in_n.exec
  have step1 : PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.coreIrq.step (PhysProofSoC.Core64Clint.inner T)) =
      PhysProofSoC.Core64.core.step (base T) :=
    PhysProofSoC.Core64Irq.inner_step (PhysProofSoC.Core64Irq.take_zero in_n.begins)
      (PhysProofSoC.Core64Irq.wake_zero in_n.phase) ha0
  obtain ⟨k1, k2⟩ := PhysProofSoC.Core64Irq.regs_kept ha0
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := PhysProofSoC.Core64Clint.device_step d hd p hw hb hx hat step1
  have t1 : T.reg .msip = m.msip := by rw [hT]; exact qn.msip.trans h.msip
  have t2 : T.reg .mtimecmp = m.mtimecmp := by rw [hT]; exact qn.mtimecmp.trans h.mtimecmp
  have t3 : T.reg .offset = m.offset := by rw [hT]; exact qn.offset.trans h.offset
  have t4 : T.reg .tickHeld = s.reg .tick := by rw [hT]; exact held
  have t5 : (PhysProofSoC.Core64Clint.inner T).reg .mie = m.irq.mie := by
    have := congrArg (fun x : State PhysProofSoC.Core64Irq.RI M => x.reg .mie) (qn.inner 0#3)
    rw [hT]; exact this.trans (on.mie.trans h.irq.mie)
  have t6 : (PhysProofSoC.Core64Clint.inner T).reg .soft = m.irq.soft := by
    have := congrArg (fun x : State PhysProofSoC.Core64Irq.RI M => x.reg .soft) (qn.inner 0#3)
    rw [hT]; exact this.trans (on.soft.trans h.irq.soft)
  have t7 : T.reg .tick = s.reg .tick + BitVec.ofNat 64 n := by rw [hT]; exact qn.tick
  have t8 : PhysProofSoC.Core64.tx (base T) = [] := (PhysProofSoC.Core64.hit_rel d p hw hx).2.1
  have hsn : PhysProofSoC.Core64Clint.sent (n + 1) ext s = [] := by
    have t9 : PhysProofSoC.Core64.tx (base (PhysProofSoC.Core64Clint.run n ext s)) = [] := by rw [hT] at t8; exact t8
    rw [PhysProofSoC.Core64Clint.sent_add, qn.sent, on.sent, PhysProofSoC.Core64Clint.sent_one, t9, List.append_nil]
    exact hs
  have hrun : PhysProofSoC.Core64Clint.run (n + 1) ext s = coreClint.step T := by
    rw [hT]; exact PhysProofSoC.Core64Clint.run_succ n ext s
  rw [PhysProofSoC.Core64Clint.seen_eq (i := ⟨ext 0, s.reg .tick⟩) t1 t2 t3 t4] at e1 e6 e7 e8
  refine ⟨n + 1, by omega, by omega, ?_, ?_, ?_, fun j h0 hj => ?_⟩
  · rw [hrun]
    obtain ⟨u1, u2, u3, _⟩ := PhysProofSoC.Core64Clint.during (st := m.irq.base) h.irq.core.legal
    have pc4 : jumpMisaligned ((bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base)).pc + 4#64) = false := by
      rw [u2]; exact PhysProofSoC.Core64Irq.next_pc_aligned h.irq.core.pc
    have fetch {st : Stage3State} (e : st.halted = false) :
        (base (coreClint.step T)).reg .phase = if st.halted then PhysProofSoC.Core64.Phase.halted else PhysProofSoC.Core64.Phase.fetch := by
      rw [e2, e]; rfl
    unfold PhysProofISA.Stage3Clint.ClintState.access
    by_cases e : a.acc = .write
    · simp only [e, true_and, ↓reduceIte] at e1 e6 e7 e8 ⊢
      refine ⟨⟨⟨e1, fetch (u3.trans hh), fun _ => e3, u1, pc4⟩, e4.trans (k1.trans t5), e5.trans (k2.trans t6)⟩, ?_, ?_, ?_⟩
      · rw [e6, t1]; cases r <;> rfl
      · rw [e7, t2]; cases r <;> rfl
      · rw [e8, t3, t4]; cases r <;> rfl
    · simp only [e, false_and, ↓reduceIte] at e1 e6 e7 e8 ⊢
      refine ⟨⟨⟨e1, fetch ?_, fun _ => e3, ?_, pc4⟩, e4.trans (k1.trans t5), e5.trans (k2.trans t6)⟩, e6.trans t1, e7.trans t2, e8.trans t3⟩
      · exact (PhysProofSoC.Core64Clint.halted_write _ _ _).trans (u3.trans hh)
      · exact PhysProofSoC.Core64Clint.legal_write u1 _ _ _
  · rw [hrun]
    change T.reg .tick + 1#64 = _
    rw [t7, BitVec.add_assoc]; congr 1
    rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [hsn, List.append_nil]
    obtain ⟨_, _, _, u4⟩ := PhysProofSoC.Core64Clint.during (st := m.irq.base) h.irq.core.legal
    unfold PhysProofISA.Stage3Clint.ClintState.access
    by_cases e : a.acc = .write
    · simp only [e, ↓reduceIte]; exact u4
    · simp only [e, ↓reduceIte]; exact (PhysProofSoC.Core64.writeReg3_uart _ _ _).trans u4
  · rw [bases j (by omega)]
    exact ⟨(hi j h0 (by omega)).begins, (hi j h0 (by omega)).phase⟩

private theorem clint_step_inside {s : State RC M} {m : PhysProofISA.Stage3Clint.ClintState}
    (h : PhysProofSoC.Core64Clint.SyncClint s m) (ext : Nat → BitVec 1) :
    ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
      PhysProofSoC.Core64Clint.SyncClint (PhysProofSoC.Core64Clint.run c ext s)
        (PhysProofISA.Stage3Clint.stepClint ⟨ext 0, s.reg .tick⟩ m) ∧
      (PhysProofSoC.Core64Clint.run c ext s).reg .tick = s.reg .tick + BitVec.ofNat 64 c ∧
      (PhysProofISA.Stage3Clint.stepClint ⟨ext 0, s.reg .tick⟩ m).irq.base.uartTx =
        m.irq.base.uartTx ++ PhysProofSoC.Core64Clint.sent c ext s ∧
      ∀ j, 0 < j → j < c →
        PhysProofSoC.Core64.val (base (PhysProofSoC.Core64Clint.run j ext s)) .begins = 0#1 ∧
        (base (PhysProofSoC.Core64Clint.run j ext s)).reg .phase ≠ PhysProofSoC.Core64.Phase.halted := by
  have hl := h.lines ext
  unfold PhysProofISA.Stage3Clint.stepClint
  cases hc : (if m.starts ⟨ext 0, s.reg .tick⟩ then PhysProofISA.Stage3Clint.clintAccess m.irq.base else none) with
  | some y =>
    obtain ⟨a, r, q⟩ := y
    split at hc
    case isFalse => cases hc
    next hs =>
    unfold PhysProofISA.Stage3Clint.ClintState.starts at hs
    rw [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hs
    exact access_step_inside h ext hs.1 (by rw [hl]; exact hs.2) hc
  | none =>
    obtain ⟨c, c1, c2, g1, g2, g3, g4⟩ := irq_step_quiet_inside h.irq (PhysProofSoC.Core64Clint.linesAt ext s) fun hh ht => by
      rw [hl] at ht
      have : m.starts ⟨ext 0, s.reg .tick⟩ = true := by unfold PhysProofISA.Stage3Clint.ClintState.starts; rw [hh, ht]; rfl
      rwa [this] at hc
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := PhysProofSoC.Core64Clint.quiet_run c ext s g3
    rw [hl] at g1 g2
    refine ⟨c, c1, c2, ⟨PhysProofSoC.Core64Clint.Same.sync (fun l => (o1 l).symm) g1, o3.trans h.msip, o4.trans h.mtimecmp, o5.trans h.offset⟩,
      o6, by rw [o2]; exact g2, fun j h0 hj => ?_⟩
    have qj := PhysProofSoC.Core64Clint.quiet_run j ext s (fun u hu => g3 u (Nat.lt_trans hu hj))
    unfold base
    rw [qj.inner.inner]
    exact g4 j h0 hj

private theorem clint_runs_inside {s : State RC M} {m : PhysProofISA.Stage3Clint.ClintState}
    (h : PhysProofSoC.Core64Clint.SyncClint s m) (ext : Nat → BitVec 1) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) ∧
      (∀ n,
        let i := fun k => (⟨ext (t k), s.reg .tick + BitVec.ofNat 64 (t k)⟩ : PhysProofISA.Stage3Clint.Sample)
        PhysProofSoC.Core64Clint.SyncClint (PhysProofSoC.Core64Clint.run (t n) ext s)
          (PhysProofISA.Stage3Clint.runClint n i m) ∧
        (PhysProofISA.Stage3Clint.runClint n i m).irq.base.uartTx =
          m.irq.base.uartTx ++ PhysProofSoC.Core64Clint.sent (t n) ext s) ∧
      (∀ i c, t i < c → c < t (i + 1) →
        PhysProofSoC.Core64.val (base (PhysProofSoC.Core64Clint.run c ext s)) .begins = 0#1 ∧
        (base (PhysProofSoC.Core64Clint.run c ext s)).reg .phase ≠ PhysProofSoC.Core64.Phase.halted) := by
  let P (p : Nat × PhysProofISA.Stage3Clint.ClintState) : Prop :=
    PhysProofSoC.Core64Clint.SyncClint (PhysProofSoC.Core64Clint.run p.1 ext s) p.2 ∧
    (PhysProofSoC.Core64Clint.run p.1 ext s).reg .tick = s.reg .tick + BitVec.ofNat 64 p.1 ∧
    p.2.irq.base.uartTx = m.irq.base.uartTx ++ PhysProofSoC.Core64Clint.sent p.1 ext s
  have next (p : { p // P p }) : ∃ q : { p // P p }, p.1.1 < q.1.1 ∧ q.1.1 ≤ p.1.1 + 75 ∧
      q.1.2 = PhysProofISA.Stage3Clint.stepClint ⟨ext p.1.1, s.reg .tick + BitVec.ofNat 64 p.1.1⟩ p.1.2 ∧
      ∀ c, p.1.1 < c → c < q.1.1 →
        PhysProofSoC.Core64.val (base (PhysProofSoC.Core64Clint.run c ext s)) .begins = 0#1 ∧
        (base (PhysProofSoC.Core64Clint.run c ext s)).reg .phase ≠ PhysProofSoC.Core64.Phase.halted := by
    obtain ⟨⟨k, x⟩, h1, h2, h3⟩ := p
    obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := clint_step_inside h1 (fun i => ext (k + i))
    change (PhysProofSoC.Core64Clint.run k ext s).reg .tick = _ at h2
    simp only [h2, Nat.add_zero] at c3 c4 c5
    refine ⟨⟨(k + c, PhysProofISA.Stage3Clint.stepClint ⟨ext k, s.reg .tick + BitVec.ofNat 64 k⟩ x), ?_, ?_, ?_⟩,
      by change k < k + c; omega, by change k + c ≤ k + 75; omega, rfl, fun c' hc1 hc2 => ?_⟩
    · change PhysProofSoC.Core64Clint.SyncClint (PhysProofSoC.Core64Clint.run (k + c) ext s) _
      rw [PhysProofSoC.Core64Clint.run_add]; exact c3
    · change (PhysProofSoC.Core64Clint.run (k + c) ext s).reg .tick = _
      rw [PhysProofSoC.Core64Clint.run_add, c4, BitVec.add_assoc]; congr 1
      rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · change _ = _ ++ PhysProofSoC.Core64Clint.sent (k + c) ext s
      rw [PhysProofSoC.Core64Clint.sent_add, c5, h3, List.append_assoc]
    · change k < c' at hc1
      change c' < k + c at hc2
      obtain ⟨j, rfl⟩ : ∃ j, c' = k + j := ⟨c' - k, by omega⟩
      rw [PhysProofSoC.Core64Clint.run_add]
      exact c6 j (by omega) (by omega)
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice next
  let g (n : Nat) : { p // P p } :=
    Nat.rec ⟨(0, m), h, (BitVec.add_zero _).symm, (List.append_nil _).symm⟩ (fun _ p => f p) n
  have hg (n : Nat) : (g n).1.2 = PhysProofISA.Stage3Clint.runClint n
      (fun k => ⟨ext (g k).1.1, s.reg .tick + BitVec.ofNat 64 (g k).1.1⟩) m := by
    induction n with
    | zero => rfl
    | succ n ih => rw [PhysProofSoC.Core64Clint.runClint_succ, ← ih]; exact (hf (g n)).2.2.1
  refine ⟨fun n => (g n).1.1, rfl, fun i => ⟨(hf (g i)).1, (hf (g i)).2.1⟩, fun n => ?_, fun i c hc1 hc2 => (hf (g i)).2.2.2 c hc1 hc2⟩
  dsimp only
  rw [← hg n]
  exact ⟨(g n).2.1, (g n).2.2.2⟩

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
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  subst hvm
  let s0 := vStateToHdl PhysProofSoC.Core64Clint.names vst0
  let s_rst := coreClint.resetState s0
  let ext := latchedExt portExt
  have hst0 : StateMatchesClean PhysProofSoC.Core64Clint.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64Clint_namesWf hwf
  obtain ⟨vst_rst', hrst', hmatch_rst⟩ :=
    verilog_reset_sound core64Clint_namesWf core64Clint_moduleWf hst0 (clintInputEnv_valid e_rst)
  have hrstEq : vst_rst' = vst_rst := Option.some.inj (hrst'.symm.trans hrst)
  subst hrstEq
  have hmatch0 : StateMatchesClean PhysProofSoC.Core64Clint.names (drive (ext 0) s_rst) vst_rst' := by
    rw [show ext 0 = 0#1 from rfl, core64Clint_drive_zero_reset_aux]
    exact hmatch_rst
  have hSync0 := PhysProofSystem.CorePreemptIsolation.resetCleanCore_sync (s := s_rst) (fun _ => rfl)
  obtain ⟨t, ht0, htstep, htn, htins⟩ := clint_runs_inside hSync0 ext
  have hTick0 : s_rst.reg .tick = 0#64 := rfl
  simp only [hTick0, BitVec.zero_add] at htn
  have hRunAt : ∀ c : Nat, ∃ vst_c,
      runVModule (moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs) c
        (fun k => clintInputEnv (portExt k)) vst_rst' = some vst_c ∧
      outputVModule (moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs)
        vst_c (clintInputEnv (portExt c)) false "begins_o" =
        some ⟨1, PhysProofSoC.Core64.val (base (PhysProofSoC.Core64Clint.run c ext s_rst)) .begins⟩ ∧
      vst_c.regs "phase" =
        some ⟨4, (base (PhysProofSoC.Core64Clint.run c ext s_rst)).reg .phase⟩ := by
    intro c
    obtain ⟨vst_c, hvrun, hmatch_c, _, houts⟩ :=
      verilog_run_sound core64Clint_namesWf core64Clint_moduleWf c
        (fun k => clintInputEnv (ext (k + 1))) (fun k => clintInputEnv_valid (ext (k + 1))) hmatch0
    rw [core64Clint_runWithInputs_eq] at hmatch_c houts
    have hBeg := houts _ clint_begins_mem
    simp only [Ref.val, PhysProofSoC.Core64Clint.settle_base] at hBeg
    have hPh := hmatch_c.1.1 (.irq (.core .phase))
    refine ⟨vst_c, hvrun, hBeg, ?_⟩
    exact hPh
  refine ⟨t, ⟨ht0, fun i => ?_, fun i => ⟨(htstep i).1, fun c hc1 hc2 hAt => ?_⟩⟩,
    fun i => (htstep i).2, ⟨ht0, htstep, fun n => (htn n).1, fun n => (htn n).2⟩⟩
  · obtain ⟨vst_c, hvrun, hBeg, hPh⟩ := hRunAt (t i)
    refine ⟨vst_c, hvrun, ?_⟩
    have hS := (htn i).1
    cases hh : (PhysProofOS.PreemptStrict.afterClint i (PhysProofSystem.CorePreemptIsolation.initMem s_rst)
        (PhysProofSystem.CorePreemptIsolation.initRegs s_rst)
        (PhysProofSystem.CorePreemptIsolation.schedSamples ext t)).irq.base.halted
    · left
      rw [hBeg, (hS.irq.begins hh).2]
    · right
      unfold PhysProofOS.PreemptStrict.afterClint at hh
      rw [hPh, hS.irq.core.phase, hh]
      rfl
  · obtain ⟨vst_c, hvrun, hBeg, hPh⟩ := hRunAt c
    obtain ⟨vst_c', hvrun', hDisj⟩ := hAt
    have hvEq : vst_c' = vst_c := Option.some.inj (hvrun'.symm.trans hvrun)
    subst hvEq
    obtain ⟨hB0, hP0⟩ := htins i c hc1 hc2
    rcases hDisj with h1 | h2
    · rw [hBeg, hB0] at h1
      exact absurd (Option.some.inj h1) (by decide)
    · rw [hPh] at h2
      simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      exact hP0 h2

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
  obtain ⟨t0, hB0, _, hS0⟩ := core64Clint_verilog_boundarySchedule_exists hparse hwf hrst portExt
  have htEq : t0 = t := funext (hB0.unique hB)
  rwa [← htEq]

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
  have hvm : vm = moduleToVModule PhysProofSoC.Core64.core PhysProofSoC.Core64.names [] :=
    Option.some.inj (hparse.symm.trans core64_verilog_parse)
  subst hvm
  dsimp only
  let s0 := vStateToHdl PhysProofSoC.Core64.names vst0
  let s_rst := PhysProofSoC.Core64.core.resetState s0
  have hst0 : StateMatchesClean PhysProofSoC.Core64.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64_namesWf hwf
  obtain ⟨vst_rst, hrst, hmatch_rst⟩ :=
    verilog_reset_sound core64_namesWf core64_moduleWf hst0 emptyInputEnv_valid
  refine ⟨vst_rst, hrst, vStateWf_of_stateMatchesClean hmatch_rst, hmatch_rst, fun c => ?_⟩
  obtain ⟨vst_c, hvrun, hmatch_c, _, _⟩ :=
    verilog_run_sound core64_namesWf core64_moduleWf c (fun _ => emptyInputEnv)
      (fun _ => emptyInputEnv_valid) hmatch_rst
  rw [core64_runWithInputs_eq] at hmatch_c
  exact ⟨vst_c, hvrun, vStateWf_of_stateMatchesClean hmatch_c, hmatch_c,
    vSent_core64_aux c s_rst vst_rst hmatch_rst⟩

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
  have hvm : vm = moduleToVModule PhysProofSoC.Core64.core PhysProofSoC.Core64.names [] :=
    Option.some.inj (hparse.symm.trans core64_verilog_parse)
  let s0 := vStateToHdl PhysProofSoC.Core64.names vst0
  have hst0 : StateMatchesClean PhysProofSoC.Core64.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64_namesWf (hvm ▸ hwf)
  have hRamEq : ramByte s0 = vRamByte vst0 := funext fun a => by
    unfold vRamByte; rw [vRamByte?_eq_of_matches_core64 hst0 a]; rfl
  have hGprEq : s0.mem .regs = vGpr vst0 := funext fun r => by
    unfold vGpr; rw [vGpr?_eq_of_matches_core64 hst0 r]; rfl
  obtain ⟨c, hcC, hPost⟩ := hCircuit s0 (by rw [hRamEq, hGprEq]; exact hInit)
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64_verilog_from_reset_lift hparse hwf
  refine ⟨vst_rst, c, hrst, hcC, fun d hd => ?_⟩
  obtain ⟨vst_d, hvrun, _, hmatch_d, _⟩ := hRun d
  obtain ⟨hPh, hRd, hMem⟩ := hPost d hd
  refine ⟨vst_d, hvrun, ?_, ?_, ?_⟩
  · have h : vst_d.regs "phase" = some ⟨4, (PhysProofSoC.Core64.core.run d (PhysProofSoC.Core64.core.resetState s0)).reg .phase⟩ :=
      hmatch_d.1.1 .phase
    rw [h, hPh]
  · rw [vGpr?_eq_of_matches_core64 hmatch_d rd, hRd]
  · rw [vReadU64?_eq_of_matches_core64 hmatch_d outAddr, hMem]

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
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  let s0 := vStateToHdl PhysProofSoC.Core64Clint.names vst0
  have hst0 : StateMatchesClean PhysProofSoC.Core64Clint.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf)
  have hRamEq : ramByte (base s0) = vRamByte vst0 := funext fun a => by
    unfold vRamByte; rw [vRamByte?_eq_of_matches_clint hst0 a]; rfl
  have hGprEq : (base s0).mem .regs = vGpr vst0 := funext fun r => by
    unfold vGpr; rw [vGpr?_eq_of_matches_clint hst0 r]; rfl
  obtain ⟨c, hcC, hPost⟩ := hCircuit s0 (latchedExt portExt) (by rw [hRamEq, hGprEq]; exact hInit)
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf e_rst portExt
  refine ⟨vst_rst, c, hrst, hcC, fun d hd => ?_⟩
  obtain ⟨vst_d, hvrun, _, hmatch_d, _⟩ := hRun d
  obtain ⟨hPh, hRd, hMem⟩ := hPost d hd
  refine ⟨vst_d, hvrun, ?_, ?_, ?_⟩
  · have h : vst_d.regs "phase" = some ⟨4, (base (PhysProofSoC.Core64Clint.run d (latchedExt portExt) (coreClint.resetState s0))).reg .phase⟩ :=
      hmatch_d.1.1 (.irq (.core .phase))
    rw [h, hPh]
  · rw [vGpr?_eq_of_matches_clint hmatch_d rd]; exact congrArg some hRd
  · rw [vReadU64?_eq_of_matches_clint hmatch_d outAddr]; exact congrArg some hMem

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
  have hAddr : ∀ a : BitVec 64, inDram a = true →
      0x80000000#64 + BitVec.ofNat 64 (8 * (a.extractLsb' 3 13).toNat + (a.extractLsb' 0 3).toFin.val) = a := by
    intro a ha
    rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl] at ha
    apply BitVec.eq_of_toNat_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at ha
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at *
    omega
  constructor
  · let st : State R M := {
      reg := fun r => PhysProofSoC.Core64.core.init r
      mem := fun {_ _} x => match x with
        | .regs => r0
        | .bank i => fun row => mem (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val)) }
    let vst := stateToVState PhysProofSoC.Core64.names st
    have hm : StateMatchesClean PhysProofSoC.Core64.names st vst :=
      stateToVState_matchesClean core64_namesWf st
    refine ⟨_, vst, core64_verilog_parse, vStateWf_of_stateMatchesClean hm, fun a ha => ?_, fun r => ?_⟩
    · rw [vRamByte?_eq_of_matches_core64 hm a]
      show some (mem _) = some (mem a)
      rw [hAddr a ha]
    · exact vGpr?_eq_of_matches_core64 hm r
  · let st : State RC M := {
      reg := fun r => coreClint.init r
      mem := fun {_ _} x => match x with
        | .regs => r0
        | .bank i => fun row => mem (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val)) }
    let vst := stateToVState PhysProofSoC.Core64Clint.names st
    have hm : StateMatchesClean PhysProofSoC.Core64Clint.names st vst :=
      stateToVState_matchesClean core64Clint_namesWf st
    refine ⟨_, vst, core64Clint_verilog_parse, vStateWf_of_stateMatchesClean hm, fun a ha => ?_, fun r => ?_⟩
    · rw [vRamByte?_eq_of_matches_clint hm a]
      show some (mem _) = some (mem a)
      rw [hAddr a ha]
    · exact vGpr?_eq_of_matches_clint hm r

end PhysProofSystem.VerilogBridge
