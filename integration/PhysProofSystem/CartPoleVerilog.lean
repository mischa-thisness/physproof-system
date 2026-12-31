import PhysProofSystem.VerilogBridge
import PhysProofSystem.CartPoleCore64

/-!
# PhysProofSystem.CartPoleVerilog — the committed CartPole controller on parsed `Core64.verilog` and `Core64Clint.verilog` (in an idealised closed-loop model, processor reset before every step)

Composes `PhysProofSoC.Core64PrinterSound` (`core64_verilog_sound` and `core64Clint_verilog_sound`)
and `PhysProofSystem.VerilogBridge` (`core64_verilog_from_reset_lift` and
`core64Clint_verilog_reset_run_sent`) with `PhysProofSystem.CartPoleCore64` so that from-reset
execution (with the processor reset and the program and input reloaded into memory before every
step in closed-loop runs), halted readout, 1-byte mutant refutation, direct Verilog-port UART
silence (`vSent = some []`), and closed-loop safety against FORGE-2's `Forge2SafetyContract` in an
idealised model hold directly on the parsed emitted Verilog-2005 strings `Core64.verilog` and
`Core64Clint.verilog` under `PhysProofSoC.Verilog` (`parseVerilogModule`, `resetVModule`,
`runVModule`, `outputVModule`), with zero `Hdl.State` and zero `.getD` hiding in the public theorem
statements (external EDA tools and committed `.v` byte-equality are only tested, not proved here;
no chip has been made):

* **Pure-Verilog DRAM & halted-output observables (`VWordsLoaded`, `VArenaInputs`,
  `VCartPoleResetMem`, `vCore64ForceA0?`, `vCore64ForceRam?`, `VCore64CartPoleDone`,
  `VCore64ClintCartPoleDone`):** read every instruction word, input doubleword, register (`phase`,
  `priv`, `mcause`, `mepc`, `regs[17]`, `regs[10]`), output doubleword (`0x8000_3020`), and UART
  output port (`"uart_valid"`, `"uart_byte"` via `vSent`) directly from `VState`/`outputVModule`.
* **From-reset execution & halted readout on parsed `Core64.verilog` and `Core64Clint.verilog`
  (`cartpole_core64_verilog_from_reset`, `cartpole_core64_verilog_done_of_halted`,
  `cartpole_core64Clint_verilog_from_reset`, `cartpole_core64Clint_verilog_done_of_halted`):**
  for any Q20 input `x ∈ wideBox`, any well-typed pre-reset Verilog state `vst0` satisfying
  `VCartPoleResetMem vst0 x` (and for `Core64Clint.verilog`, any reset input `e_rst` and any
  external `irq_ext` stream `portExt`), after one synchronous `resetVModule`, there is a unique
  first halted cycle `c ∈ [297, 22275]` such that every cycle `d < c` has `phase ≠ halted` and
  every cycle `d ≥ c` satisfies `VCore64{Clint}CartPoleDone` (M-mode, `mcause = CAUSE_ECALL_U`,
  `mepc = 0x8002_0000 + 4 * 241`, `a7 = 93`, both `a0` and `ram[0x8000_3020]` equal to
  `cartpoleNet x`, and `vSent = some []`). Conversely, halting at any cycle `d` implies
  `VCore64{Clint}CartPoleDone`.
* **Non-vacuity & 1-byte negative control on parsed Verilog (`cartpole_verilog_reset_exists`,
  `cartpole_core64_verilog_mutant_refuted`):** constructs well-typed `VCartPoleResetMem` states for
  every `x`, `bg`, `r0` on both `Core64.verilog` and `Core64Clint.verilog`, and proves that
  replacing `cartpoleCodeWords` with the 1-byte-tampered `mutantCodeWords` on `xInit` halts on
  parsed `Core64.verilog` within `c ∈ [297, 22275]` cycles with `a0 = ram[0x8000_3020] = 101051 ≠
  101132 = cartpoleNet xInit`.
* **Closed-loop composition on parsed Verilog (`VCore64ClosedLoopRun`, `VCore64ClintClosedLoopRun`,
  `cartpole_core64_verilog_supplies_hCtrl`, `cartpole_core64Clint_verilog_supplies_hCtrl`,
  `cartpole_core64_verilog_closed_loop_safe`, `cartpole_core64_verilog_closed_loop_exists`,
  `cartpole_core64Clint_verilog_closed_loop_safe`, `cartpole_core64Clint_verilog_closed_loop_exists`,
  `cartpole_verilog_closed_loop_nonvacuity`):** given `hForge2 : Forge2SafetyContract model`,
  `traj 0 ∈ model.Init`, and an explicit per-step Verilog hardware-in-the-loop run (ideal Q20
  quantized sensors, well-typed pre-reset `VCartPoleResetMem`, synchronous `resetVModule`, clocked
  until `phase = halted`, ideal motor reading `U k` from halted `a0` or `ram[0x8000_3020]`, exact
  discrete time steps), every step `k` satisfies `model.Safe (traj k)`, `InBox certBox (X k)`,
  halted `a0 = ram[0x8000_3020] = some (cartpoleNet (X k))`, `vSent = some []`, and
  `U k = cartpoleNet (X k)`.

**Scope boundary (what is NOT proved here):**
* **Verilog semantics & external EDA/silicon:** theorems govern the emitted Lean strings
  `Core64.verilog` and `Core64Clint.verilog` under our own 2-state Lean IEEE 1364-2005 subset
  (`PhysProofSoC.Verilog`: definite initial bitvectors, unsigned RHS evaluation, separate reset
  step `resetVModule`, `rst = false` during `runVModule`, permissive parser); byte-equality with
  committed `silicon/rtl/pp_rv64im*.v` and what Verilator/Icarus/Yosys make of it are
  checked by scripts. No chip has been made.
* **Physical & cross-repo modelling assumptions:** ideal Q20 quantized sensors, ideal motor, exact
  discrete time steps with completion before each tick, masked interrupts (`mie = 0`), TLB-free
  core, and `Forge2SafetyContract` (a parameter here; concrete instantiation against FORGE-2's
  `CartPoleClosedLoop.cartpole_closed_loop_safe_rat` follows in `CartPoleVerilogStack.lean`).
-/

namespace PhysProofSystem.CartPoleVerilog

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.CartPoleBytecode
open PhysProofSoC.Hdl
open PhysProofSoC.Verilog
open PhysProofSoC.VerilogPrinterSound
open PhysProofSoC.Core64PrinterSound (emptyInputEnv clintInputEnv latchedExt
  core64_verilog_parse core64_namesWf core64Clint_verilog_parse core64Clint_namesWf)
open PhysProofSoC.Core64 (R M core ramByte sent)
open PhysProofSoC.Core64Clint (RC coreClint base drive)
open PhysProofSystem.CartPoleStage3
open PhysProofSystem.CartPoleCore64
open PhysProofSystem.VerilogBridge

private abbrev vHaltedPhase : BitVec 4 := PhysProofSoC.Core64.Phase.halted

/-! ### Part 1: Pure-Verilog DRAM Predicates and Halted Output Observables -/

/-- Every 32-bit word in `ws` is explicitly present at `baseAddr + 4 * i` in the Verilog DRAM
    banks `bank0..bank7` of `vst`. -/
def VWordsLoaded (vst : VState) (baseAddr : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (hi : i < ws.length),
    vReadU32? vst (baseAddr + BitVec.ofNat 64 (4 * i)) = some ws[i]

/-- The four signed 64-bit Q20 state inputs `x = (x0, x1, x2, x3)` are explicitly present in
    little-endian doublewords at `arenaPa + 0, +8, +16, +24` in the Verilog DRAM banks of `vst`. -/
def VArenaInputs (vst : VState) (arenaPa : BitVec 64) (x : In4) : Prop :=
  vReadU64? vst arenaPa = some (BitVec.ofInt 64 x.1) ∧
  vReadU64? vst (arenaPa + 8#64) = some (BitVec.ofInt 64 x.2.1) ∧
  vReadU64? vst (arenaPa + 16#64) = some (BitVec.ofInt 64 x.2.2.1) ∧
  vReadU64? vst (arenaPa + 24#64) = some (BitVec.ofInt 64 x.2.2.2)

/-- Pre-reset Verilog DRAM image holding `cartpoleBootRom`, the 242 `cartpoleCodeWords`, and the
    four Q20 inputs `x`. All initial registers, all 32 slots of `"regs"`, and all other DRAM bytes
    are arbitrary. -/
structure VCartPoleResetMem (vst : VState) (x : In4) : Prop where
  rom    : VWordsLoaded vst CARTPOLE_ROM_PA cartpoleBootRom
  code   : VWordsLoaded vst CARTPOLE_CODE_PA cartpoleCodeWords
  inputs : VArenaInputs vst CARTPOLE_ARENA_PA x

/-- Signed 64-bit Q20 force word read directly from `"regs"[10]` (`a0`) of a Verilog state `vst`
    (`none` if absent or wrong width). -/
def vCore64ForceA0? (vst : VState) : Option Int :=
  (vGpr? vst 10#5).map BitVec.toInt

/-- Signed 64-bit Q20 force word read directly from arena memory `0x8000_3020` in `bank0..bank7`
    of a Verilog state `vst` (`none` if any byte is absent or wrong width). -/
def vCore64ForceRam? (vst : VState) : Option Int :=
  (vReadU64? vst (CARTPOLE_ARENA_PA + 32#64)).map BitVec.toInt

/-- Observable end state of parsed `Core64.verilog` at cycle `d` after synchronous reset `vst_rst`:
    `runVModule` reaches a state `vst_d` halted in M-mode on U-mode `ecall` at instruction 242 with
    `a7 = 93`, both `a0` and `ram[0x8000_3020]` equal to `cartpoleNet x` (as 64-bit word and exact
    signed `Int`), and the Verilog UART output ports `"uart_valid"`/`"uart_byte"` emit zero bytes
    (`vSent = some []`). -/
structure VCore64CartPoleDone (vm : VModule) (vst_rst : VState) (d : Nat) (x : In4) : Prop where
  state : ∃ vst_d,
    runVModule vm d (fun _ => emptyInputEnv) vst_rst = some vst_d ∧
    vst_d.regs "phase" = some ⟨4, vHaltedPhase⟩ ∧
    vst_d.regs "priv" = some ⟨2, PRIV_M⟩ ∧
    vst_d.regs "mcause" = some ⟨64, CAUSE_ECALL_U⟩ ∧
    vst_d.regs "mepc" = some ⟨64, CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241)⟩ ∧
    vGpr? vst_d 17#5 = some 93#64 ∧
    vGpr? vst_d 10#5 = some (BitVec.ofInt 64 (cartpoleNet x)) ∧
    vCore64ForceA0? vst_d = some (cartpoleNet x) ∧
    vReadU64? vst_d (CARTPOLE_ARENA_PA + 32#64) = some (BitVec.ofInt 64 (cartpoleNet x)) ∧
    vCore64ForceRam? vst_d = some (cartpoleNet x)
  uart  : vSent vm d (fun _ => emptyInputEnv) vst_rst = some []

/-- Observable end state of parsed `Core64Clint.verilog` at cycle `d` after synchronous reset
    `vst_rst` under external `irq_ext` port stream `portExt`. -/
structure VCore64ClintCartPoleDone (vm : VModule) (vst_rst : VState)
    (portExt : Nat → BitVec 1) (d : Nat) (x : In4) : Prop where
  state : ∃ vst_d,
    runVModule vm d (fun k => clintInputEnv (portExt k)) vst_rst = some vst_d ∧
    vst_d.regs "phase" = some ⟨4, vHaltedPhase⟩ ∧
    vst_d.regs "priv" = some ⟨2, PRIV_M⟩ ∧
    vst_d.regs "mcause" = some ⟨64, CAUSE_ECALL_U⟩ ∧
    vst_d.regs "mepc" = some ⟨64, CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241)⟩ ∧
    vGpr? vst_d 17#5 = some 93#64 ∧
    vGpr? vst_d 10#5 = some (BitVec.ofInt 64 (cartpoleNet x)) ∧
    vCore64ForceA0? vst_d = some (cartpoleNet x) ∧
    vReadU64? vst_d (CARTPOLE_ARENA_PA + 32#64) = some (BitVec.ofInt 64 (cartpoleNet x)) ∧
    vCore64ForceRam? vst_d = some (cartpoleNet x)
  uart  : vSent vm d (fun k => clintInputEnv (portExt k)) vst_rst = some []

/-! ### Part 1.5: Private Bridge Helpers -/

private theorem vReadU32?_eq_of_matches_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst) (a : BitVec 64) :
    vReadU32? vst a = some (readU32 (ramByte s) a) := by
  simp [vReadU32?, vRamByte?_eq_of_matches_core64 hm, readU32]

private theorem wordsLoaded_of_v_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst)
    {baseAddr : BitVec 64} {ws : List (BitVec 32)}
    (h : VWordsLoaded vst baseAddr ws) : WordsLoaded (ramByte s) baseAddr ws := fun i hi => by
  have h1 := vReadU32?_eq_of_matches_core64 hm (baseAddr + BitVec.ofNat 64 (4 * i))
  have h2 := h i hi
  rw [h1] at h2
  exact Option.some.inj h2

private theorem vWordsLoaded_of_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst)
    {baseAddr : BitVec 64} {ws : List (BitVec 32)}
    (h : WordsLoaded (ramByte s) baseAddr ws) : VWordsLoaded vst baseAddr ws := fun i hi => by
  rw [vReadU32?_eq_of_matches_core64 hm, h i hi]

private theorem wordsLoaded_of_v_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst)
    {baseAddr : BitVec 64} {ws : List (BitVec 32)}
    (h : VWordsLoaded vst baseAddr ws) : WordsLoaded (ramByte (base s)) baseAddr ws := fun i hi => by
  have h1 := vReadU32?_eq_of_matches_clint hm (baseAddr + BitVec.ofNat 64 (4 * i))
  have h2 := h i hi
  rw [h1] at h2
  exact Option.some.inj h2

private theorem vWordsLoaded_of_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst)
    {baseAddr : BitVec 64} {ws : List (BitVec 32)}
    (h : WordsLoaded (ramByte (base s)) baseAddr ws) : VWordsLoaded vst baseAddr ws := fun i hi => by
  rw [vReadU32?_eq_of_matches_clint hm, h i hi]

private theorem arenaInputs_of_v_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst)
    {arenaPa : BitVec 64} {x : In4}
    (h : VArenaInputs vst arenaPa x) : ArenaInputs (ramByte s) arenaPa x := by
  rcases h with ⟨h0, h1, h2, h3⟩
  rw [vReadU64?_eq_of_matches_core64 hm] at h0 h1 h2 h3
  exact ⟨Option.some.inj h0, Option.some.inj h1, Option.some.inj h2, Option.some.inj h3⟩

private theorem vArenaInputs_of_core64 {s : State R M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s vst)
    {arenaPa : BitVec 64} {x : In4}
    (h : ArenaInputs (ramByte s) arenaPa x) : VArenaInputs vst arenaPa x := by
  rcases h with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [vReadU64?_eq_of_matches_core64 hm] <;> simp [h0, h1, h2, h3]

private theorem arenaInputs_of_v_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst)
    {arenaPa : BitVec 64} {x : In4}
    (h : VArenaInputs vst arenaPa x) : ArenaInputs (ramByte (base s)) arenaPa x := by
  rcases h with ⟨h0, h1, h2, h3⟩
  rw [vReadU64?_eq_of_matches_clint hm] at h0 h1 h2 h3
  exact ⟨Option.some.inj h0, Option.some.inj h1, Option.some.inj h2, Option.some.inj h3⟩

private theorem vArenaInputs_of_clint {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst)
    {arenaPa : BitVec 64} {x : In4}
    (h : ArenaInputs (ramByte (base s)) arenaPa x) : VArenaInputs vst arenaPa x := by
  rcases h with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [vReadU64?_eq_of_matches_clint hm] <;> simp [h0, h1, h2, h3]

private theorem core64Reset_of_v {s0 : State R M} {vst0 : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64.names s0 vst0)
    {x : In4} (hMem : VCartPoleResetMem vst0 x) :
    Core64CartPoleReset (core.resetState s0) x where
  reset _ := rfl
  mem :=
    { rom := wordsLoaded_of_v_core64 hm hMem.rom
      code := wordsLoaded_of_v_core64 hm hMem.code
      inputs := arenaInputs_of_v_core64 hm hMem.inputs }

private theorem core64ClintReset_of_v {s0 : State RC M} {vst0 : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s0 vst0)
    {x : In4} (hMem : VCartPoleResetMem vst0 x) :
    Core64ClintCartPoleReset (coreClint.resetState s0) x where
  reset _ := rfl
  mem :=
    { rom := wordsLoaded_of_v_clint hm hMem.rom
      code := wordsLoaded_of_v_clint hm hMem.code
      inputs := arenaInputs_of_v_clint hm hMem.inputs }

private theorem vCore64CartPoleDone_of_core
    {vm : VModule} {vst_rst vst_d : VState} {s_rst : State R M} {d : Nat} {x : In4}
    (hvrun : runVModule vm d (fun _ => emptyInputEnv) vst_rst = some vst_d)
    (hm : StateMatchesClean PhysProofSoC.Core64.names (core.run d s_rst) vst_d)
    (hSent : vSent vm d (fun _ => emptyInputEnv) vst_rst = some (sent d s_rst))
    (hDone : Core64CartPoleDone s_rst d x) :
    VCore64CartPoleDone vm vst_rst d x where
  state := by
    refine ⟨vst_d, hvrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : vst_d.regs "phase" = some ⟨4, (core.run d s_rst).reg .phase⟩ := hm.1.1 .phase
      rw [h, hDone.halted]
    · have h : vst_d.regs "priv" = some ⟨2, (core.run d s_rst).reg .priv⟩ := hm.1.1 .priv
      rw [h, hDone.priv]
    · have h : vst_d.regs "mcause" = some ⟨64, (core.run d s_rst).reg (.csr .mcause)⟩ :=
        hm.1.1 (.csr .mcause)
      rw [h, hDone.mcause]
    · have h : vst_d.regs "mepc" = some ⟨64, (core.run d s_rst).reg (.csr .mepc)⟩ :=
        hm.1.1 (.csr .mepc)
      rw [h, hDone.mepc]
    · rw [vGpr?_eq_of_matches_core64 hm 17#5, hDone.a7]
    · rw [vGpr?_eq_of_matches_core64 hm 10#5, hDone.a0Word]
    · simp [vCore64ForceA0?, vGpr?_eq_of_matches_core64 hm 10#5, hDone.a0Int]
    · rw [vReadU64?_eq_of_matches_core64 hm, hDone.ramWord]
    · simp [vCore64ForceRam?, vReadU64?_eq_of_matches_core64 hm, hDone.ramInt]
  uart := by rw [hSent, hDone.uart]

private theorem vCore64ClintCartPoleDone_of_core
    {vm : VModule} {vst_rst vst_d : VState} {s_rst : State RC M}
    {portExt : Nat → BitVec 1} {d : Nat} {x : In4}
    (hvrun : runVModule vm d (fun k => clintInputEnv (portExt k)) vst_rst = some vst_d)
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names
      (drive (latchedExt portExt d) (PhysProofSoC.Core64Clint.run d (latchedExt portExt) s_rst)) vst_d)
    (hSent : vSent vm d (fun k => clintInputEnv (portExt k)) vst_rst =
      some (PhysProofSoC.Core64Clint.sent d (latchedExt portExt) s_rst))
    (hDone : Core64ClintCartPoleDone s_rst (latchedExt portExt) d x) :
    VCore64ClintCartPoleDone vm vst_rst portExt d x where
  state := by
    refine ⟨vst_d, hvrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : vst_d.regs "phase" =
          some ⟨4, (base (PhysProofSoC.Core64Clint.run d (latchedExt portExt) s_rst)).reg .phase⟩ :=
        hm.1.1 (.irq (.core .phase))
      rw [h, hDone.halted]
    · have h : vst_d.regs "priv" =
          some ⟨2, (base (PhysProofSoC.Core64Clint.run d (latchedExt portExt) s_rst)).reg .priv⟩ :=
        hm.1.1 (.irq (.core .priv))
      rw [h, hDone.priv]
    · have h : vst_d.regs "mcause" =
          some ⟨64, (base (PhysProofSoC.Core64Clint.run d (latchedExt portExt) s_rst)).reg (.csr .mcause)⟩ :=
        hm.1.1 (.irq (.core (.csr .mcause)))
      rw [h, hDone.mcause]
    · have h : vst_d.regs "mepc" =
          some ⟨64, (base (PhysProofSoC.Core64Clint.run d (latchedExt portExt) s_rst)).reg (.csr .mepc)⟩ :=
        hm.1.1 (.irq (.core (.csr .mepc)))
      rw [h, hDone.mepc]
    · rw [vGpr?_eq_of_matches_clint hm 17#5]; exact congrArg some hDone.a7
    · rw [vGpr?_eq_of_matches_clint hm 10#5]; exact congrArg some hDone.a0Word
    · simp only [vCore64ForceA0?, vGpr?_eq_of_matches_clint hm 10#5, Option.map_some]
      exact congrArg some hDone.a0Int
    · rw [vReadU64?_eq_of_matches_clint hm]; exact congrArg some hDone.ramWord
    · simp only [vCore64ForceRam?, vReadU64?_eq_of_matches_clint hm, Option.map_some]
      exact congrArg some hDone.ramInt
  uart := by rw [hSent, hDone.uart]

private theorem core_resetState_vStateToHdl_eq {s : State R M}
    (hReset : ∀ {w} (r : R w), s.reg r = core.init r) :
    core.resetState (vStateToHdl PhysProofSoC.Core64.names
      (stateToVState PhysProofSoC.Core64.names s)) = s := by
  have hm := stateToVState_matchesClean core64_namesWf s
  cases s with
  | mk reg mem =>
    unfold Module.resetState
    congr 1
    · funext w r; exact (hReset r).symm
    · funext a d k addr
      have h := hm.1.2 k addr
      dsimp only [vStateToHdl]
      rw [h]
      simp

private theorem clint_resetState_vStateToHdl_eq {s : State RC M}
    (hReset : ∀ {w} (r : RC w), s.reg r = coreClint.init r) :
    coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names
      (stateToVState PhysProofSoC.Core64Clint.names s)) = s := by
  have hm := stateToVState_matchesClean core64Clint_namesWf s
  cases s with
  | mk reg mem =>
    unfold Module.resetState
    congr 1
    · funext w r; exact (hReset r).symm
    · funext a d k addr
      have h := hm.1.2 k addr
      dsimp only [vStateToHdl]
      rw [h]
      simp

/-! ### Part 2: From-Reset Execution, Halted Readout, and Negative Control on Parsed Verilog -/

/-- **From-reset execution on parsed `Core64.verilog`:**
    For every Q20 state `x ∈ wideBox` and every well-typed pre-reset Verilog state `vst0` holding
    `VCartPoleResetMem vst0 x`, synchronous reset `resetVModule` succeeds to `vst_rst`, and there
    is a unique first halted cycle `c ∈ [297, 22275]` such that `runVModule` has not halted at any
    `d < c` and satisfies `VCore64CartPoleDone vm vst_rst d x` for every `d ≥ c`. -/
theorem cartpole_core64_verilog_from_reset
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    (x : In4) (hx : InBox wideBox x)
    {vst0 : VState} (hwf : VStateWf vm vst0) (hMem : VCartPoleResetMem vst0 x) :
    ∃ vst_rst c,
      resetVModule vm emptyInputEnv vst0 = some vst_rst ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      (∀ d, d < c → ∃ vst_d,
        runVModule vm d (fun _ => emptyInputEnv) vst_rst = some vst_d ∧
        vst_d.regs "phase" ≠ some ⟨4, vHaltedPhase⟩) ∧
      (∀ d, c ≤ d → VCore64CartPoleDone vm vst_rst d x) := by
  have hvm : vm = moduleToVModule core PhysProofSoC.Core64.names [] :=
    Option.some.inj (hparse.symm.trans core64_verilog_parse)
  let s0 := vStateToHdl PhysProofSoC.Core64.names vst0
  have hst0 : StateMatchesClean PhysProofSoC.Core64.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64_namesWf (hvm ▸ hwf)
  have hReset := core64Reset_of_v hst0 hMem
  obtain ⟨c, hcLo, hcHi, hNotHalt, hDone⟩ :=
    cartpole_core64_from_reset x hx (core.resetState s0) hReset
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64_verilog_from_reset_lift hparse hwf
  refine ⟨vst_rst, c, hrst, hcLo, hcHi, fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨vst_d, hvrun, _, hmatch_d, _⟩ := hRun d
    refine ⟨vst_d, hvrun, fun hEq => ?_⟩
    have hPh : vst_d.regs "phase" = some ⟨4, (core.run d (core.resetState s0)).reg .phase⟩ :=
      hmatch_d.1.1 .phase
    rw [hPh] at hEq
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hEq
    exact hNotHalt d hd hEq
  · obtain ⟨vst_d, hvrun, _, hmatch_d, hSent⟩ := hRun d
    exact vCore64CartPoleDone_of_core hvrun hmatch_d hSent (hDone d hd)

/-- **Single-step halted readout on parsed `Core64.verilog`:**
    At ANY cycle `d` where a reset simulation of parsed `Core64.verilog` loaded with
    `VCartPoleResetMem vst0 x` (`x ∈ wideBox`) reaches `phase = halted`,
    `VCore64CartPoleDone vm vst_rst d x` holds. -/
theorem cartpole_core64_verilog_done_of_halted
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    (x : In4) (hx : InBox wideBox x)
    {vst0 vst_rst vst_d : VState} (hwf : VStateWf vm vst0) (hMem : VCartPoleResetMem vst0 x)
    (hrst : resetVModule vm emptyInputEnv vst0 = some vst_rst)
    (d : Nat)
    (hRun : runVModule vm d (fun _ => emptyInputEnv) vst_rst = some vst_d)
    (hHalt : vst_d.regs "phase" = some ⟨4, vHaltedPhase⟩) :
    VCore64CartPoleDone vm vst_rst d x := by
  have hvm : vm = moduleToVModule core PhysProofSoC.Core64.names [] :=
    Option.some.inj (hparse.symm.trans core64_verilog_parse)
  let s0 := vStateToHdl PhysProofSoC.Core64.names vst0
  have hst0 : StateMatchesClean PhysProofSoC.Core64.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64_namesWf (hvm ▸ hwf)
  obtain ⟨vst_rst', hrst', _, _, hRunAll⟩ := core64_verilog_from_reset_lift hparse hwf
  have hEqRst : vst_rst' = vst_rst := Option.some.inj (hrst'.symm.trans hrst)
  subst hEqRst
  obtain ⟨vst_d', hvrun', _, hmatch_d, hSent⟩ := hRunAll d
  have hEqD : vst_d' = vst_d := Option.some.inj (hvrun'.symm.trans hRun)
  subst hEqD
  have hPh : vst_d'.regs "phase" = some ⟨4, (core.run d (core.resetState s0)).reg .phase⟩ :=
    hmatch_d.1.1 .phase
  rw [hPh] at hHalt
  simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hHalt
  exact vCore64CartPoleDone_of_core hvrun' hmatch_d hSent
    (cartpole_core64_done_of_halted x hx (core.resetState s0) (core64Reset_of_v hst0 hMem) d hHalt)

/-- **From-reset execution on parsed `Core64Clint.verilog` (arbitrary external interrupt stream):**
    For every Q20 state `x ∈ wideBox`, every well-typed pre-reset Verilog state `vst0` holding
    `VCartPoleResetMem vst0 x`, every reset input `e_rst : BitVec 1`, and every external `irq_ext`
    port stream `portExt : Nat → BitVec 1`, synchronous reset succeeds to `vst_rst` and there is a
    unique first halted cycle `c ∈ [297, 22275]` such that `runVModule` has not halted at any
    `d < c` and satisfies `VCore64ClintCartPoleDone vm vst_rst portExt d x` for every `d ≥ c`. -/
theorem cartpole_core64Clint_verilog_from_reset
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (x : In4) (hx : InBox wideBox x)
    {vst0 : VState} (hwf : VStateWf vm vst0) (hMem : VCartPoleResetMem vst0 x)
    (e_rst : BitVec 1) (portExt : Nat → BitVec 1) :
    ∃ vst_rst c,
      resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      (∀ d, d < c → ∃ vst_d,
        runVModule vm d (fun k => clintInputEnv (portExt k)) vst_rst = some vst_d ∧
        vst_d.regs "phase" ≠ some ⟨4, vHaltedPhase⟩) ∧
      (∀ d, c ≤ d → VCore64ClintCartPoleDone vm vst_rst portExt d x) := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  let s0 := vStateToHdl PhysProofSoC.Core64Clint.names vst0
  have hst0 : StateMatchesClean PhysProofSoC.Core64Clint.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf)
  have hReset := core64ClintReset_of_v hst0 hMem
  obtain ⟨c, hcLo, hcHi, hNotHalt, hDone⟩ :=
    cartpole_core64Clint_from_reset x hx (coreClint.resetState s0) hReset (latchedExt portExt)
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf e_rst portExt
  refine ⟨vst_rst, c, hrst, hcLo, hcHi, fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨vst_d, hvrun, _, hmatch_d, _⟩ := hRun d
    refine ⟨vst_d, hvrun, fun hEq => ?_⟩
    have hPh : vst_d.regs "phase" =
        some ⟨4, (base (PhysProofSoC.Core64Clint.run d (latchedExt portExt) (coreClint.resetState s0))).reg .phase⟩ :=
      hmatch_d.1.1 (.irq (.core .phase))
    rw [hPh] at hEq
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hEq
    exact hNotHalt d hd hEq
  · obtain ⟨vst_d, hvrun, _, hmatch_d, hSent⟩ := hRun d
    exact vCore64ClintCartPoleDone_of_core hvrun hmatch_d hSent (hDone d hd)

/-- **Single-step halted readout on parsed `Core64Clint.verilog`:**
    At ANY cycle `d` where a reset simulation of parsed `Core64Clint.verilog` loaded with
    `VCartPoleResetMem vst0 x` (`x ∈ wideBox`) reaches `phase = halted` under arbitrary `e_rst` and
    `portExt`, `VCore64ClintCartPoleDone vm vst_rst portExt d x` holds. -/
theorem cartpole_core64Clint_verilog_done_of_halted
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (x : In4) (hx : InBox wideBox x)
    {vst0 vst_rst vst_d : VState} {e_rst : BitVec 1} {portExt : Nat → BitVec 1}
    (hwf : VStateWf vm vst0) (hMem : VCartPoleResetMem vst0 x)
    (hrst : resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst)
    (d : Nat)
    (hRun : runVModule vm d (fun k => clintInputEnv (portExt k)) vst_rst = some vst_d)
    (hHalt : vst_d.regs "phase" = some ⟨4, vHaltedPhase⟩) :
    VCore64ClintCartPoleDone vm vst_rst portExt d x := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  let s0 := vStateToHdl PhysProofSoC.Core64Clint.names vst0
  have hst0 : StateMatchesClean PhysProofSoC.Core64Clint.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf)
  obtain ⟨vst_rst', hrst', _, _, hRunAll⟩ :=
    core64Clint_verilog_reset_run_sent hparse hwf e_rst portExt
  have hEqRst : vst_rst' = vst_rst := Option.some.inj (hrst'.symm.trans hrst)
  subst hEqRst
  obtain ⟨vst_d', hvrun', _, hmatch_d, hSent⟩ := hRunAll d
  have hEqD : vst_d' = vst_d := Option.some.inj (hvrun'.symm.trans hRun)
  subst hEqD
  have hPh : vst_d'.regs "phase" =
      some ⟨4, (base (PhysProofSoC.Core64Clint.run d (latchedExt portExt) (coreClint.resetState s0))).reg .phase⟩ :=
    hmatch_d.1.1 (.irq (.core .phase))
  rw [hPh] at hHalt
  simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hHalt
  exact vCore64ClintCartPoleDone_of_core hvrun' hmatch_d hSent
    (cartpole_core64Clint_done_of_halted x hx (coreClint.resetState s0)
      (core64ClintReset_of_v hst0 hMem) (latchedExt portExt) d hHalt)

/-- **Non-vacuity for parsed `Core64.verilog`, parsed `Core64Clint.verilog`, and the 1-byte
    mutant control:** for every Q20 state `x`, every background DRAM `bg`, and every initial
    register file `r0`, both parsed Verilog modules admit well-typed pre-reset states satisfying
    `VCartPoleResetMem vst0 x` (agreeing with `initCartPoleMem cartpoleCodeWords x bg` on `inDram`
    and `r0` on `"regs"`), and parsed `Core64.verilog` also admits a well-typed pre-reset state
    loading `mutantCodeWords` on `xInit`. -/
theorem cartpole_verilog_reset_exists (x : In4) (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) :
    (∃ vm vst0,
      parseVerilogModule PhysProofSoC.Core64.verilog = some vm ∧
      VStateWf vm vst0 ∧
      VCartPoleResetMem vst0 x ∧
      (∀ a, inDram a = true → vRamByte? vst0 a = some (initCartPoleMem cartpoleCodeWords x bg a)) ∧
      (∀ r : BitVec 5, vGpr? vst0 r = some (r0 r))) ∧
    (∃ vm vst0,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      VStateWf vm vst0 ∧
      VCartPoleResetMem vst0 x ∧
      (∀ a, inDram a = true → vRamByte? vst0 a = some (initCartPoleMem cartpoleCodeWords x bg a)) ∧
      (∀ r : BitVec 5, vGpr? vst0 r = some (r0 r))) ∧
    (∃ vm vst0,
      parseVerilogModule PhysProofSoC.Core64.verilog = some vm ∧
      VStateWf vm vst0 ∧
      VWordsLoaded vst0 CARTPOLE_ROM_PA cartpoleBootRom ∧
      VWordsLoaded vst0 CARTPOLE_CODE_PA mutantCodeWords ∧
      VArenaInputs vst0 CARTPOLE_ARENA_PA xInit) := by
  obtain ⟨⟨s1, hR1, hDram1, hRegs1⟩, ⟨s2, hR2, hDram2, hRegs2⟩, ⟨s3, _, hRom3, hMut3, hIn3⟩⟩ :=
    cartpole_core_reset_exists x bg r0
  refine ⟨?_, ?_, ?_⟩
  · let vst1 := stateToVState PhysProofSoC.Core64.names s1
    have hm1 := stateToVState_matchesClean core64_namesWf s1
    refine ⟨_, vst1, core64_verilog_parse, vStateWf_of_stateMatchesClean hm1,
      ⟨vWordsLoaded_of_core64 hm1 hR1.mem.rom,
       vWordsLoaded_of_core64 hm1 hR1.mem.code,
       vArenaInputs_of_core64 hm1 hR1.mem.inputs⟩,
      fun a ha => by rw [vRamByte?_eq_of_matches_core64 hm1 a, hDram1 a ha],
      fun r => by rw [vGpr?_eq_of_matches_core64 hm1 r, hRegs1 r]⟩
  · let vst2 := stateToVState PhysProofSoC.Core64Clint.names s2
    have hm2 := stateToVState_matchesClean core64Clint_namesWf s2
    refine ⟨_, vst2, core64Clint_verilog_parse, vStateWf_of_stateMatchesClean hm2,
      ⟨vWordsLoaded_of_clint hm2 hR2.mem.rom,
       vWordsLoaded_of_clint hm2 hR2.mem.code,
       vArenaInputs_of_clint hm2 hR2.mem.inputs⟩,
      fun a ha => by rw [vRamByte?_eq_of_matches_clint hm2 a, hDram2 a ha],
      fun r => by rw [vGpr?_eq_of_matches_clint hm2 r, hRegs2 r]⟩
  · let vst3 := stateToVState PhysProofSoC.Core64.names s3
    have hm3 := stateToVState_matchesClean core64_namesWf s3
    exact ⟨_, vst3, core64_verilog_parse, vStateWf_of_stateMatchesClean hm3,
      vWordsLoaded_of_core64 hm3 hRom3, vWordsLoaded_of_core64 hm3 hMut3,
      vArenaInputs_of_core64 hm3 hIn3⟩

/-- **1-byte negative control on parsed `Core64.verilog`:**
    Loading `mutantCodeWords` instead of `cartpoleCodeWords` at `0x8000_2000` on `xInit` produces
    a halted parsed-Verilog simulation whose `a0` and `ram[0x8000_3020]` both equal
    `some 101051 ≠ some 101132 = some (cartpoleNet xInit)`. -/
theorem cartpole_core64_verilog_mutant_refuted
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    {vst0 : VState} (hwf : VStateWf vm vst0)
    (hRom : VWordsLoaded vst0 CARTPOLE_ROM_PA cartpoleBootRom)
    (hMut : VWordsLoaded vst0 CARTPOLE_CODE_PA mutantCodeWords)
    (hIn : VArenaInputs vst0 CARTPOLE_ARENA_PA xInit) :
    ∃ vst_rst c,
      resetVModule vm emptyInputEnv vst0 = some vst_rst ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      ∀ d, c ≤ d →
        ∃ vst_d,
          runVModule vm d (fun _ => emptyInputEnv) vst_rst = some vst_d ∧
          vst_d.regs "phase" = some ⟨4, vHaltedPhase⟩ ∧
          vCore64ForceA0? vst_d = some 101051 ∧
          vCore64ForceRam? vst_d = some 101051 ∧
          vCore64ForceA0? vst_d ≠ some (cartpoleNet xInit) ∧
          vCore64ForceRam? vst_d ≠ some (cartpoleNet xInit) := by
  have hvm : vm = moduleToVModule core PhysProofSoC.Core64.names [] :=
    Option.some.inj (hparse.symm.trans core64_verilog_parse)
  let s0 := vStateToHdl PhysProofSoC.Core64.names vst0
  have hst0 : StateMatchesClean PhysProofSoC.Core64.names s0 vst0 :=
    stateMatchesClean_of_vStateWf core64_namesWf (hvm ▸ hwf)
  obtain ⟨c, hcLo, hcHi, hMutPost⟩ :=
    cartpole_core64_mutant_refuted (core.resetState s0) (fun _ => rfl)
      (wordsLoaded_of_v_core64 hst0 hRom)
      (wordsLoaded_of_v_core64 hst0 hMut)
      (arenaInputs_of_v_core64 hst0 hIn)
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64_verilog_from_reset_lift hparse hwf
  refine ⟨vst_rst, c, hrst, hcLo, hcHi, fun d hd => ?_⟩
  obtain ⟨vst_d, hvrun, _, hmatch_d, _⟩ := hRun d
  obtain ⟨hPh, hA0, hRam, hNeA0, hNeRam⟩ := hMutPost d hd
  have hVA0 : vCore64ForceA0? vst_d = some (core64ForceA0 (core.resetState s0) d) := by
    simp [vCore64ForceA0?, core64ForceA0, vGpr?_eq_of_matches_core64 hmatch_d 10#5, s0]
  have hVRam : vCore64ForceRam? vst_d = some (core64ForceRam (core.resetState s0) d) := by
    simp [vCore64ForceRam?, core64ForceRam, vReadU64?_eq_of_matches_core64 hmatch_d, s0]
  refine ⟨vst_d, hvrun, ?_, by rw [hVA0, hA0], by rw [hVRam, hRam], ?_, ?_⟩
  · have h : vst_d.regs "phase" = some ⟨4, (core.run d (core.resetState s0)).reg .phase⟩ :=
      hmatch_d.1.1 .phase
    rw [h, hPh]
  · rw [hVA0]; exact fun hEq => hNeA0 (Option.some.inj hEq)
  · rw [hVRam]; exact fun hEq => hNeRam (Option.some.inj hEq)

/-! ### Part 3: Closed-Loop Composition on Parsed `Core64.verilog` and `Core64Clint.verilog` -/

/-- Explicit hardware-in-the-loop execution protocol directly on parsed `Core64.verilog`:
    at every exact discrete time step `k`:
    - `sensor_k` (**ideal Q20 quantized sensors**): `X k` satisfies `model.Sensor (traj k) (X k)`;
    - `wf_k`, `mem_k`, `reset_k` (**per-step well-typed Verilog reset**): `vst0 k` is well-typed
      and holds `cartpoleBootRom`, `cartpoleCodeWords`, and `X k` in `bank0..bank7`, and
      `resetVModule` yields `vstRst k`;
    - `run_k`, `halted_k` (**completion before deadline**): `runVModule` runs `cycles k` cycles to
      `vstHalt k` with `phase = halted` (achievable within `297 ≤ cycles k ≤ 22,275`);
    - `motor_k` (**ideal motor**): `U k` equals the signed Q20 force read directly from halted
      `"regs"[10]` (`a0`) or `0x8000_3020` in `bank0..bank7` of `vstHalt k`;
    - `plant_k` (**exact discrete time steps**): `traj (k + 1) = model.plant (traj k) (model.act (U k))`. -/
structure VCore64ClosedLoopRun {StateTy ForceTy : Type} (model : ClosedLoopModel StateTy ForceTy)
    (vm : VModule) (traj : Nat → StateTy) (X : Nat → In4) (U : Nat → Int)
    (vst0 vstRst vstHalt : Nat → VState) (cycles : Nat → Nat) : Prop where
  sensor_k : ∀ k, model.Sensor (traj k) (X k)
  wf_k     : ∀ k, VStateWf vm (vst0 k)
  mem_k    : ∀ k, VCartPoleResetMem (vst0 k) (X k)
  reset_k  : ∀ k, resetVModule vm emptyInputEnv (vst0 k) = some (vstRst k)
  run_k    : ∀ k, runVModule vm (cycles k) (fun _ => emptyInputEnv) (vstRst k) = some (vstHalt k)
  halted_k : ∀ k, (vstHalt k).regs "phase" = some ⟨4, vHaltedPhase⟩
  motor_k  : ∀ k, vCore64ForceA0? (vstHalt k) = some (U k) ∨
                  vCore64ForceRam? (vstHalt k) = some (U k)
  plant_k  : ∀ k, traj (k + 1) = model.plant (traj k) (model.act (U k))

/-- Explicit hardware-in-the-loop execution protocol directly on parsed `Core64Clint.verilog`, for
    arbitrary per-step reset inputs `eRst k` and external `irq_ext` port streams `portExt k`. -/
structure VCore64ClintClosedLoopRun {StateTy ForceTy : Type} (model : ClosedLoopModel StateTy ForceTy)
    (vm : VModule) (traj : Nat → StateTy) (X : Nat → In4) (U : Nat → Int)
    (vst0 vstRst vstHalt : Nat → VState)
    (eRst : Nat → BitVec 1) (portExt : Nat → Nat → BitVec 1) (cycles : Nat → Nat) : Prop where
  sensor_k : ∀ k, model.Sensor (traj k) (X k)
  wf_k     : ∀ k, VStateWf vm (vst0 k)
  mem_k    : ∀ k, VCartPoleResetMem (vst0 k) (X k)
  reset_k  : ∀ k, resetVModule vm (clintInputEnv (eRst k)) (vst0 k) = some (vstRst k)
  run_k    : ∀ k, runVModule vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k) =
                    some (vstHalt k)
  halted_k : ∀ k, (vstHalt k).regs "phase" = some ⟨4, vHaltedPhase⟩
  motor_k  : ∀ k, vCore64ForceA0? (vstHalt k) = some (U k) ∨
                  vCore64ForceRam? (vstHalt k) = some (U k)
  plant_k  : ∀ k, traj (k + 1) = model.plant (traj k) (model.act (U k))

/-- **Direct discharge of FORGE-2's `hCtrl` hypothesis from parsed `Core64.verilog`:**
    Whenever parsed `Core64.verilog` starts from a well-typed `VCartPoleResetMem` state, resets,
    and runs until `phase = halted`, reading either `a0` or `ram[0x8000_3020]` satisfies
    `∀ k, InBox certBox (X k) → U k = cartpoleNet (X k)`. -/
theorem cartpole_core64_verilog_supplies_hCtrl
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    (X : Nat → In4) (U : Nat → Int)
    (vst0 vstRst vstHalt : Nat → VState) (cycles : Nat → Nat)
    (hWf : ∀ k, VStateWf vm (vst0 k))
    (hMem : ∀ k, VCartPoleResetMem (vst0 k) (X k))
    (hReset : ∀ k, resetVModule vm emptyInputEnv (vst0 k) = some (vstRst k))
    (hRun : ∀ k, runVModule vm (cycles k) (fun _ => emptyInputEnv) (vstRst k) = some (vstHalt k))
    (hHalt : ∀ k, (vstHalt k).regs "phase" = some ⟨4, vHaltedPhase⟩)
    (hMotor : ∀ k, vCore64ForceA0? (vstHalt k) = some (U k) ∨
                   vCore64ForceRam? (vstHalt k) = some (U k)) :
    ∀ k, InBox certBox (X k) → U k = cartpoleNet (X k) := by
  intro k hIn
  have hDone := cartpole_core64_verilog_done_of_halted hparse (X k) (certBox_sub_wide (X k) hIn)
    (hWf k) (hMem k) (hReset k) (cycles k) (hRun k) (hHalt k)
  obtain ⟨vst_d, hvrun, _, _, _, _, _, _, hA0, _, hRam⟩ := hDone.state
  have hEq : vst_d = vstHalt k := Option.some.inj (hvrun.symm.trans (hRun k))
  subst hEq
  rcases hMotor k with hM | hM
  · exact Option.some.inj (hM.symm.trans hA0)
  · exact Option.some.inj (hM.symm.trans hRam)

/-- **Direct discharge of FORGE-2's `hCtrl` hypothesis from parsed `Core64Clint.verilog`:**
    Identical discharge under arbitrary per-step reset inputs `eRst k` and external `irq_ext`
    port streams `portExt k`. -/
theorem cartpole_core64Clint_verilog_supplies_hCtrl
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (X : Nat → In4) (U : Nat → Int)
    (vst0 vstRst vstHalt : Nat → VState)
    (eRst : Nat → BitVec 1) (portExt : Nat → Nat → BitVec 1) (cycles : Nat → Nat)
    (hWf : ∀ k, VStateWf vm (vst0 k))
    (hMem : ∀ k, VCartPoleResetMem (vst0 k) (X k))
    (hReset : ∀ k, resetVModule vm (clintInputEnv (eRst k)) (vst0 k) = some (vstRst k))
    (hRun : ∀ k, runVModule vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k) =
                   some (vstHalt k))
    (hHalt : ∀ k, (vstHalt k).regs "phase" = some ⟨4, vHaltedPhase⟩)
    (hMotor : ∀ k, vCore64ForceA0? (vstHalt k) = some (U k) ∨
                   vCore64ForceRam? (vstHalt k) = some (U k)) :
    ∀ k, InBox certBox (X k) → U k = cartpoleNet (X k) := by
  intro k hIn
  have hDone := cartpole_core64Clint_verilog_done_of_halted hparse (X k) (certBox_sub_wide (X k) hIn)
    (hWf k) (hMem k) (hReset k) (cycles k) (hRun k) (hHalt k)
  obtain ⟨vst_d, hvrun, _, _, _, _, _, _, hA0, _, hRam⟩ := hDone.state
  have hEq : vst_d = vstHalt k := Option.some.inj (hvrun.symm.trans (hRun k))
  subst hEq
  rcases hMotor k with hM | hM
  · exact Option.some.inj (hM.symm.trans hA0)
  · exact Option.some.inj (hM.symm.trans hRam)

/-- **Closed-loop safety directly on parsed `Core64.verilog`:**
    Given `hForge2 : Forge2SafetyContract model`, `model.Init (traj 0)`, and ANY
    `VCore64ClosedLoopRun` on parsed `Core64.verilog`, for ALL time `k : Nat`:
    `traj k` stays in `model.Safe`, `X k` stays in `certBox`, halted `a0` and `ram[0x8000_3020]`
    both equal `some (cartpoleNet (X k))`, the Verilog UART output ports emit `some []`, and
    `U k = cartpoleNet (X k)`. -/
theorem cartpole_core64_verilog_closed_loop_safe {StateTy ForceTy : Type}
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    (model : ClosedLoopModel StateTy ForceTy) (hForge2 : Forge2SafetyContract model)
    (traj : Nat → StateTy) (X : Nat → In4) (U : Nat → Int)
    (vst0 vstRst vstHalt : Nat → VState) (cycles : Nat → Nat)
    (hInit : model.Init (traj 0))
    (hLoop : VCore64ClosedLoopRun model vm traj X U vst0 vstRst vstHalt cycles) :
    ∀ k,
      model.Safe (traj k) ∧
      InBox certBox (X k) ∧
      vCore64ForceA0? (vstHalt k) = some (cartpoleNet (X k)) ∧
      vCore64ForceRam? (vstHalt k) = some (cartpoleNet (X k)) ∧
      vSent vm (cycles k) (fun _ => emptyInputEnv) (vstRst k) = some [] ∧
      U k = cartpoleNet (X k) := by
  have hCtrl := cartpole_core64_verilog_supplies_hCtrl hparse X U vst0 vstRst vstHalt cycles
    hLoop.wf_k hLoop.mem_k hLoop.reset_k hLoop.run_k hLoop.halted_k hLoop.motor_k
  have hAll := hForge2 traj X U hInit hLoop.sensor_k hCtrl hLoop.plant_k
  intro k
  obtain ⟨hSafe, hBox⟩ := hAll k
  have hDone := cartpole_core64_verilog_done_of_halted hparse (X k) (certBox_sub_wide (X k) hBox)
    (hLoop.wf_k k) (hLoop.mem_k k) (hLoop.reset_k k) (cycles k) (hLoop.run_k k) (hLoop.halted_k k)
  obtain ⟨vst_d, hvrun, _, _, _, _, _, _, hA0, _, hRam⟩ := hDone.state
  have hEq : vst_d = vstHalt k := Option.some.inj (hvrun.symm.trans (hLoop.run_k k))
  subst hEq
  exact ⟨hSafe, hBox, hA0, hRam, hDone.uart, hCtrl k hBox⟩

/-- **Existence of a `VCore64ClosedLoopRun` from any `model.Init` state on parsed `Core64.verilog`:**
    Uniformly bounded by `297 ≤ cycles k ≤ 22,275` per step. -/
theorem cartpole_core64_verilog_closed_loop_exists {StateTy ForceTy : Type}
    (model : ClosedLoopModel StateTy ForceTy) (hForge2 : Forge2SafetyContract model)
    (sensor : StateTy → In4) (hSens : ∀ s, model.Sensor s (sensor s))
    (s0 : StateTy) (hInit : model.Init s0) :
    ∃ vm traj X U vst0 vstRst vstHalt cycles,
      parseVerilogModule PhysProofSoC.Core64.verilog = some vm ∧
      traj 0 = s0 ∧
      VCore64ClosedLoopRun model vm traj X U vst0 vstRst vstHalt cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, model.Safe (traj k) ∧ InBox certBox (X k)) := by
  obtain ⟨traj, X, U, hwState, cycles, h0, hLoop, hCyc, hSafe⟩ :=
    cartpole_core64_closed_loop_exists model hForge2 sensor hSens s0 hInit
  let vm := moduleToVModule core PhysProofSoC.Core64.names []
  let vst0 : Nat → VState := fun k => stateToVState PhysProofSoC.Core64.names (hwState k)
  let vstRst : Nat → VState := fun k => (resetVModule vm emptyInputEnv (vst0 k)).getD (vst0 k)
  let vstHalt : Nat → VState := fun k =>
    (runVModule vm (cycles k) (fun _ => emptyInputEnv) (vstRst k)).getD (vst0 k)
  have hStep : ∀ k,
      VStateWf vm (vst0 k) ∧
      VCartPoleResetMem (vst0 k) (X k) ∧
      resetVModule vm emptyInputEnv (vst0 k) = some (vstRst k) ∧
      runVModule vm (cycles k) (fun _ => emptyInputEnv) (vstRst k) = some (vstHalt k) ∧
      StateMatchesClean PhysProofSoC.Core64.names (core.run (cycles k) (hwState k)) (vstHalt k) := by
    intro k
    have hm0 := stateToVState_matchesClean core64_namesWf (hwState k)
    have hwf0 : VStateWf vm (vst0 k) := vStateWf_of_stateMatchesClean hm0
    have hmem0 : VCartPoleResetMem (vst0 k) (X k) :=
      { rom := vWordsLoaded_of_core64 hm0 (hLoop.reset_k k).mem.rom
        code := vWordsLoaded_of_core64 hm0 (hLoop.reset_k k).mem.code
        inputs := vArenaInputs_of_core64 hm0 (hLoop.reset_k k).mem.inputs }
    obtain ⟨vr, hrst, _, _, hRun⟩ := core64_verilog_from_reset_lift core64_verilog_parse hwf0
    have hrst' : resetVModule vm emptyInputEnv (vst0 k) = some vr := hrst
    have hRstEq : vstRst k = vr := by
      show (resetVModule vm emptyInputEnv (vst0 k)).getD (vst0 k) = vr
      rw [hrst']; rfl
    obtain ⟨vh, hvrun, _, hmatch_h, _⟩ := hRun (cycles k)
    have hvrun' : runVModule vm (cycles k) (fun _ => emptyInputEnv) vr = some vh := hvrun
    have hHaltEq : vstHalt k = vh := by
      show (runVModule vm (cycles k) (fun _ => emptyInputEnv) (vstRst k)).getD (vst0 k) = vh
      rw [hRstEq, hvrun']; rfl
    have hCoreEq : core.resetState (vStateToHdl PhysProofSoC.Core64.names (vst0 k)) = hwState k :=
      core_resetState_vStateToHdl_eq (hLoop.reset_k k).reset
    rw [hCoreEq] at hmatch_h
    exact ⟨hwf0, hmem0, hRstEq.symm ▸ hrst', hHaltEq.symm ▸ hRstEq.symm ▸ hvrun',
      hHaltEq.symm ▸ hmatch_h⟩
  refine ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, core64_verilog_parse, h0,
    { sensor_k := hLoop.sensor_k
      wf_k := fun k => (hStep k).1
      mem_k := fun k => (hStep k).2.1
      reset_k := fun k => (hStep k).2.2.1
      run_k := fun k => (hStep k).2.2.2.1
      halted_k := fun k => by
        have hm := (hStep k).2.2.2.2
        have h : (vstHalt k).regs "phase" = some ⟨4, (core.run (cycles k) (hwState k)).reg .phase⟩ :=
          hm.1.1 .phase
        rw [h, hLoop.halted_k k]
      motor_k := fun k => by
        have hm := (hStep k).2.2.2.2
        rcases hLoop.motor_k k with hM | hM
        · left
          simp [vCore64ForceA0?, vGpr?_eq_of_matches_core64 hm 10#5, hM, core64ForceA0]
        · right
          simp [vCore64ForceRam?, vReadU64?_eq_of_matches_core64 hm, hM, core64ForceRam]
      plant_k := hLoop.plant_k }, hCyc, hSafe⟩

/-- **Closed-loop safety directly on parsed `Core64Clint.verilog`:**
    Identical closed-loop safety guarantee on parsed `Core64Clint.verilog` for arbitrary per-step
    reset inputs `eRst k` and external `irq_ext` port streams `portExt k`. -/
theorem cartpole_core64Clint_verilog_closed_loop_safe {StateTy ForceTy : Type}
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (model : ClosedLoopModel StateTy ForceTy) (hForge2 : Forge2SafetyContract model)
    (traj : Nat → StateTy) (X : Nat → In4) (U : Nat → Int)
    (vst0 vstRst vstHalt : Nat → VState)
    (eRst : Nat → BitVec 1) (portExt : Nat → Nat → BitVec 1) (cycles : Nat → Nat)
    (hInit : model.Init (traj 0))
    (hLoop : VCore64ClintClosedLoopRun model vm traj X U vst0 vstRst vstHalt eRst portExt cycles) :
    ∀ k,
      model.Safe (traj k) ∧
      InBox certBox (X k) ∧
      vCore64ForceA0? (vstHalt k) = some (cartpoleNet (X k)) ∧
      vCore64ForceRam? (vstHalt k) = some (cartpoleNet (X k)) ∧
      vSent vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k) = some [] ∧
      U k = cartpoleNet (X k) := by
  have hCtrl := cartpole_core64Clint_verilog_supplies_hCtrl hparse X U vst0 vstRst vstHalt
    eRst portExt cycles hLoop.wf_k hLoop.mem_k hLoop.reset_k hLoop.run_k hLoop.halted_k hLoop.motor_k
  have hAll := hForge2 traj X U hInit hLoop.sensor_k hCtrl hLoop.plant_k
  intro k
  obtain ⟨hSafe, hBox⟩ := hAll k
  have hDone := cartpole_core64Clint_verilog_done_of_halted hparse (X k) (certBox_sub_wide (X k) hBox)
    (hLoop.wf_k k) (hLoop.mem_k k) (hLoop.reset_k k) (cycles k) (hLoop.run_k k) (hLoop.halted_k k)
  obtain ⟨vst_d, hvrun, _, _, _, _, _, _, hA0, _, hRam⟩ := hDone.state
  have hEq : vst_d = vstHalt k := Option.some.inj (hvrun.symm.trans (hLoop.run_k k))
  subst hEq
  exact ⟨hSafe, hBox, hA0, hRam, hDone.uart, hCtrl k hBox⟩

/-- **Existence of a `VCore64ClintClosedLoopRun` from any `model.Init` state on parsed
    `Core64Clint.verilog`:** uniformly bounded by `297 ≤ cycles k ≤ 22,275` per step for arbitrary
    per-step reset inputs `eRst` and external `irq_ext` streams `portExt`. -/
theorem cartpole_core64Clint_verilog_closed_loop_exists {StateTy ForceTy : Type}
    (model : ClosedLoopModel StateTy ForceTy) (hForge2 : Forge2SafetyContract model)
    (sensor : StateTy → In4) (hSens : ∀ s, model.Sensor s (sensor s))
    (s0 : StateTy) (hInit : model.Init s0)
    (eRst : Nat → BitVec 1) (portExt : Nat → Nat → BitVec 1) :
    ∃ vm traj X U vst0 vstRst vstHalt cycles,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      traj 0 = s0 ∧
      VCore64ClintClosedLoopRun model vm traj X U vst0 vstRst vstHalt eRst portExt cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, model.Safe (traj k) ∧ InBox certBox (X k)) := by
  obtain ⟨traj, X, U, hwState, cycles, h0, hLoop, hCyc, hSafe⟩ :=
    cartpole_core64Clint_closed_loop_exists model hForge2 sensor hSens s0 hInit
      (fun k => latchedExt (portExt k))
  let vm := moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs
  let vst0 : Nat → VState := fun k => stateToVState PhysProofSoC.Core64Clint.names (hwState k)
  let vstRst : Nat → VState := fun k => (resetVModule vm (clintInputEnv (eRst k)) (vst0 k)).getD (vst0 k)
  let vstHalt : Nat → VState := fun k =>
    (runVModule vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k)).getD (vst0 k)
  have hStep : ∀ k,
      VStateWf vm (vst0 k) ∧
      VCartPoleResetMem (vst0 k) (X k) ∧
      resetVModule vm (clintInputEnv (eRst k)) (vst0 k) = some (vstRst k) ∧
      runVModule vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k) = some (vstHalt k) ∧
      StateMatchesClean PhysProofSoC.Core64Clint.names
        (drive (latchedExt (portExt k) (cycles k))
          (PhysProofSoC.Core64Clint.run (cycles k) (latchedExt (portExt k)) (hwState k)))
        (vstHalt k) := by
    intro k
    have hm0 := stateToVState_matchesClean core64Clint_namesWf (hwState k)
    have hwf0 : VStateWf vm (vst0 k) := vStateWf_of_stateMatchesClean hm0
    have hmem0 : VCartPoleResetMem (vst0 k) (X k) :=
      { rom := vWordsLoaded_of_clint hm0 (hLoop.reset_k k).mem.rom
        code := vWordsLoaded_of_clint hm0 (hLoop.reset_k k).mem.code
        inputs := vArenaInputs_of_clint hm0 (hLoop.reset_k k).mem.inputs }
    obtain ⟨vr, hrst, _, _, hRun⟩ :=
      core64Clint_verilog_reset_run_sent core64Clint_verilog_parse hwf0 (eRst k) (portExt k)
    have hrst' : resetVModule vm (clintInputEnv (eRst k)) (vst0 k) = some vr := hrst
    have hRstEq : vstRst k = vr := by
      show (resetVModule vm (clintInputEnv (eRst k)) (vst0 k)).getD (vst0 k) = vr
      rw [hrst']; rfl
    obtain ⟨vh, hvrun, _, hmatch_h, _⟩ := hRun (cycles k)
    have hvrun' : runVModule vm (cycles k) (fun j => clintInputEnv (portExt k j)) vr = some vh := hvrun
    have hHaltEq : vstHalt k = vh := by
      show (runVModule vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k)).getD (vst0 k) = vh
      rw [hRstEq, hvrun']; rfl
    have hCoreEq :
        coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names (vst0 k)) = hwState k :=
      clint_resetState_vStateToHdl_eq (hLoop.reset_k k).reset
    rw [hCoreEq] at hmatch_h
    exact ⟨hwf0, hmem0, hRstEq.symm ▸ hrst', hHaltEq.symm ▸ hRstEq.symm ▸ hvrun',
      hHaltEq.symm ▸ hmatch_h⟩
  refine ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, core64Clint_verilog_parse, h0,
    { sensor_k := hLoop.sensor_k
      wf_k := fun k => (hStep k).1
      mem_k := fun k => (hStep k).2.1
      reset_k := fun k => (hStep k).2.2.1
      run_k := fun k => (hStep k).2.2.2.1
      halted_k := fun k => by
        have hm := (hStep k).2.2.2.2
        have h : (vstHalt k).regs "phase" =
            some ⟨4, (base (PhysProofSoC.Core64Clint.run (cycles k) (latchedExt (portExt k))
              (hwState k))).reg .phase⟩ :=
          hm.1.1 (.irq (.core .phase))
        rw [h, hLoop.halted_k k]
      motor_k := fun k => by
        have hm := (hStep k).2.2.2.2
        rcases hLoop.motor_k k with hM | hM
        · left
          simp only [vCore64ForceA0?, vGpr?_eq_of_matches_clint hm 10#5, Option.map_some]
          exact congrArg some hM.symm
        · right
          simp only [vCore64ForceRam?, vReadU64?_eq_of_matches_clint hm, Option.map_some]
          exact congrArg some hM.symm
      plant_k := hLoop.plant_k }, hCyc, hSafe⟩

/-- **Non-trivial closed-loop witness on BOTH parsed `Core64.verilog` and parsed
    `Core64Clint.verilog`:** instantiates `witnessModel` at `xInit` (`U k = 101132 ≠ 0`, where any
    different motor output immediately exits `certBox`) on both parsed Verilog modules, with
    `vSent = some []` and `cycles k ∈ [297, 22275]`. -/
theorem cartpole_verilog_closed_loop_nonvacuity
    (eRst : Nat → BitVec 1) (portExt : Nat → Nat → BitVec 1) :
    Forge2SafetyContract witnessModel ∧
    (∃ vm traj X U vst0 vstRst vstHalt cycles,
      parseVerilogModule PhysProofSoC.Core64.verilog = some vm ∧
      traj 0 = xInit ∧
      VCore64ClosedLoopRun witnessModel vm traj X U vst0 vstRst vstHalt cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, InBox certBox (traj k) ∧ U k = 101132 ∧
        vSent vm (cycles k) (fun _ => emptyInputEnv) (vstRst k) = some [])) ∧
    (∃ vm traj X U vst0 vstRst vstHalt cycles,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      traj 0 = xInit ∧
      VCore64ClintClosedLoopRun witnessModel vm traj X U vst0 vstRst vstHalt eRst portExt cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, InBox certBox (traj k) ∧ U k = 101132 ∧
        vSent vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k) = some [])) := by
  obtain ⟨hW, traj0, X0, U0, hw0, cyc0, h0Init, hLoop0, _, hProp0⟩ :=
    cartpole_core64_closed_loop_nonvacuity
  have hNetInit : cartpoleNet xInit = 101132 := by
    have hS0 := cartpole_core64_closed_loop_safe witnessModel hW traj0 X0 U0 hw0 cyc0 h0Init hLoop0 0
    have hX0 : X0 0 = xInit := (hLoop0.sensor_k 0).trans h0Init
    have hU0 : U0 0 = 101132 := (hProp0 0).2
    rw [hX0] at hS0
    exact hS0.2.2.2.2.symm.trans hU0
  refine ⟨hW, ?_, ?_⟩
  · obtain ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, hparse, h0, hLoop, hCyc, _⟩ :=
      cartpole_core64_verilog_closed_loop_exists witnessModel hW id (fun _ => rfl) xInit rfl
    have hAll := cartpole_core64_verilog_closed_loop_safe hparse witnessModel hW
      traj X U vst0 vstRst vstHalt cycles h0 hLoop
    have hStay : ∀ k, traj k = xInit ∧ U k = 101132 := by
      intro k
      induction k with
      | zero =>
        have hX : X 0 = xInit := (hLoop.sensor_k 0).trans h0
        have hU : U 0 = 101132 := by rw [(hAll 0).2.2.2.2.2, hX, hNetInit]
        exact ⟨h0, hU⟩
      | succ k ih =>
        have hNext : traj (k + 1) = xInit := by
          rw [hLoop.plant_k k]
          simp [witnessModel, witnessPlant, ih.1, ih.2]
        have hX : X (k + 1) = xInit := (hLoop.sensor_k (k + 1)).trans hNext
        have hU : U (k + 1) = 101132 := by rw [(hAll (k + 1)).2.2.2.2.2, hX, hNetInit]
        exact ⟨hNext, hU⟩
    exact ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, hparse, h0, hLoop, hCyc,
      fun k => ⟨(hAll k).1, (hStay k).2, (hAll k).2.2.2.2.1⟩⟩
  · obtain ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, hparse, h0, hLoop, hCyc, _⟩ :=
      cartpole_core64Clint_verilog_closed_loop_exists witnessModel hW id (fun _ => rfl) xInit rfl
        eRst portExt
    have hAll := cartpole_core64Clint_verilog_closed_loop_safe hparse witnessModel hW
      traj X U vst0 vstRst vstHalt eRst portExt cycles h0 hLoop
    have hStay : ∀ k, traj k = xInit ∧ U k = 101132 := by
      intro k
      induction k with
      | zero =>
        have hX : X 0 = xInit := (hLoop.sensor_k 0).trans h0
        have hU : U 0 = 101132 := by rw [(hAll 0).2.2.2.2.2, hX, hNetInit]
        exact ⟨h0, hU⟩
      | succ k ih =>
        have hNext : traj (k + 1) = xInit := by
          rw [hLoop.plant_k k]
          simp [witnessModel, witnessPlant, ih.1, ih.2]
        have hX : X (k + 1) = xInit := (hLoop.sensor_k (k + 1)).trans hNext
        have hU : U (k + 1) = 101132 := by rw [(hAll (k + 1)).2.2.2.2.2, hX, hNetInit]
        exact ⟨hNext, hU⟩
    exact ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, hparse, h0, hLoop, hCyc,
      fun k => ⟨(hAll k).1, (hStay k).2, (hAll k).2.2.2.2.1⟩⟩

end PhysProofSystem.CartPoleVerilog
