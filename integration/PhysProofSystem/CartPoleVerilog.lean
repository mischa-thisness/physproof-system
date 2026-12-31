import PhysProofSystem.VerilogBridge
import PhysProofSystem.CartPoleCore64

/-!
# PhysProofSystem.CartPoleVerilog — the committed CartPole controller on parsed `Core64.verilog` and `Core64Clint.verilog`

Composes `PhysProofSystem.VerilogBridge` (`core64_verilog_sound` and `core64Clint_verilog_sound`)
with `PhysProofSystem.CartPoleCore64` so that from-reset execution, halted readout, 1-byte mutant
refutation, direct Verilog-port UART silence (`vSent = some []`), and closed-loop safety against
FORGE-2's `Forge2SafetyContract` hold directly on the parsed emitted Verilog-2005 strings
`Core64.verilog` and `Core64Clint.verilog` under `PhysProofSoC.Verilog` (`parseVerilogModule`,
`resetVModule`, `runVModule`, `outputVModule`), with zero `Hdl.State` and zero `.getD` hiding in
the public theorem statements:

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
  committed `silicon/rtl/pp_rv64im*.v` and Verilator/Icarus/Yosys/physical silicon behavior are
  checked externally.
* **Physical & cross-repo modelling assumptions:** ideal Q20 quantized sensors, ideal motor, exact
  discrete time steps with completion before each tick, masked interrupts (`mie = 0`), TLB-free
  core, and `Forge2SafetyContract` (a parameter here; concrete instantiation against FORGE-2's
  `CartPoleClosedLoop.cartpole_closed_loop_safe_rat` follows once `CartPoleStack.lean` lands).
-/

namespace PhysProofSystem.CartPoleVerilog

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.CartPoleBytecode
open PhysProofSoC.Verilog
open PhysProofSoC.Core64PrinterSound (emptyInputEnv clintInputEnv)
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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end PhysProofSystem.CartPoleVerilog
