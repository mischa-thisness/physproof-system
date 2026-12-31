import PhysProofSystem.CartPoleStack
import PhysProofSystem.CartPoleVerilog

/-!
# PhysProofSystem.CartPoleVerilogStack — end-to-end zero-Mathlib closed-loop CartPole safety on parsed `Core64.verilog` and `Core64Clint.verilog` in an idealised model (processor reset before every step)

In an idealised discrete-time model, resetting the parsed `Core64.verilog` or `Core64Clint.verilog`
processor before every step — reloading the boot ROM, the 242 committed RV64IM controller words,
and the sensed input into memory each time — keeps the cart-pole state below its energy limit and
drives it down to a ~1% floor for all time under Lean's 2-state Verilog simulation.

Completes the full zero-Mathlib STACK chain in an idealised model — from the discrete-time rational
cart-pole equations of motion (`cartpoleStepRat`) and Lyapunov certificate
(`CartPoleClosedLoop.cartpole_closed_loop_safe_rat`, copied verbatim from `physproof-forge`
`forge/cic0/lean/CartPoleClosedLoop.lean` at `e220d4b`), through the 242 committed RV64IM
controller words (`CartPoleBytecode.cartpoleWords`) and Sv39 + locked W^X PMP execution
(`CartPoleStage3`, `CartPoleCore64`, `CartPoleStack`), all the way to the parsed emitted
Verilog-2005 strings `Core64.verilog` and `Core64Clint.verilog` (`VerilogBridge`,
`CartPoleVerilog`), with zero remaining abstract network contract and zero `Hdl.State` in the
public theorem statements:

* **Concrete all-time closed-loop safety on parsed Verilog in an idealised model
  (`cartpole_verilog_stack_core64_safe`, `cartpole_verilog_stack_core64Clint_safe`):** starting
  from any rational state `traj 0` with `cartpoleEnergyRat (traj 0) ≤ 107374`, under any
  `VCore64ClosedLoopRun cartpoleRatModel` (or `VCore64ClintClosedLoopRun cartpoleRatModel` for
  arbitrary per-step reset inputs `eRst k` and external `irq_ext` port streams `portExt k`, where
  the processor is reset before every step with the program and input reloaded into memory), for
  ALL `k : Nat`:
  1. `cartpoleEnergyRat (traj k) ≤ 107374` (Lyapunov invariance);
  2. `cartpoleEnergyRat (traj k) ≤ 1073 + (31/32)^k · (cartpoleEnergyRat (traj 0) - 1073)`;
  3. `InSafeBoxRat (traj k)` (`|x| ≤ 851/4096`, `|xd| ≤ 1817/2048`, `|th| ≤ 211/1024`, `|thd| ≤ 2691/2048`);
  4. `X k ∈ PhysProofOS.CartPoleBytecode.certBox`;
  5. halted `vCore64ForceA0? (vstHalt k) = some (cartpoleNet (X k))`,
     `vCore64ForceRam? (vstHalt k) = some (cartpoleNet (X k))`, and `U k = cartpoleNet (X k)`;
  6. direct Verilog-port UART silence `vSent = some []`;
  7. both pre-clamp `rawNet (X k)` and clamped `U k` lie in `[-4194304, 4194304]` (`±4`).
* **Existence from every initial state in `{V ≤ 107374}` (`cartpole_verilog_stack_core64_exists`,
  `cartpole_verilog_stack_core64Clint_exists`):** uniformly bounded by `297 ≤ cycles k ≤ 22275`
  clock cycles per step on both parsed `Core64.verilog` and parsed `Core64Clint.verilog`.
* **Non-trivial flight witness & dual negative controls (`cartpole_verilog_stack_flight_witness`,
  `cartpole_verilog_stack_negative_controls`):** instantiates `flightTrajRat` (`U 0 = 101132 ≠ 0`)
  on both parsed Verilog modules, and pairs passive `u = 0` escape on `tiltStateRat` with 1-byte
  `mutantCodeWords` refutation (`some 101051 ≠ some 101132`) directly on parsed `Core64.verilog`.

**Scope boundary (what is proved vs. only tested / outside Lean):**
* **Proved vs. tested for the printed Verilog:** Lean proves that the emitted strings
  `Core64.verilog` and `Core64Clint.verilog` parse under `parseVerilogModule` and satisfy the
  above theorems under our own 2-state Lean IEEE 1364-2005 subset (`PhysProofSoC.Verilog`:
  definite initial bitvectors, unsigned RHS evaluation, separate reset step `resetVModule`,
  `rst = false` during `runVModule`, permissive parser). Byte-equality with committed
  `silicon/rtl/pp_rv64im*.v` and Verilator/Icarus/Yosys simulation, synthesis, gate-level timing,
  and physical silicon behavior are only tested or external, not proved here.
* **Physical & modelling hypotheses (all explicit in the theorem statements):** idealised ZOH
  discrete-time plant `cartpoleStepRat` (`h = 1/32 s`, cubic `sin θ`, quadratic `cos θ`, constant
  upright inertia denominator, linear viscous damping), ideal Q20 quantized sensors
  (`SensorQuantizedRat`), per-step synchronous `resetVModule` with program and input reloaded into
  memory and masked interrupts (`mie = 0`), completion before each tick (`phase = halted`), ideal
  motor reading halted `a0` or `ram[0x8000_3020]`, and TLB-free core.
-/

namespace PhysProofSystem.CartPoleVerilogStack

open PhysProofOS.CartPoleBytecode
open PhysProofSoC.Verilog
open PhysProofSoC.Core64PrinterSound (emptyInputEnv clintInputEnv)
open PhysProofSystem.CartPoleStage3
open PhysProofSystem.CartPoleCore64
open PhysProofSystem.CartPoleStack
open PhysProofSystem.VerilogBridge
open PhysProofSystem.CartPoleVerilog
open CartPoleClosedLoop

private abbrev vHaltedPhase : BitVec 4 := PhysProofSoC.Core64.Phase.halted

/-! ### Part 1: Concrete All-Time Closed-Loop Safety on Parsed `Core64.verilog` and `Core64Clint.verilog` -/

/-- **Concrete end-to-end closed-loop CartPole safety on parsed `Core64.verilog` (zero abstract
    network contract):** starting from any rational state `traj 0` with
    `cartpoleEnergyRat (traj 0) ≤ 107374`, under any `VCore64ClosedLoopRun cartpoleRatModel` on
    parsed `Core64.verilog`, for ALL `k : Nat`, the cart-pole model stays inside `{V ≤ 107374}`
    and `InSafeBoxRat`, decays at rate `31/32` toward `eps = 1073`, produces exact halted `a0` and
    `ram[0x8000_3020]` equal to `some (cartpoleNet (X k))` with silent Verilog UART ports
    (`vSent = some []`), and keeps both `rawNet (X k)` and `U k` within `±4`. -/
theorem cartpole_verilog_stack_core64_safe
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    (traj : Nat → State4Rat) (X : Nat → PhysProofOS.CartPoleBytecode.In4) (U : Nat → Int)
    (vst0 vstRst vstHalt : Nat → VState) (cycles : Nat → Nat)
    (hInit : cartpoleEnergyRat (traj 0) ≤ (CARTPOLE_C : Rat))
    (hLoop : VCore64ClosedLoopRun cartpoleRatModel vm traj X U vst0 vstRst vstHalt cycles) :
    ∀ k,
      cartpoleEnergyRat (traj k) ≤ (CARTPOLE_C : Rat) ∧
      cartpoleEnergyRat (traj k) ≤
        (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat (traj 0) - (CARTPOLE_EPS : Rat)) ∧
      InSafeBoxRat (traj k) ∧
      PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox (X k) ∧
      vCore64ForceA0? (vstHalt k) = some (PhysProofOS.CartPoleBytecode.cartpoleNet (X k)) ∧
      vCore64ForceRam? (vstHalt k) = some (PhysProofOS.CartPoleBytecode.cartpoleNet (X k)) ∧
      vSent vm (cycles k) (fun _ => emptyInputEnv) (vstRst k) = some [] ∧
      U k = PhysProofOS.CartPoleBytecode.cartpoleNet (X k) ∧
      -CartPoleClosedLoop.U_CLAMP ≤ rawNet (X k) ∧ rawNet (X k) ≤ CartPoleClosedLoop.U_CLAMP ∧
      -CartPoleClosedLoop.U_CLAMP ≤ U k ∧ U k ≤ CartPoleClosedLoop.U_CLAMP := by
  have hCtrl := cartpole_core64_verilog_supplies_hCtrl hparse X U vst0 vstRst vstHalt cycles
    hLoop.wf_k hLoop.mem_k hLoop.reset_k hLoop.run_k hLoop.halted_k hLoop.motor_k
  have hSafe := cartpole_closed_loop_safe_rat traj X U hInit hLoop.sensor_k hCtrl hLoop.plant_k
  intro k
  obtain ⟨hE, hDec, hBox, hCert, hUk, hRawLo, hRawHi, hULo, hUHi⟩ := hSafe k
  have hDone := cartpole_core64_verilog_done_of_halted hparse (X k) (certBox_sub_wide (X k) hCert)
    (hLoop.wf_k k) (hLoop.mem_k k) (hLoop.reset_k k) (cycles k) (hLoop.run_k k) (hLoop.halted_k k)
  obtain ⟨vst_d, hvrun, _, _, _, _, _, _, hA0, _, hRam⟩ := hDone.state
  have hEq : vst_d = vstHalt k := Option.some.inj (hvrun.symm.trans (hLoop.run_k k))
  subst hEq
  exact ⟨hE, hDec, hBox, hCert, hA0, hRam, hDone.uart, hUk, hRawLo, hRawHi, hULo, hUHi⟩

/-- **Concrete end-to-end closed-loop CartPole safety on parsed `Core64Clint.verilog` (zero
    abstract network contract):** identical all-time guarantee under arbitrary per-step reset
    inputs `eRst k` and external `irq_ext` port streams `portExt k` (interrupts masked via
    `mie = 0`). -/
theorem cartpole_verilog_stack_core64Clint_safe
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (traj : Nat → State4Rat) (X : Nat → PhysProofOS.CartPoleBytecode.In4) (U : Nat → Int)
    (vst0 vstRst vstHalt : Nat → VState)
    (eRst : Nat → BitVec 1) (portExt : Nat → Nat → BitVec 1) (cycles : Nat → Nat)
    (hInit : cartpoleEnergyRat (traj 0) ≤ (CARTPOLE_C : Rat))
    (hLoop : VCore64ClintClosedLoopRun cartpoleRatModel vm traj X U vst0 vstRst vstHalt eRst portExt cycles) :
    ∀ k,
      cartpoleEnergyRat (traj k) ≤ (CARTPOLE_C : Rat) ∧
      cartpoleEnergyRat (traj k) ≤
        (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat (traj 0) - (CARTPOLE_EPS : Rat)) ∧
      InSafeBoxRat (traj k) ∧
      PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox (X k) ∧
      vCore64ForceA0? (vstHalt k) = some (PhysProofOS.CartPoleBytecode.cartpoleNet (X k)) ∧
      vCore64ForceRam? (vstHalt k) = some (PhysProofOS.CartPoleBytecode.cartpoleNet (X k)) ∧
      vSent vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k) = some [] ∧
      U k = PhysProofOS.CartPoleBytecode.cartpoleNet (X k) ∧
      -CartPoleClosedLoop.U_CLAMP ≤ rawNet (X k) ∧ rawNet (X k) ≤ CartPoleClosedLoop.U_CLAMP ∧
      -CartPoleClosedLoop.U_CLAMP ≤ U k ∧ U k ≤ CartPoleClosedLoop.U_CLAMP := by
  have hCtrl := cartpole_core64Clint_verilog_supplies_hCtrl hparse X U vst0 vstRst vstHalt
    eRst portExt cycles hLoop.wf_k hLoop.mem_k hLoop.reset_k hLoop.run_k hLoop.halted_k hLoop.motor_k
  have hSafe := cartpole_closed_loop_safe_rat traj X U hInit hLoop.sensor_k hCtrl hLoop.plant_k
  intro k
  obtain ⟨hE, hDec, hBox, hCert, hUk, hRawLo, hRawHi, hULo, hUHi⟩ := hSafe k
  have hDone := cartpole_core64Clint_verilog_done_of_halted hparse (X k) (certBox_sub_wide (X k) hCert)
    (hLoop.wf_k k) (hLoop.mem_k k) (hLoop.reset_k k) (cycles k) (hLoop.run_k k) (hLoop.halted_k k)
  obtain ⟨vst_d, hvrun, _, _, _, _, _, _, hA0, _, hRam⟩ := hDone.state
  have hEq : vst_d = vstHalt k := Option.some.inj (hvrun.symm.trans (hLoop.run_k k))
  subst hEq
  exact ⟨hE, hDec, hBox, hCert, hA0, hRam, hDone.uart, hUk, hRawLo, hRawHi, hULo, hUHi⟩

/-! ### Part 2: Existence from Every Initial State in `{V ≤ 107374}` -/

/-- **Existence of a concrete parsed `Core64.verilog` closed-loop run from any `s0 ∈ {V ≤ 107374}`:**
    uniformly bounded by `297 ≤ cycles k ≤ 22275` clock cycles per step, staying in `{V ≤ 107374}`
    and `InSafeBoxRat` with Lyapunov decay `31/32` and `vSent = some []` for all `k`. -/
theorem cartpole_verilog_stack_core64_exists (s0 : State4Rat)
    (hInit : cartpoleEnergyRat s0 ≤ (CARTPOLE_C : Rat)) :
    ∃ vm traj X U vst0 vstRst vstHalt cycles,
      parseVerilogModule PhysProofSoC.Core64.verilog = some vm ∧
      traj 0 = s0 ∧
      VCore64ClosedLoopRun cartpoleRatModel vm traj X U vst0 vstRst vstHalt cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k,
        cartpoleEnergyRat (traj k) ≤ (CARTPOLE_C : Rat) ∧
        cartpoleEnergyRat (traj k) ≤
          (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat s0 - (CARTPOLE_EPS : Rat)) ∧
        InSafeBoxRat (traj k) ∧
        PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox (X k) ∧
        vSent vm (cycles k) (fun _ => emptyInputEnv) (vstRst k) = some []) := by
  let sens : State4Rat → PhysProofOS.CartPoleBytecode.In4 :=
    fun s => Classical.choose (exists_sensorQuantized_rat s)
  have hSens : ∀ s, cartpoleRatModel.Sensor s (sens s) :=
    fun s => Classical.choose_spec (exists_sensorQuantized_rat s)
  obtain ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, hparse, h0, hLoop, hCyc, _⟩ :=
    cartpole_core64_verilog_closed_loop_exists cartpoleRatModel cartpoleRatModel_contract
      sens hSens s0 hInit
  have hInit' : cartpoleEnergyRat (traj 0) ≤ (CARTPOLE_C : Rat) := by rw [h0]; exact hInit
  have hAll := cartpole_verilog_stack_core64_safe hparse traj X U vst0 vstRst vstHalt cycles hInit' hLoop
  refine ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, hparse, h0, hLoop, hCyc, fun k => ?_⟩
  obtain ⟨hE, hDec, hBox, hCert, _, _, hUart, _⟩ := hAll k
  rw [h0] at hDec
  exact ⟨hE, hDec, hBox, hCert, hUart⟩

/-- **Existence of a concrete parsed `Core64Clint.verilog` closed-loop run from any
    `s0 ∈ {V ≤ 107374}`:** holds for arbitrary per-step reset inputs `eRst` and external `irq_ext`
    port streams `portExt`, with `297 ≤ cycles k ≤ 22275` and `vSent = some []`. -/
theorem cartpole_verilog_stack_core64Clint_exists (s0 : State4Rat)
    (hInit : cartpoleEnergyRat s0 ≤ (CARTPOLE_C : Rat))
    (eRst : Nat → BitVec 1) (portExt : Nat → Nat → BitVec 1) :
    ∃ vm traj X U vst0 vstRst vstHalt cycles,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      traj 0 = s0 ∧
      VCore64ClintClosedLoopRun cartpoleRatModel vm traj X U vst0 vstRst vstHalt eRst portExt cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k,
        cartpoleEnergyRat (traj k) ≤ (CARTPOLE_C : Rat) ∧
        cartpoleEnergyRat (traj k) ≤
          (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat s0 - (CARTPOLE_EPS : Rat)) ∧
        InSafeBoxRat (traj k) ∧
        PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox (X k) ∧
        vSent vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k) = some []) := by
  let sens : State4Rat → PhysProofOS.CartPoleBytecode.In4 :=
    fun s => Classical.choose (exists_sensorQuantized_rat s)
  have hSens : ∀ s, cartpoleRatModel.Sensor s (sens s) :=
    fun s => Classical.choose_spec (exists_sensorQuantized_rat s)
  obtain ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, hparse, h0, hLoop, hCyc, _⟩ :=
    cartpole_core64Clint_verilog_closed_loop_exists cartpoleRatModel cartpoleRatModel_contract
      sens hSens s0 hInit eRst portExt
  have hInit' : cartpoleEnergyRat (traj 0) ≤ (CARTPOLE_C : Rat) := by rw [h0]; exact hInit
  have hAll := cartpole_verilog_stack_core64Clint_safe hparse traj X U vst0 vstRst vstHalt
    eRst portExt cycles hInit' hLoop
  refine ⟨vm, traj, X, U, vst0, vstRst, vstHalt, cycles, hparse, h0, hLoop, hCyc, fun k => ?_⟩
  obtain ⟨hE, hDec, hBox, hCert, _, _, hUart, _⟩ := hAll k
  rw [h0] at hDec
  exact ⟨hE, hDec, hBox, hCert, hUart⟩

/-! ### Part 3: Concrete Non-Trivial Flight Witness and Dual Negative Controls on Parsed Verilog -/

/-- **End-to-end non-trivial CartPole flight witness on BOTH parsed `Core64.verilog` and parsed
    `Core64Clint.verilog`:** instantiates `flightTrajRat` (starting at `flightState0Rat = xInit · 2^-20`,
    initial force `U 0 = 101132 ≠ 0`) on both parsed Verilog modules with `297 ≤ cycles k ≤ 22275`,
    all-time `V ≤ 107374` and `InSafeBoxRat`, and silent Verilog UART ports (`vSent = some []`). -/
theorem cartpole_verilog_stack_flight_witness
    (eRst : Nat → BitVec 1) (portExt : Nat → Nat → BitVec 1) :
    let X : Nat → PhysProofOS.CartPoleBytecode.In4 := fun k => floorSensorRat (flightTrajRat k)
    let U : Nat → Int := fun k => PhysProofOS.CartPoleBytecode.cartpoleNet (X k)
    U 0 = 101132 ∧
    (∃ vm vst0 vstRst vstHalt cycles,
      parseVerilogModule PhysProofSoC.Core64.verilog = some vm ∧
      VCore64ClosedLoopRun cartpoleRatModel vm flightTrajRat X U vst0 vstRst vstHalt cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, cartpoleEnergyRat (flightTrajRat k) ≤ (CARTPOLE_C : Rat) ∧
        InSafeBoxRat (flightTrajRat k) ∧
        vSent vm (cycles k) (fun _ => emptyInputEnv) (vstRst k) = some [])) ∧
    (∃ vm vst0 vstRst vstHalt cycles,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      VCore64ClintClosedLoopRun cartpoleRatModel vm flightTrajRat X U vst0 vstRst vstHalt eRst portExt cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, cartpoleEnergyRat (flightTrajRat k) ≤ (CARTPOLE_C : Rat) ∧
        InSafeBoxRat (flightTrajRat k) ∧
        vSent vm (cycles k) (fun j => clintInputEnv (portExt k j)) (vstRst k) = some [])) := by
  intro X U
  obtain ⟨h0, hS, hu0, _⟩ := cartpole_flight_witness_rat
  have hSafe := cartpole_closed_loop_safe_rat flightTrajRat X U h0 hS (fun _ _ => rfl) (fun _ => rfl)
  obtain ⟨vm1, _, hparse1, _, _, _, _⟩ :=
    (cartpole_verilog_reset_exists (X 0) (fun _ => 0#8) (fun _ => 0#64)).1
  obtain ⟨vm2, _, hparse2, _, _, _, _⟩ :=
    (cartpole_verilog_reset_exists (X 0) (fun _ => 0#8) (fun _ => 0#64)).2.1
  have hEx1 : ∀ k, ∃ (vst0 vstRst vstHalt : VState) (c : Nat),
      VStateWf vm1 vst0 ∧ VCartPoleResetMem vst0 (X k) ∧
      resetVModule vm1 emptyInputEnv vst0 = some vstRst ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      runVModule vm1 c (fun _ => emptyInputEnv) vstRst = some vstHalt ∧
      vstHalt.regs "phase" = some ⟨4, vHaltedPhase⟩ ∧
      vCore64ForceA0? vstHalt = some (U k) ∧
      vSent vm1 c (fun _ => emptyInputEnv) vstRst = some [] := by
    intro k
    obtain ⟨vm1', vst0, hparse1', hwf, hMem, _, _⟩ :=
      (cartpole_verilog_reset_exists (X k) (fun _ => 0#8) (fun _ => 0#64)).1
    have hVmEq : vm1' = vm1 := Option.some.inj (hparse1'.symm.trans hparse1)
    subst hVmEq
    obtain ⟨vstRst, c, hrst, hcLo, hcHi, _, hAfter⟩ :=
      cartpole_core64_verilog_from_reset hparse1 (X k) (certBox_sub_wide (X k) (hSafe k).2.2.2.1) hwf hMem
    have hDone := hAfter c (Nat.le_refl c)
    obtain ⟨vstHalt, hvrun, hPh, _, _, _, _, _, hA0, _, _⟩ := hDone.state
    exact ⟨vst0, vstRst, vstHalt, c, hwf, hMem, hrst, hcLo, hcHi, hvrun, hPh, hA0, hDone.uart⟩
  have hEx2 : ∀ k, ∃ (vst0 vstRst vstHalt : VState) (c : Nat),
      VStateWf vm2 vst0 ∧ VCartPoleResetMem vst0 (X k) ∧
      resetVModule vm2 (clintInputEnv (eRst k)) vst0 = some vstRst ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      runVModule vm2 c (fun j => clintInputEnv (portExt k j)) vstRst = some vstHalt ∧
      vstHalt.regs "phase" = some ⟨4, vHaltedPhase⟩ ∧
      vCore64ForceA0? vstHalt = some (U k) ∧
      vSent vm2 c (fun j => clintInputEnv (portExt k j)) vstRst = some [] := by
    intro k
    obtain ⟨vm2', vst0, hparse2', hwf, hMem, _, _⟩ :=
      (cartpole_verilog_reset_exists (X k) (fun _ => 0#8) (fun _ => 0#64)).2.1
    have hVmEq : vm2' = vm2 := Option.some.inj (hparse2'.symm.trans hparse2)
    subst hVmEq
    obtain ⟨vstRst, c, hrst, hcLo, hcHi, _, hAfter⟩ :=
      cartpole_core64Clint_verilog_from_reset hparse2 (X k) (certBox_sub_wide (X k) (hSafe k).2.2.2.1)
        hwf hMem (eRst k) (portExt k)
    have hDone := hAfter c (Nat.le_refl c)
    obtain ⟨vstHalt, hvrun, hPh, _, _, _, _, _, hA0, _, _⟩ := hDone.state
    exact ⟨vst0, vstRst, vstHalt, c, hwf, hMem, hrst, hcLo, hcHi, hvrun, hPh, hA0, hDone.uart⟩
  let v0_1 : Nat → VState := fun k => Classical.choose (hEx1 k)
  let vr_1 : Nat → VState := fun k => Classical.choose (Classical.choose_spec (hEx1 k))
  let vh_1 : Nat → VState := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hEx1 k)))
  let cyc1 : Nat → Nat := fun k =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx1 k))))
  have hSp1 (k : Nat) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx1 k))))
  let v0_2 : Nat → VState := fun k => Classical.choose (hEx2 k)
  let vr_2 : Nat → VState := fun k => Classical.choose (Classical.choose_spec (hEx2 k))
  let vh_2 : Nat → VState := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hEx2 k)))
  let cyc2 : Nat → Nat := fun k =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx2 k))))
  have hSp2 (k : Nat) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx2 k))))
  refine ⟨hu0,
    ⟨vm1, v0_1, vr_1, vh_1, cyc1, hparse1,
      { sensor_k := hS
        wf_k     := fun k => (hSp1 k).1
        mem_k    := fun k => (hSp1 k).2.1
        reset_k  := fun k => (hSp1 k).2.2.1
        run_k    := fun k => (hSp1 k).2.2.2.2.2.1
        halted_k := fun k => (hSp1 k).2.2.2.2.2.2.1
        motor_k  := fun k => Or.inl (hSp1 k).2.2.2.2.2.2.2.1
        plant_k  := fun _ => rfl },
      fun k => ⟨(hSp1 k).2.2.2.1, (hSp1 k).2.2.2.2.1⟩,
      fun k => ⟨(hSafe k).1, (hSafe k).2.2.1, (hSp1 k).2.2.2.2.2.2.2.2⟩⟩,
    ⟨vm2, v0_2, vr_2, vh_2, cyc2, hparse2,
      { sensor_k := hS
        wf_k     := fun k => (hSp2 k).1
        mem_k    := fun k => (hSp2 k).2.1
        reset_k  := fun k => (hSp2 k).2.2.1
        run_k    := fun k => (hSp2 k).2.2.2.2.2.1
        halted_k := fun k => (hSp2 k).2.2.2.2.2.2.1
        motor_k  := fun k => Or.inl (hSp2 k).2.2.2.2.2.2.2.1
        plant_k  := fun _ => rfl },
      fun k => ⟨(hSp2 k).2.2.2.1, (hSp2 k).2.2.2.2.1⟩,
      fun k => ⟨(hSafe k).1, (hSafe k).2.2.1, (hSp2 k).2.2.2.2.2.2.2.2⟩⟩⟩

/-- **Dual negative controls directly on parsed `Core64.verilog`:**
    1. Under passive `u = 0`, `tiltStateRat = (0, 0, 7/128, 0)` starts inside `{V ≤ 107374}` and
       exits `{V ≤ 107374}` in one step of `cartpoleStepRat`.
    2. Replacing `cartpoleCodeWords` with the 1-byte-mutated `mutantCodeWords` on parsed
       `Core64.verilog` at `xInit` halts within `[297, 22275]` cycles with
       `vCore64ForceA0? = vCore64ForceRam? = some 101051 ≠ some (cartpoleNet xInit)`. -/
theorem cartpole_verilog_stack_negative_controls
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64.verilog = some vm)
    {vst0 : VState} (hwf : VStateWf vm vst0)
    (hRom : VWordsLoaded vst0 CARTPOLE_ROM_PA cartpoleBootRom)
    (hMut : VWordsLoaded vst0 CARTPOLE_CODE_PA mutantCodeWords)
    (hIn : VArenaInputs vst0 CARTPOLE_ARENA_PA PhysProofOS.CartPoleBytecode.xInit) :
    (cartpoleEnergyRat tiltStateRat ≤ (CARTPOLE_C : Rat) ∧
     (CARTPOLE_C : Rat) < cartpoleEnergyRat (cartpoleStepRat tiltStateRat 0)) ∧
    (∃ vst_rst c,
      resetVModule vm emptyInputEnv vst0 = some vst_rst ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      ∀ d, c ≤ d →
        ∃ vst_d,
          runVModule vm d (fun _ => emptyInputEnv) vst_rst = some vst_d ∧
          vst_d.regs "phase" = some ⟨4, vHaltedPhase⟩ ∧
          vCore64ForceA0? vst_d = some 101051 ∧
          vCore64ForceRam? vst_d = some 101051 ∧
          vCore64ForceA0? vst_d ≠ some (PhysProofOS.CartPoleBytecode.cartpoleNet PhysProofOS.CartPoleBytecode.xInit) ∧
          vCore64ForceRam? vst_d ≠ some (PhysProofOS.CartPoleBytecode.cartpoleNet PhysProofOS.CartPoleBytecode.xInit)) :=
  ⟨cartpole_passive_u0_escapes_rat,
   cartpole_core64_verilog_mutant_refuted hparse hwf hRom hMut hIn⟩

end PhysProofSystem.CartPoleVerilogStack
