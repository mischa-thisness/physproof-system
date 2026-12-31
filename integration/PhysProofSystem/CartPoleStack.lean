import PhysProofSystem.CartPoleClosedLoop
import PhysProofSystem.CartPoleCore64

/-!
# PhysProofSystem.CartPoleStack — end-to-end zero-Mathlib closed-loop CartPole safety on `Core64` and `Core64Clint` in an idealised model (processor reset before every step)

In an idealised discrete-time model, resetting the `Core64` or `Core64Clint` processor circuit
before every step — reloading the boot ROM, the 242 committed RV64IM controller words, and the
sensed input into DRAM each time — keeps the cart-pole state below its energy limit and drives it
down to a ~1% floor for all time.

Joins the committed RV64IM processor proofs (`PhysProofSystem.CartPoleStage3` and
`PhysProofSystem.CartPoleCore64`) directly with the zero-Mathlib rational closed-loop safety
certificate (`PhysProofSystem.CartPoleClosedLoop`, copied verbatim from `physproof-forge`
`forge/cic0/lean/CartPoleClosedLoop.lean` at `e220d4b`), discharging
`CartPoleCore64.Forge2SafetyContract` concretely with zero remaining abstract network hypothesis:

*If before every discrete time step the proved `Core64` or `Core64Clint` circuit is reset with the
boot ROM, the 242 committed RV64IM controller words, and the sensed state reloaded into DRAM,
executes under Sv39 virtual memory and locked W^X PMP until halted, and drives the idealised
cart-pole model, then starting anywhere inside the certified Lyapunov ellipsoid `{V ≤ 107374}`, the
idealised model stays inside `{V ≤ 107374}` and `InSafeBoxRat` for all time, is driven down at rate
`31/32` toward the `eps = 1073` (~1%) floor, and keeps the actuator within `±4`.*

Every physical and modelling hypothesis remains explicit and visible in the statements:
1. **Idealised discrete-time plant (`cartpoleStepRat`):** semi-implicit Euler ZOH (`h = 1/32 s`)
   with Q20-quantized constants, cubic `sin θ`, quadratic `cos θ`, constant upright inertia
   denominator, and linear viscous damping; no inter-sample motion, delays, dry/unmodelled
   friction, rail stops, parameter drift, or unmodelled external forces.
2. **Ideal Q20 quantized sensors (`SensorQuantizedRat` + `reset_k`):** `|X_j · 2^-20 - s_j| ≤ 2^-20`
   at every step `k`, reloaded into DRAM arena `0x8000_3000..0x8000_301F` alongside
   `cartpoleBootRom` and the 242 `cartpoleWords` before every step.
3. **Ideal motor (`act` + `motor_k`):** the force `(U k : Rat) / 2^20` applied to `cartpoleStepRat`
   comes directly from register `a0` or arena output `ram[0x8000_3020]` of the halted circuit.
4. **Per-step reset & exact discrete time steps (`reset_k` + `halted_k` + `plant_k`):** before
   every step `k`, the circuit is reset with `mie = 0` (interrupts masked) and program/input
   reloaded in memory, clocked until `Phase.halted` before the next tick (achievable in
   `297 ≤ cycles k ≤ 22275`), and advances the idealised plant synchronously.

What this does not say:
* Real physical cart-pole hardware, continuous inter-sample motion, external EDA simulation, or
  physical silicon chips (Lean 2-state printed-Verilog equivalence is proved separately in
  `PhysProofSystem.CartPoleVerilog` and `PhysProofSystem.CartPoleVerilogStack`; external EDA tools
  are only tested, not proved, and no chip has been made).
-/

namespace PhysProofSystem.CartPoleStack

open PhysProofOS.CartPoleBytecode
open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R M core ramByte)
open PhysProofSoC.Core64Clint (RC)
open PhysProofSystem.CartPoleStage3
open PhysProofSystem.CartPoleCore64
open CartPoleClosedLoop

/-! ### Part 1: Bit-exact parity between `CartPoleClosedLoop` and `PhysProofOS.CartPoleBytecode` -/

theorem cartpoleNet_eq_bytecode (x : PhysProofOS.CartPoleBytecode.In4) :
    CartPoleClosedLoop.cartpoleNet x = PhysProofOS.CartPoleBytecode.cartpoleNet x := rfl

theorem inCertBox_iff_bytecode (x : PhysProofOS.CartPoleBytecode.In4) :
    CartPoleClosedLoop.InBox CartPoleClosedLoop.certBox x ↔
    PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox x := Iff.rfl

theorem xInit_eq_bytecode :
    CartPoleClosedLoop.xInit = PhysProofOS.CartPoleBytecode.xInit := rfl

/-! ### Part 2: Concrete rational CartPole ZOH `ClosedLoopModel` and `Forge2SafetyContract` discharge -/

/-- Concrete idealised discrete-time CartPole ZOH model over `Rat`, matching
    `CartPoleClosedLoop.cartpole_closed_loop_safe_rat` verbatim. -/
def cartpoleRatModel : ClosedLoopModel State4Rat Rat where
  plant  := cartpoleStepRat
  Sensor := SensorQuantizedRat
  act    := fun u => (u : Rat) / (2 ^ 20 : Rat)
  Init   := fun s => cartpoleEnergyRat s ≤ (CARTPOLE_C : Rat)
  Safe   := fun s => cartpoleEnergyRat s ≤ (CARTPOLE_C : Rat) ∧ InSafeBoxRat s

/-- Direct discharge of `CartPoleCore64.Forge2SafetyContract` on `cartpoleRatModel`
    from `CartPoleClosedLoop.cartpole_closed_loop_safe_rat` (zero abstract network hypothesis). -/
theorem cartpoleRatModel_contract : Forge2SafetyContract cartpoleRatModel := by
  intro S X U hInit hSensor hCtrl hPlant
  have hSafe := cartpole_closed_loop_safe_rat S X U hInit hSensor hCtrl hPlant
  intro k
  obtain ⟨hE, _, hBox, hCert, _⟩ := hSafe k
  exact ⟨⟨hE, hBox⟩, hCert⟩

/-! ### Part 3: Concrete End-to-End Closed-Loop Safety on `Core64.core` and `Core64Clint.coreClint` -/

/-- **Concrete closed-loop CartPole safety on `Core64.core` (zero abstract network contract):**
    Starting from any rational state `traj 0` with `cartpoleEnergyRat (traj 0) ≤ 107374`, under
    any `Core64ClosedLoopRun cartpoleRatModel` (ideal Q20 sensors, reset `Core64` loaded with
    `cartpoleBootRom` + 242 `cartpoleWords` + `X k`, clocked until `Phase.halted`, ideal motor
    reading `a0` or `ram[0x8000_3020]`, exact ZOH steps `cartpoleStepRat`), for ALL `k : Nat`:
    1. `cartpoleEnergyRat (traj k) ≤ 107374` (Lyapunov invariance);
    2. `cartpoleEnergyRat (traj k) ≤ 1073 + (31/32)^k · (cartpoleEnergyRat (traj 0) - 1073)`;
    3. `InSafeBoxRat (traj k)` (`|x| ≤ 851/4096`, `|xd| ≤ 1817/2048`, `|th| ≤ 211/1024`, `|thd| ≤ 2691/2048`);
    4. `X k ∈ PhysProofOS.CartPoleBytecode.certBox`;
    5. `core64ForceA0`, `core64ForceRam`, and `U k` all equal `PhysProofOS.CartPoleBytecode.cartpoleNet (X k)`;
    6. both pre-clamp `rawNet (X k)` and clamped `U k` lie in `[-4194304, 4194304]` (`±4`). -/
theorem cartpole_stack_core64_safe
    (traj : Nat → State4Rat) (X : Nat → PhysProofOS.CartPoleBytecode.In4) (U : Nat → Int)
    (hwState : Nat → State R M) (cycles : Nat → Nat)
    (hInit : cartpoleEnergyRat (traj 0) ≤ (CARTPOLE_C : Rat))
    (hLoop : Core64ClosedLoopRun cartpoleRatModel traj X U hwState cycles) :
    ∀ k,
      cartpoleEnergyRat (traj k) ≤ (CARTPOLE_C : Rat) ∧
      cartpoleEnergyRat (traj k) ≤
        (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat (traj 0) - (CARTPOLE_EPS : Rat)) ∧
      InSafeBoxRat (traj k) ∧
      PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox (X k) ∧
      core64ForceA0 (hwState k) (cycles k) = PhysProofOS.CartPoleBytecode.cartpoleNet (X k) ∧
      core64ForceRam (hwState k) (cycles k) = PhysProofOS.CartPoleBytecode.cartpoleNet (X k) ∧
      U k = PhysProofOS.CartPoleBytecode.cartpoleNet (X k) ∧
      -CartPoleClosedLoop.U_CLAMP ≤ rawNet (X k) ∧ rawNet (X k) ≤ CartPoleClosedLoop.U_CLAMP ∧
      -CartPoleClosedLoop.U_CLAMP ≤ U k ∧ U k ≤ CartPoleClosedLoop.U_CLAMP := by
  have hCtrl := cartpole_core64_supplies_hCtrl X U hwState cycles
    hLoop.reset_k hLoop.halted_k hLoop.motor_k
  have hSafe := cartpole_closed_loop_safe_rat traj X U hInit hLoop.sensor_k hCtrl hLoop.plant_k
  intro k
  obtain ⟨hE, hDec, hBox, hCert, hUk, hRawLo, hRawHi, hULo, hUHi⟩ := hSafe k
  have hDone := cartpole_core64_done_of_halted (X k) (certBox_sub_wide (X k) hCert)
    (hwState k) (hLoop.reset_k k) (cycles k) (hLoop.halted_k k)
  exact ⟨hE, hDec, hBox, hCert, hDone.a0Int, hDone.ramInt, hUk, hRawLo, hRawHi, hULo, hUHi⟩

/-- **Concrete closed-loop CartPole safety on `Core64Clint.coreClint` (zero abstract network contract):**
    Identical all-time guarantee under arbitrary external interrupt streams `ext k : Nat → BitVec 1`
    (interrupts masked via `mie = 0`), composing directly with `core64Clint_verilog_sound`. -/
theorem cartpole_stack_core64Clint_safe
    (traj : Nat → State4Rat) (X : Nat → PhysProofOS.CartPoleBytecode.In4) (U : Nat → Int)
    (hwState : Nat → State RC M) (ext : Nat → Nat → BitVec 1) (cycles : Nat → Nat)
    (hInit : cartpoleEnergyRat (traj 0) ≤ (CARTPOLE_C : Rat))
    (hLoop : Core64ClintClosedLoopRun cartpoleRatModel traj X U hwState ext cycles) :
    ∀ k,
      cartpoleEnergyRat (traj k) ≤ (CARTPOLE_C : Rat) ∧
      cartpoleEnergyRat (traj k) ≤
        (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat (traj 0) - (CARTPOLE_EPS : Rat)) ∧
      InSafeBoxRat (traj k) ∧
      PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox (X k) ∧
      core64ClintForceA0 (hwState k) (ext k) (cycles k) = PhysProofOS.CartPoleBytecode.cartpoleNet (X k) ∧
      core64ClintForceRam (hwState k) (ext k) (cycles k) = PhysProofOS.CartPoleBytecode.cartpoleNet (X k) ∧
      U k = PhysProofOS.CartPoleBytecode.cartpoleNet (X k) ∧
      -CartPoleClosedLoop.U_CLAMP ≤ rawNet (X k) ∧ rawNet (X k) ≤ CartPoleClosedLoop.U_CLAMP ∧
      -CartPoleClosedLoop.U_CLAMP ≤ U k ∧ U k ≤ CartPoleClosedLoop.U_CLAMP := by
  have hCtrl := cartpole_core64Clint_supplies_hCtrl X U hwState ext cycles
    hLoop.reset_k hLoop.halted_k hLoop.motor_k
  have hSafe := cartpole_closed_loop_safe_rat traj X U hInit hLoop.sensor_k hCtrl hLoop.plant_k
  intro k
  obtain ⟨hE, hDec, hBox, hCert, hUk, hRawLo, hRawHi, hULo, hUHi⟩ := hSafe k
  have hDone := cartpole_core64Clint_done_of_halted (X k) (certBox_sub_wide (X k) hCert)
    (hwState k) (hLoop.reset_k k) (ext k) (cycles k) (hLoop.halted_k k)
  exact ⟨hE, hDec, hBox, hCert, hDone.a0Int, hDone.ramInt, hUk, hRawLo, hRawHi, hULo, hUHi⟩

/-- **Existence of a concrete `Core64.core` closed-loop run from any `s0 ∈ {V ≤ 107374}`:**
    Uniformly bounded by `297 ≤ cycles k ≤ 22275` cycles per step, staying in `{V ≤ 107374}` and
    `InSafeBoxRat` with Lyapunov decay `31/32` for all `k`. -/
theorem cartpole_stack_core64_exists (s0 : State4Rat)
    (hInit : cartpoleEnergyRat s0 ≤ (CARTPOLE_C : Rat)) :
    ∃ traj X U hwState cycles,
      traj 0 = s0 ∧
      Core64ClosedLoopRun cartpoleRatModel traj X U hwState cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k,
        cartpoleEnergyRat (traj k) ≤ (CARTPOLE_C : Rat) ∧
        cartpoleEnergyRat (traj k) ≤
          (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat s0 - (CARTPOLE_EPS : Rat)) ∧
        InSafeBoxRat (traj k) ∧
        PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox (X k)) := by
  let sens : State4Rat → PhysProofOS.CartPoleBytecode.In4 :=
    fun s => Classical.choose (exists_sensorQuantized_rat s)
  have hSens : ∀ s, cartpoleRatModel.Sensor s (sens s) :=
    fun s => Classical.choose_spec (exists_sensorQuantized_rat s)
  obtain ⟨traj, X, U, hwState, cycles, h0, hLoop, hCyc, _⟩ :=
    cartpole_core64_closed_loop_exists cartpoleRatModel cartpoleRatModel_contract sens hSens s0 hInit
  have hInit' : cartpoleEnergyRat (traj 0) ≤ (CARTPOLE_C : Rat) := by rw [h0]; exact hInit
  have hAll := cartpole_stack_core64_safe traj X U hwState cycles hInit' hLoop
  refine ⟨traj, X, U, hwState, cycles, h0, hLoop, hCyc, fun k => ?_⟩
  obtain ⟨hE, hDec, hBox, hCert, _⟩ := hAll k
  rw [h0] at hDec
  exact ⟨hE, hDec, hBox, hCert⟩

/-- **Existence of a concrete `Core64Clint.coreClint` closed-loop run from any `s0 ∈ {V ≤ 107374}`:**
    Holds for arbitrary external interrupt streams `ext`, with `297 ≤ cycles k ≤ 22275`. -/
theorem cartpole_stack_core64Clint_exists (s0 : State4Rat)
    (hInit : cartpoleEnergyRat s0 ≤ (CARTPOLE_C : Rat))
    (ext : Nat → Nat → BitVec 1) :
    ∃ traj X U hwState cycles,
      traj 0 = s0 ∧
      Core64ClintClosedLoopRun cartpoleRatModel traj X U hwState ext cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k,
        cartpoleEnergyRat (traj k) ≤ (CARTPOLE_C : Rat) ∧
        cartpoleEnergyRat (traj k) ≤
          (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat s0 - (CARTPOLE_EPS : Rat)) ∧
        InSafeBoxRat (traj k) ∧
        PhysProofOS.CartPoleBytecode.InBox PhysProofOS.CartPoleBytecode.certBox (X k)) := by
  let sens : State4Rat → PhysProofOS.CartPoleBytecode.In4 :=
    fun s => Classical.choose (exists_sensorQuantized_rat s)
  have hSens : ∀ s, cartpoleRatModel.Sensor s (sens s) :=
    fun s => Classical.choose_spec (exists_sensorQuantized_rat s)
  obtain ⟨traj, X, U, hwState, cycles, h0, hLoop, hCyc, _⟩ :=
    cartpole_core64Clint_closed_loop_exists cartpoleRatModel cartpoleRatModel_contract sens hSens s0 hInit ext
  have hInit' : cartpoleEnergyRat (traj 0) ≤ (CARTPOLE_C : Rat) := by rw [h0]; exact hInit
  have hAll := cartpole_stack_core64Clint_safe traj X U hwState ext cycles hInit' hLoop
  refine ⟨traj, X, U, hwState, cycles, h0, hLoop, hCyc, fun k => ?_⟩
  obtain ⟨hE, hDec, hBox, hCert, _⟩ := hAll k
  rw [h0] at hDec
  exact ⟨hE, hDec, hBox, hCert⟩

/-! ### Part 4: Concrete Non-Trivial Flight Witness and Dual Negative Controls -/

/-- **End-to-end non-trivial CartPole flight witness on `Core64.core` and `Core64Clint.coreClint`:**
    Instantiates the exact `flightTrajRat` trajectory (starting at `flightState0Rat = xInit · 2^-20`,
    initial force `U 0 = 101132 ≠ 0`) on BOTH `Core64.core` and `Core64Clint.coreClint` (for any
    external interrupt stream `ext`), with uniform cycle bound `297 ≤ cycles k ≤ 22275`, staying
    in `{V ≤ 107374}` and `InSafeBoxRat` for all `k`. -/
theorem cartpole_stack_flight_witness (ext : Nat → Nat → BitVec 1) :
    let X : Nat → PhysProofOS.CartPoleBytecode.In4 := fun k => floorSensorRat (flightTrajRat k)
    let U : Nat → Int := fun k => PhysProofOS.CartPoleBytecode.cartpoleNet (X k)
    U 0 = 101132 ∧
    (∃ hwState cycles,
      Core64ClosedLoopRun cartpoleRatModel flightTrajRat X U hwState cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, cartpoleEnergyRat (flightTrajRat k) ≤ (CARTPOLE_C : Rat) ∧ InSafeBoxRat (flightTrajRat k))) ∧
    (∃ hwStateC cyclesC,
      Core64ClintClosedLoopRun cartpoleRatModel flightTrajRat X U hwStateC ext cyclesC ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cyclesC k ∧ cyclesC k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, cartpoleEnergyRat (flightTrajRat k) ≤ (CARTPOLE_C : Rat) ∧ InSafeBoxRat (flightTrajRat k))) := by
  intro X U
  obtain ⟨h0, hS, hu0, _⟩ := cartpole_flight_witness_rat
  have hSafe := cartpole_closed_loop_safe_rat flightTrajRat X U h0 hS (fun _ _ => rfl) (fun _ => rfl)
  have hEx1 : ∀ k, ∃ (s : State R M) (c : Nat),
      Core64CartPoleReset s (X k) ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      Core64CartPoleDone s c (X k) := by
    intro k
    obtain ⟨⟨s, hR, _, _⟩, _, _⟩ := cartpole_core_reset_exists (X k) (fun _ => 0#8) (fun _ => 0#64)
    obtain ⟨c, hcLo, hcHi, _, hAfter⟩ :=
      cartpole_core64_from_reset (X k) (certBox_sub_wide (X k) (hSafe k).2.2.2.1) s hR
    exact ⟨s, c, hR, hcLo, hcHi, hAfter c (Nat.le_refl c)⟩
  let hw1 : Nat → State R M := fun k => Classical.choose (hEx1 k)
  let cyc1 : Nat → Nat := fun k => Classical.choose (Classical.choose_spec (hEx1 k))
  have hSp1 (k : Nat) := Classical.choose_spec (Classical.choose_spec (hEx1 k))
  have hEx2 : ∀ k, ∃ (s : State RC M) (c : Nat),
      Core64ClintCartPoleReset s (X k) ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      Core64ClintCartPoleDone s (ext k) c (X k) := by
    intro k
    obtain ⟨_, ⟨s, hR, _, _⟩, _⟩ := cartpole_core_reset_exists (X k) (fun _ => 0#8) (fun _ => 0#64)
    obtain ⟨c, hcLo, hcHi, _, hAfter⟩ :=
      cartpole_core64Clint_from_reset (X k) (certBox_sub_wide (X k) (hSafe k).2.2.2.1) s hR (ext k)
    exact ⟨s, c, hR, hcLo, hcHi, hAfter c (Nat.le_refl c)⟩
  let hw2 : Nat → State RC M := fun k => Classical.choose (hEx2 k)
  let cyc2 : Nat → Nat := fun k => Classical.choose (Classical.choose_spec (hEx2 k))
  have hSp2 (k : Nat) := Classical.choose_spec (Classical.choose_spec (hEx2 k))
  refine ⟨hu0,
    ⟨hw1, cyc1,
      { sensor_k := hS
        reset_k  := fun k => (hSp1 k).1
        halted_k := fun k => (hSp1 k).2.2.2.halted
        motor_k  := fun k => Or.inl (hSp1 k).2.2.2.a0Int.symm
        plant_k  := fun _ => rfl },
      fun k => ⟨(hSp1 k).2.1, (hSp1 k).2.2.1⟩,
      fun k => ⟨(hSafe k).1, (hSafe k).2.2.1⟩⟩,
    ⟨hw2, cyc2,
      { sensor_k := hS
        reset_k  := fun k => (hSp2 k).1
        halted_k := fun k => (hSp2 k).2.2.2.halted
        motor_k  := fun k => Or.inl (hSp2 k).2.2.2.a0Int.symm
        plant_k  := fun _ => rfl },
      fun k => ⟨(hSp2 k).2.1, (hSp2 k).2.2.1⟩,
      fun k => ⟨(hSafe k).1, (hSafe k).2.2.1⟩⟩⟩

/-- **Dual negative controls (plant dynamics + RV64IM payload integrity):**
    1. Under passive `u = 0`, `tiltStateRat = (0, 0, 7/128, 0)` starts inside `{V ≤ 107374}`
       and exits `{V ≤ 107374}` in one step (showing passive `u = 0` does not leave `{V ≤ 107374}`
       invariant under `cartpoleStepRat`).
    2. Replacing `cartpoleWords` by the 1-byte-mutated payload `mutantWords` on `Core64.core` at
       `xInit` halts within `[297, 22275]` cycles with `a0 = ram[0x8000_3020] = 101051 ≠ 101132`. -/
theorem cartpole_stack_negative_controls (s : State R M)
    (hReset : ∀ {w} (r : R w), s.reg r = core.init r)
    (hRom : WordsLoaded (ramByte s) CARTPOLE_ROM_PA cartpoleBootRom)
    (hMut : WordsLoaded (ramByte s) CARTPOLE_CODE_PA mutantCodeWords)
    (hIn : ArenaInputs (ramByte s) CARTPOLE_ARENA_PA PhysProofOS.CartPoleBytecode.xInit) :
    (cartpoleEnergyRat tiltStateRat ≤ (CARTPOLE_C : Rat) ∧
     (CARTPOLE_C : Rat) < cartpoleEnergyRat (cartpoleStepRat tiltStateRat 0)) ∧
    (∃ c, CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      ∀ d, c ≤ d →
        (core.run d s).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        core64ForceA0 s d = 101051 ∧
        core64ForceRam s d = 101051 ∧
        core64ForceA0 s d ≠ PhysProofOS.CartPoleBytecode.cartpoleNet PhysProofOS.CartPoleBytecode.xInit ∧
        core64ForceRam s d ≠ PhysProofOS.CartPoleBytecode.cartpoleNet PhysProofOS.CartPoleBytecode.xInit) :=
  ⟨cartpole_passive_u0_escapes_rat, cartpole_core64_mutant_refuted s hReset hRom hMut hIn⟩

end PhysProofSystem.CartPoleStack
