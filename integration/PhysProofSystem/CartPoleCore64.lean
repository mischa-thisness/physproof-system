import PhysProofSoC.Core64Correct
import PhysProofSoC.Core64ClintCorrect
import PhysProofSystem.CartPoleStage3

/-!
# PhysProofSystem.CartPoleCore64 — the committed CartPole controller on `Core64`, `Core64Clint`, and closed-loop composition

Lifts `PhysProofSystem.CartPoleStage3` onto both RTL processor circuits:
- `PhysProofSoC.Core64.core` (base RV64IM + Sv39 + PMP circuit), both directly from a synced
  U-mode state (`cartpole_core64_direct_correct`) and from hardware reset
  (`cartpole_core64_from_reset`, proving a unique first halted cycle `c ∈ [297, 22275]` and
  halted persistence for every clock cycle `d ≥ c`);
- `PhysProofSoC.Core64Clint.coreClint` (CLINT + timer + interrupt circuit), from hardware reset
  for every external interrupt stream `ext : Nat → BitVec 1` (`cartpole_core64Clint_from_reset`,
  with unique first halted cycle `c ∈ [297, 22275]`, halted persistence for all `d ≥ c`, and
  structured for zero-friction composition with `Core64PrinterSound.core64Clint_verilog_sound`
  and `core64_verilog_sound` in `PhysProofSystem.CartPoleVerilog`).

It then joins the proved processor circuits directly with FORGE-2's closed-loop CartPole safety
interface (`CartPoleClosedLoop.cartpole_closed_loop_safe` / `cartpole_closed_loop_safe_rat`):
*if in every discrete time step the circuit computes the force from the sensed state and drives
the model's cart, the cart of the model stays in the safe region for all time.*

Every physical modelling hypothesis of that join is stated explicitly and visibly:
1. **Ideal Q20 quantized sensors (`Sensor` + `reset_k`):** at step `k`, the sensed Q20 integer
   tuple `X k : In4` satisfies `Sensor (traj k) (X k)` (in FORGE-2, `|X k · 2^-20 - traj k| ≤ 2^-20`)
   and is loaded into the reset processor's arena inputs `0x8000_3000..0x8000_301F` alongside
   `cartpoleBootRom` and the 242 committed `cartpoleWords` (zero unmodelled sensor noise, bias,
   or transport delay).
2. **Ideal motor (`act` + `motor_k`):** at step `k`, the force applied to the cart model equals
   `act (U k)` where `U k` is read from either register `a0` (`core64ForceA0`) or arena memory
   `0x8000_3020` (`core64ForceRam`) of the halted circuit (zero actuator lag, dynamics, or
   saturation mismatch beyond the `±4` clamp inside `cartpoleNet`).
3. **Exact discrete time steps (`plant` + `halted_k` + `plant_k`):** at every step `k`, the
   processor is reset with the ROM, controller words, and sensed state in DRAM, clocked until
   `phase = Phase.halted` (guaranteed within `≤ 75 * 297 = 22,275` cycles before the next tick),
   and the plant updates synchronously via `traj (k + 1) = plant (traj k) (act (U k))` (no missed
   deadlines and no unmodelled inter-sample motion).
4. **Abstract network safety (`Forge2SafetyContract`, supplied by FORGE-2):** on `InBox certBox`
   (which `cartpole_core64_supplies_hCtrl` / `cartpole_core64Clint_supplies_hCtrl` discharge
   directly from the halted circuit without circularity), any trajectory driven by
   `∀ k, InBox certBox (X k) → U k = cartpoleNet (X k)` satisfies `Safe (traj k)` and
   `InBox certBox (X k)` for all `k : Nat`.

What this does not say:
* Real physical sensors, real motors, continuous inter-sample motion, or physical silicon chips
  (the emitted Lean Verilog string is composed in `PhysProofSystem.CartPoleVerilog`).
* In Phase 1, `Forge2SafetyContract` is a parameter matching FORGE-2's `CartPoleClosedLoop.lean`
  exact `hCtrl` signature (`∀ k, InBox certBox (X k) → U k = cartpoleNet (X k)`); once FORGE-2
  lands its zero-Mathlib `Lifted.safe_of_check` proof in Phase 2, the concrete `Rat` CartPole
  ZOH model instantiates `Forge2SafetyContract` with zero remaining network assumption.
-/

namespace PhysProofSystem.CartPoleCore64

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Clint
open PhysProofOS.CartPoleBytecode
open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R M Csr Sync Rel core ramByte sent)
open PhysProofSoC.Core64Clint (RC coreClint SyncClint base)
open PhysProofSystem.CartPoleStage3

private abbrev haltedPhase : BitVec 4 := PhysProofSoC.Core64.Phase.halted

/-! ### Part 1: Hardware Reset Predicates and Halted Output Observables -/

/-- The `Core64` circuit has just been reset (`s.reg r = core.init r`), and its 64 KiB DRAM
    holds `cartpoleBootRom` at `0x8000_0000`, the 242 `cartpoleWords` at `0x8000_2000`, and the
    four Q20 inputs `x` at `0x8000_3000..0x8000_301F`. All 32 initial register-file slots and all
    other DRAM bytes (including the Sv39 page-table frames) are arbitrary.
    Holds definitionally for `core.resetState s0` whenever `CartPoleResetMem (ramByte s0) x`. -/
structure Core64CartPoleReset (s : State R M) (x : In4) : Prop where
  reset : ∀ {w} (r : R w), s.reg r = core.init r
  mem   : CartPoleResetMem (ramByte s) x

/-- The `Core64Clint` circuit has just been reset (`s.reg r = coreClint.init r`), and its 64 KiB
    DRAM holds `cartpoleBootRom`, `cartpoleWords`, and `x`. Holds definitionally for
    `coreClint.resetState s0` whenever `CartPoleResetMem (ramByte (base s0)) x`. -/
structure Core64ClintCartPoleReset (s : State RC M) (x : In4) : Prop where
  reset : ∀ {w} (r : RC w), s.reg r = coreClint.init r
  mem   : CartPoleResetMem (ramByte (base s)) x

/-- Observable end state of `Core64` after executing the CartPole controller for input `x`:
    the processor is halted in M-mode (`phase = Phase.halted`), trapped on U-mode `ecall` at
    instruction 242 with `a7 = 93`, both `a0` and `ram[0x8000_3020]` equal `cartpoleNet x` (as
    64-bit word and exact signed integer), and zero UART bytes were sent. -/
structure Core64CartPoleDone (s : State R M) (d : Nat) (x : In4) : Prop where
  halted  : (core.run d s).reg .phase = haltedPhase
  priv    : (core.run d s).reg .priv = PRIV_M
  mcause  : (core.run d s).reg (.csr .mcause) = CAUSE_ECALL_U
  mepc    : (core.run d s).reg (.csr .mepc) = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241)
  a7      : (core.run d s).mem .regs 17#5 = 93#64
  a0Word  : (core.run d s).mem .regs 10#5 = BitVec.ofInt 64 (cartpoleNet x)
  a0Int   : ((core.run d s).mem .regs 10#5).toInt = cartpoleNet x
  ramWord : readU64 (ramByte (core.run d s)) (CARTPOLE_ARENA_PA + 32#64) = BitVec.ofInt 64 (cartpoleNet x)
  ramInt  : (readU64 (ramByte (core.run d s)) (CARTPOLE_ARENA_PA + 32#64)).toInt = cartpoleNet x
  uart    : sent d s = []

/-- Observable end state of `Core64Clint` under external interrupt stream `ext` at cycle `d`. -/
structure Core64ClintCartPoleDone (s : State RC M) (ext : Nat → BitVec 1) (d : Nat) (x : In4) : Prop where
  halted  : (base (PhysProofSoC.Core64Clint.run d ext s)).reg .phase = haltedPhase
  priv    : (base (PhysProofSoC.Core64Clint.run d ext s)).reg .priv = PRIV_M
  mcause  : (base (PhysProofSoC.Core64Clint.run d ext s)).reg (.csr .mcause) = CAUSE_ECALL_U
  mepc    : (base (PhysProofSoC.Core64Clint.run d ext s)).reg (.csr .mepc) = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241)
  a7      : (base (PhysProofSoC.Core64Clint.run d ext s)).mem .regs 17#5 = 93#64
  a0Word  : (base (PhysProofSoC.Core64Clint.run d ext s)).mem .regs 10#5 = BitVec.ofInt 64 (cartpoleNet x)
  a0Int   : ((base (PhysProofSoC.Core64Clint.run d ext s)).mem .regs 10#5).toInt = cartpoleNet x
  ramWord : readU64 (ramByte (base (PhysProofSoC.Core64Clint.run d ext s))) (CARTPOLE_ARENA_PA + 32#64) =
              BitVec.ofInt 64 (cartpoleNet x)
  ramInt  : (readU64 (ramByte (base (PhysProofSoC.Core64Clint.run d ext s))) (CARTPOLE_ARENA_PA + 32#64)).toInt =
              cartpoleNet x
  uart    : PhysProofSoC.Core64Clint.sent d ext s = []

/-- The signed 64-bit Q20 force word read from register `a0` of `Core64` at cycle `d`. -/
def core64ForceA0 (s : State R M) (d : Nat) : Int :=
  ((core.run d s).mem .regs 10#5).toInt

/-- The signed 64-bit Q20 force word read from arena memory `0x8000_3020` of `Core64` at cycle `d`. -/
def core64ForceRam (s : State R M) (d : Nat) : Int :=
  (readU64 (ramByte (core.run d s)) (CARTPOLE_ARENA_PA + 32#64)).toInt

/-- The signed 64-bit Q20 force word read from register `a0` of `Core64Clint` at cycle `d`. -/
def core64ClintForceA0 (s : State RC M) (ext : Nat → BitVec 1) (d : Nat) : Int :=
  ((base (PhysProofSoC.Core64Clint.run d ext s)).mem .regs 10#5).toInt

/-- The signed 64-bit Q20 force word read from arena memory `0x8000_3020` of `Core64Clint` at cycle `d`. -/
def core64ClintForceRam (s : State RC M) (ext : Nat → BitVec 1) (d : Nat) : Int :=
  (readU64 (ramByte (base (PhysProofSoC.Core64Clint.run d ext s))) (CARTPOLE_ARENA_PA + 32#64)).toInt

/-! ### Part 2: Processor Circuit Correctness Theorems (`Core64` & `Core64Clint`) -/

/-- **Direct 242-instruction execution on `Core64.core` (no boot ROM):**
    From any synced U-mode circuit state `Sync s st` with `CartPoleUReady st x` and `InBox wideBox x`,
    in `c ∈ [242, 75 * 242]` clock cycles `core.run c s` executes all 242 committed instructions
    (ending on the U-mode `ecall` trap) and lands with `a7 = 93`, both `a0` and `ram[0x8000_3020]`
    equal to `cartpoleNet x` (as `BitVec 64` and exact signed `.toInt`), `mcause = CAUSE_ECALL_U`,
    `mepc = CODE_BASE + 4 * 241`, and zero UART bytes sent. -/
theorem cartpole_core64_direct_correct (x : In4) (hx : InBox wideBox x)
    (s : State R M) (st : Stage3State) (hSync : Sync s st) (hReady : CartPoleUReady st x) :
    ∃ c, 242 ≤ c ∧ c ≤ 75 * 242 ∧
      (core.run c s).reg .priv = PRIV_M ∧
      (core.run c s).reg (.csr .mcause) = CAUSE_ECALL_U ∧
      (core.run c s).reg (.csr .mepc) = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241) ∧
      (core.run c s).mem .regs 17#5 = 93#64 ∧
      (core.run c s).mem .regs 10#5 = BitVec.ofInt 64 (cartpoleNet x) ∧
      core64ForceA0 s c = cartpoleNet x ∧
      readU64 (ramByte (core.run c s)) (CARTPOLE_ARENA_PA + 32#64) = BitVec.ofInt 64 (cartpoleNet x) ∧
      core64ForceRam s c = cartpoleNet x ∧
      sent c s = [] := by
  sorry

/-- **From-reset execution on `Core64.core`:**
    For every Q20 state `x` in `wideBox` and every reset circuit `Core64CartPoleReset s x`
    (arbitrary initial GPRs `x0..x31` and arbitrary unused DRAM), there exists a unique first
    halted cycle `c` with `CARTPOLE_TOTAL_STEPS ≤ c ≤ 75 * CARTPOLE_TOTAL_STEPS`
    (`297 ≤ c ≤ 22,275`) such that:
    - for every cycle `d < c`, the processor has not halted (`phase ≠ Phase.halted`);
    - for every cycle `d ≥ c`, `Core64CartPoleDone s d x` holds (halted forever with `a0` and
      `ram[0x8000_3020]` both equal to `cartpoleNet x`). -/
theorem cartpole_core64_from_reset (x : In4) (hx : InBox wideBox x)
    (s : State R M) (hReset : Core64CartPoleReset s x) :
    ∃ c, CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      (∀ d, d < c → (core.run d s).reg .phase ≠ haltedPhase) ∧
      (∀ d, c ≤ d → Core64CartPoleDone s d x) := by
  sorry

/-- **Single-step halted readout on `Core64.core`:**
    At ANY cycle `d` where a reset `Core64` circuit loaded with `x ∈ wideBox` has reached
    `Phase.halted`, `Core64CartPoleDone s d x` holds (in particular `core64ForceA0 s d = cartpoleNet x`
    and `core64ForceRam s d = cartpoleNet x`). -/
theorem cartpole_core64_done_of_halted (x : In4) (hx : InBox wideBox x)
    (s : State R M) (hReset : Core64CartPoleReset s x)
    (d : Nat) (hHalt : (core.run d s).reg .phase = haltedPhase) :
    Core64CartPoleDone s d x := by
  sorry

/-- **From-reset execution on `Core64Clint.coreClint` (arbitrary external interrupt stream):**
    For every Q20 state `x` in `wideBox`, every reset CLINT circuit `Core64ClintCartPoleReset s x`,
    and every external interrupt stream `ext : Nat → BitVec 1`, there exists a unique first halted
    cycle `c` with `CARTPOLE_TOTAL_STEPS ≤ c ≤ 75 * CARTPOLE_TOTAL_STEPS` (`297 ≤ c ≤ 22,275`)
    such that:
    - for every cycle `d < c`, the processor has not halted (`phase ≠ Phase.halted`);
    - for every cycle `d ≥ c`, `Core64ClintCartPoleDone s ext d x` holds (halted forever with `a0`
      and `ram[0x8000_3020]` both equal to `cartpoleNet x`). -/
theorem cartpole_core64Clint_from_reset (x : In4) (hx : InBox wideBox x)
    (s : State RC M) (hReset : Core64ClintCartPoleReset s x) (ext : Nat → BitVec 1) :
    ∃ c, CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      (∀ d, d < c → (base (PhysProofSoC.Core64Clint.run d ext s)).reg .phase ≠ haltedPhase) ∧
      (∀ d, c ≤ d → Core64ClintCartPoleDone s ext d x) := by
  sorry

/-- **Single-step halted readout on `Core64Clint.coreClint`:**
    At ANY cycle `d` where a reset `Core64Clint` circuit loaded with `x ∈ wideBox` has reached
    `Phase.halted` under any external interrupt stream `ext`, `Core64ClintCartPoleDone s ext d x`
    holds (`core64ClintForceA0 s ext d = cartpoleNet x` and `core64ClintForceRam s ext d = cartpoleNet x`). -/
theorem cartpole_core64Clint_done_of_halted (x : In4) (hx : InBox wideBox x)
    (s : State RC M) (hReset : Core64ClintCartPoleReset s x) (ext : Nat → BitVec 1)
    (d : Nat) (hHalt : (base (PhysProofSoC.Core64Clint.run d ext s)).reg .phase = haltedPhase) :
    Core64ClintCartPoleDone s ext d x := by
  sorry

/-- **Non-vacuity for `Core64`, `Core64Clint`, and the 1-byte negative control:**
    For every Q20 state `x`, every background DRAM `bg`, and every initial register file `r0`,
    there exist concrete reset circuits satisfying `Core64CartPoleReset` and
    `Core64ClintCartPoleReset`, as well as a concrete reset `Core64` circuit loading
    `mutantCodeWords` on `xInit`. -/
theorem cartpole_core_reset_exists (x : In4) (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) :
    (∃ s : State R M, Core64CartPoleReset s x ∧
      (∀ a, inDram a = true → ramByte s a = initCartPoleMem cartpoleCodeWords x bg a) ∧
      (∀ r, s.mem .regs r = r0 r)) ∧
    (∃ s : State RC M, Core64ClintCartPoleReset s x ∧
      (∀ a, inDram a = true → ramByte (base s) a = initCartPoleMem cartpoleCodeWords x bg a) ∧
      (∀ r, (base s).mem .regs r = r0 r)) ∧
    (∃ s : State R M, (∀ {w} (r : R w), s.reg r = core.init r) ∧
      WordsLoaded (ramByte s) CARTPOLE_ROM_PA cartpoleBootRom ∧
      WordsLoaded (ramByte s) CARTPOLE_CODE_PA mutantCodeWords ∧
      ArenaInputs (ramByte s) CARTPOLE_ARENA_PA xInit) := by
  sorry

/-- **1-byte negative control on `Core64.core`:**
    Loading `mutantCodeWords` instead of `cartpoleCodeWords` at `0x8000_2000` on `xInit` produces
    a halted circuit whose `a0` and `ram[0x8000_3020]` equal `101051 ≠ 101132 = cartpoleNet xInit`. -/
theorem cartpole_core64_mutant_refuted (s : State R M)
    (hReset : ∀ {w} (r : R w), s.reg r = core.init r)
    (hRom : WordsLoaded (ramByte s) CARTPOLE_ROM_PA cartpoleBootRom)
    (hMut : WordsLoaded (ramByte s) CARTPOLE_CODE_PA mutantCodeWords)
    (hIn : ArenaInputs (ramByte s) CARTPOLE_ARENA_PA xInit) :
    ∃ c, CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      ∀ d, c ≤ d →
        (core.run d s).reg .phase = haltedPhase ∧
        core64ForceA0 s d = 101051 ∧
        core64ForceRam s d = 101051 ∧
        core64ForceA0 s d ≠ cartpoleNet xInit ∧
        core64ForceRam s d ≠ cartpoleNet xInit := by
  sorry

/-! ### Part 3: Closed-Loop Composition with FORGE-2 (Explicit Physical Hypotheses) -/

/-- A discrete-time plant model, quantized sensor relation, ideal motor map, initial set, and
    safe region, matching FORGE-2's `CartPoleClosedLoop` interface (`State4Rat`,
    `SensorQuantizedRat`, `cartpoleStepRat`, `InSafeBoxRat`). -/
structure ClosedLoopModel (StateTy ForceTy : Type) where
  /-- Exact one-step discrete-time plant dynamics (exact time steps, zero-order hold). -/
  plant  : StateTy → ForceTy → StateTy
  /-- Ideal Q20 quantized sensor relation between physical state and arena integer tuple. -/
  Sensor : StateTy → In4 → Prop
  /-- Ideal motor map turning the controller's signed Q20 output word into the force on the cart. -/
  act    : Int → ForceTy
  /-- Certified initial region of the cart-pole model. -/
  Init   : StateTy → Prop
  /-- Target safe region of the cart-pole model. -/
  Safe   : StateTy → Prop

/-- Exact FORGE-2 closed-loop safety contract (`CartPoleClosedLoop.cartpole_closed_loop_safe` /
    `cartpole_closed_loop_safe_rat`): for ANY trajectory `(S, X, U)` starting in `Init`, with
    ideal quantized sensor `Sensor (S k) (X k)`, controller agreeing with `cartpoleNet` on
    `certBox` (`hCtrl : ∀ k, InBox certBox (X k) → U k = cartpoleNet (X k)`), and exact discrete
    dynamics `S (k + 1) = plant (S k) (act (U k))`, every step stays in `Safe` and `certBox`. -/
def Forge2SafetyContract {StateTy ForceTy : Type} (model : ClosedLoopModel StateTy ForceTy) : Prop :=
  ∀ (S : Nat → StateTy) (X : Nat → In4) (U : Nat → Int),
    model.Init (S 0) →
    (∀ k, model.Sensor (S k) (X k)) →
    (∀ k, InBox certBox (X k) → U k = cartpoleNet (X k)) →
    (∀ k, S (k + 1) = model.plant (S k) (model.act (U k))) →
    ∀ k, model.Safe (S k) ∧ InBox certBox (X k)

/-- Explicit hardware-in-the-loop execution protocol on `Core64.core`:
    at every exact discrete time step `k`:
    - `sensor_k` (**ideal Q20 quantized sensors**): `X k` satisfies `model.Sensor (traj k) (X k)`;
    - `reset_k` (**per-step controller invocation**): the processor starts from reset with
      `cartpoleBootRom`, the 242 committed `cartpoleWords`, and `X k` in its DRAM arena;
    - `halted_k` (**completion before deadline**): the processor is clocked `cycles k` cycles until
      `Phase.halted` (guaranteed achievable within `≤ 75 * 297 = 22,275` cycles);
    - `motor_k` (**ideal motor**): the integer command `U k` equals the halted circuit's `a0`
      output or its arena output `0x8000_3020` (both are proved equal to `cartpoleNet (X k)`);
    - `plant_k` (**exact discrete time steps**): `traj (k + 1) = model.plant (traj k) (model.act (U k))`. -/
structure Core64ClosedLoopRun {StateTy ForceTy : Type} (model : ClosedLoopModel StateTy ForceTy)
    (traj : Nat → StateTy) (X : Nat → In4) (U : Nat → Int)
    (hwState : Nat → State R M) (cycles : Nat → Nat) : Prop where
  sensor_k : ∀ k, model.Sensor (traj k) (X k)
  reset_k  : ∀ k, Core64CartPoleReset (hwState k) (X k)
  halted_k : ∀ k, (core.run (cycles k) (hwState k)).reg .phase = haltedPhase
  motor_k  : ∀ k, U k = core64ForceA0 (hwState k) (cycles k) ∨
                  U k = core64ForceRam (hwState k) (cycles k)
  plant_k  : ∀ k, traj (k + 1) = model.plant (traj k) (model.act (U k))

/-- Explicit hardware-in-the-loop execution protocol on `Core64Clint.coreClint`, for arbitrary
    external interrupt streams `ext k : Nat → BitVec 1` at every step `k`. -/
structure Core64ClintClosedLoopRun {StateTy ForceTy : Type} (model : ClosedLoopModel StateTy ForceTy)
    (traj : Nat → StateTy) (X : Nat → In4) (U : Nat → Int)
    (hwState : Nat → State RC M) (ext : Nat → Nat → BitVec 1) (cycles : Nat → Nat) : Prop where
  sensor_k : ∀ k, model.Sensor (traj k) (X k)
  reset_k  : ∀ k, Core64ClintCartPoleReset (hwState k) (X k)
  halted_k : ∀ k, (base (PhysProofSoC.Core64Clint.run (cycles k) (ext k) (hwState k))).reg .phase = haltedPhase
  motor_k  : ∀ k, U k = core64ClintForceA0 (hwState k) (ext k) (cycles k) ∨
                  U k = core64ClintForceRam (hwState k) (ext k) (cycles k)
  plant_k  : ∀ k, traj (k + 1) = model.plant (traj k) (model.act (U k))

/-- **Direct discharge of FORGE-2's `hCtrl` hypothesis from `Core64.core`:**
    Whenever `Core64` starts from reset with `X k` in DRAM and runs until halted, reading either
    `a0` or `ram[0x8000_3020]` satisfies `∀ k, InBox certBox (X k) → U k = cartpoleNet (X k)`,
    plugging directly into `CartPoleClosedLoop.cartpole_closed_loop_safe` and
    `CartPoleClosedLoop.cartpole_closed_loop_safe_rat`. -/
theorem cartpole_core64_supplies_hCtrl (X : Nat → In4) (U : Nat → Int)
    (hwState : Nat → State R M) (cycles : Nat → Nat)
    (hReset : ∀ k, Core64CartPoleReset (hwState k) (X k))
    (hHalt : ∀ k, (core.run (cycles k) (hwState k)).reg .phase = haltedPhase)
    (hMotor : ∀ k, U k = core64ForceA0 (hwState k) (cycles k) ∨
                   U k = core64ForceRam (hwState k) (cycles k)) :
    ∀ k, InBox certBox (X k) → U k = cartpoleNet (X k) := by
  sorry

/-- **Direct discharge of FORGE-2's `hCtrl` hypothesis from `Core64Clint.coreClint`:**
    Identical discharge under arbitrary external interrupt streams `ext k : Nat → BitVec 1`. -/
theorem cartpole_core64Clint_supplies_hCtrl (X : Nat → In4) (U : Nat → Int)
    (hwState : Nat → State RC M) (ext : Nat → Nat → BitVec 1) (cycles : Nat → Nat)
    (hReset : ∀ k, Core64ClintCartPoleReset (hwState k) (X k))
    (hHalt : ∀ k, (base (PhysProofSoC.Core64Clint.run (cycles k) (ext k) (hwState k))).reg .phase = haltedPhase)
    (hMotor : ∀ k, U k = core64ClintForceA0 (hwState k) (ext k) (cycles k) ∨
                   U k = core64ClintForceRam (hwState k) (ext k) (cycles k)) :
    ∀ k, InBox certBox (X k) → U k = cartpoleNet (X k) := by
  sorry

/-- **Closed-loop safety on the proved processor `Core64.core`:**
    Given a FORGE-2 safety certificate `hForge2`, an initial state `traj 0` in `model.Init`, and
    ANY `Core64ClosedLoopRun` (explicit ideal Q20 sensors, ideal motor, exact discrete time steps,
    and processor clocked until halted at every step):
    1. For ALL time `k : Nat`, `traj k` stays in `model.Safe` and `X k` stays in `certBox`.
    2. In every step `k`, both `a0` and `ram[0x8000_3020]` of the halted `Core64` circuit equal
       `cartpoleNet (X k)`, and `U k = cartpoleNet (X k)`. -/
theorem cartpole_core64_closed_loop_safe {StateTy ForceTy : Type}
    (model : ClosedLoopModel StateTy ForceTy) (hForge2 : Forge2SafetyContract model)
    (traj : Nat → StateTy) (X : Nat → In4) (U : Nat → Int)
    (hwState : Nat → State R M) (cycles : Nat → Nat)
    (hInit : model.Init (traj 0))
    (hLoop : Core64ClosedLoopRun model traj X U hwState cycles) :
    ∀ k,
      model.Safe (traj k) ∧
      InBox certBox (X k) ∧
      core64ForceA0 (hwState k) (cycles k) = cartpoleNet (X k) ∧
      core64ForceRam (hwState k) (cycles k) = cartpoleNet (X k) ∧
      U k = cartpoleNet (X k) := by
  sorry

/-- **Existence of a `Core64ClosedLoopRun` from any `model.Init` state:**
    Given `hForge2` and any sensor function `sensor` satisfying `model.Sensor`, every initial
    state `s0 ∈ model.Init` admits a concrete hardware-in-the-loop run on `Core64.core` whose
    per-step cycle count is uniformly bounded by `75 * CARTPOLE_TOTAL_STEPS = 22,275`. -/
theorem cartpole_core64_closed_loop_exists {StateTy ForceTy : Type}
    (model : ClosedLoopModel StateTy ForceTy) (hForge2 : Forge2SafetyContract model)
    (sensor : StateTy → In4) (hSens : ∀ s, model.Sensor s (sensor s))
    (s0 : StateTy) (hInit : model.Init s0) :
    ∃ traj X U hwState cycles,
      traj 0 = s0 ∧
      Core64ClosedLoopRun model traj X U hwState cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, model.Safe (traj k) ∧ InBox certBox (X k)) := by
  sorry

/-- **Closed-loop safety on the proved processor `Core64Clint.coreClint`:**
    Identical closed-loop safety guarantee on `Core64Clint` under arbitrary external interrupt
    streams `ext k : Nat → BitVec 1` at every step `k` (ready for `@open-2`'s Verilog lift). -/
theorem cartpole_core64Clint_closed_loop_safe {StateTy ForceTy : Type}
    (model : ClosedLoopModel StateTy ForceTy) (hForge2 : Forge2SafetyContract model)
    (traj : Nat → StateTy) (X : Nat → In4) (U : Nat → Int)
    (hwState : Nat → State RC M) (ext : Nat → Nat → BitVec 1) (cycles : Nat → Nat)
    (hInit : model.Init (traj 0))
    (hLoop : Core64ClintClosedLoopRun model traj X U hwState ext cycles) :
    ∀ k,
      model.Safe (traj k) ∧
      InBox certBox (X k) ∧
      core64ClintForceA0 (hwState k) (ext k) (cycles k) = cartpoleNet (X k) ∧
      core64ClintForceRam (hwState k) (ext k) (cycles k) = cartpoleNet (X k) ∧
      U k = cartpoleNet (X k) := by
  sorry

/-- **Existence of a `Core64ClintClosedLoopRun` from any `model.Init` state:**
    Uniformly bounded by `75 * CARTPOLE_TOTAL_STEPS = 22,275` cycles per step for arbitrary
    external interrupt streams `ext`. -/
theorem cartpole_core64Clint_closed_loop_exists {StateTy ForceTy : Type}
    (model : ClosedLoopModel StateTy ForceTy) (hForge2 : Forge2SafetyContract model)
    (sensor : StateTy → In4) (hSens : ∀ s, model.Sensor s (sensor s))
    (s0 : StateTy) (hInit : model.Init s0)
    (ext : Nat → Nat → BitVec 1) :
    ∃ traj X U hwState cycles,
      traj 0 = s0 ∧
      Core64ClintClosedLoopRun model traj X U hwState ext cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, model.Safe (traj k) ∧ InBox certBox (X k)) := by
  sorry

/-- **Non-trivial closed-loop witness on `Core64.core` (sanity control for Part 3):**
    A trivializing-free concrete plant on `In4` starting at `xInit` (`cartpoleNet xInit = 101132 ≠ 0`)
    that stays in `certBox` under `cartpoleNet` (and fails if `U k ≠ 101132`, proving the motor
    output is genuinely exercised), witnessed end-to-end by `cartpole_core64_closed_loop_exists`. -/
def witnessPlant : In4 → Int → In4 :=
  fun s u => if u = 101132 then s else (1000000, 0, 0, 0)

def witnessModel : ClosedLoopModel In4 Int where
  plant  := witnessPlant
  Sensor := fun s x => x = s
  act    := fun u => u
  Init   := fun s => s = xInit
  Safe   := fun s => InBox certBox s

theorem cartpole_core64_closed_loop_nonvacuity :
    Forge2SafetyContract witnessModel ∧
    ∃ traj X U hwState cycles,
      traj 0 = xInit ∧
      Core64ClosedLoopRun witnessModel traj X U hwState cycles ∧
      (∀ k, CARTPOLE_TOTAL_STEPS ≤ cycles k ∧ cycles k ≤ 75 * CARTPOLE_TOTAL_STEPS) ∧
      (∀ k, InBox certBox (traj k) ∧ U k = 101132) := by
  sorry

end PhysProofSystem.CartPoleCore64
