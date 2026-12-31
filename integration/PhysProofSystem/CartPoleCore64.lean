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
* `Forge2SafetyContract` is a parameter matching the zero-Mathlib `CartPoleClosedLoop`
  `hCtrl` signature (`∀ k, InBox certBox (X k) → U k = cartpoleNet (X k)`); instantiating
  `Forge2SafetyContract` with the concrete `Rat` CartPole ZOH certificate eliminates the
  abstract network parameter without modifying the circuit proofs in this module.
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

/-! ### Part 1.5: Circuit Helpers (Private) -/

private theorem readU64_of_mem_eq_dram {m1 m2 : BitVec 64 → BitVec 8} {pa : BitVec 64}
    (hDram : inDramRange pa 8 = true) (hEq : ∀ a, inDram a = true → m1 a = m2 a) :
    readU64 m1 pa = readU64 m2 pa := by
  unfold inDramRange at hDram
  simp only [Bool.and_eq_true] at hDram
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hDram
  unfold readU64
  rw [hEq _ h0, hEq _ h1, hEq _ h2, hEq _ h3, hEq _ h4, hEq _ h5, hEq _ h6, hEq _ h7]

private theorem readU32_of_mem_eq_dram {m1 m2 : BitVec 64 → BitVec 8} {pa : BitVec 64}
    (hDram : inDramRange pa 4 = true) (hEq : ∀ a, inDram a = true → m1 a = m2 a) :
    readU32 m1 pa = readU32 m2 pa := by
  unfold inDramRange at hDram
  simp only [Bool.and_eq_true] at hDram
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hDram
  unfold readU32
  rw [hEq _ h0, hEq _ h1, hEq _ h2, hEq _ h3]

private theorem core64_stays {s : State R M} {st : Stage3State}
    (h : Sync s st) (hh : st.halted = true) (n : Nat) :
    Sync (core.run n s) st ∧ sent n s = [] := by
  induction n generalizing s with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := PhysProofSoC.Core64.stopped_stays (by rw [h.phase, hh]; rfl) h.rel
    obtain ⟨d, e⟩ := ih ⟨b, by rw [hh]; exact a, fun x => (by rw [hh] at x; cases x), h.legal, h.pc⟩
    exact ⟨d, by rw [PhysProofSoC.Core64.sent, c, e]; rfl⟩

private theorem core64_runs_inside (n : Nat) {s : State R M} {st : Stage3State}
    (h : Sync s st) (hNotH : ∀ j, j < n → (runStage3 j st).halted = false) :
    ∃ c, n ≤ c ∧ c ≤ 75 * n ∧
      (∀ d, d < c → (core.run d s).reg .phase ≠ haltedPhase) ∧
      Sync (core.run c s) (runStage3 n st) ∧
      (runStage3 n st).uartTx = st.uartTx ++ sent c s := by
  induction n generalizing s st with
  | zero =>
    exact ⟨0, Nat.le_refl _, Nat.le_refl _, fun d hd => absurd hd (Nat.not_lt_zero d),
      h, (List.append_nil _).symm⟩
  | succ n ih =>
    have hh0 : st.halted = false := hNotH 0 (Nat.succ_pos n)
    obtain ⟨c1, hc1Lo, hc1Hi, hIn, hSync1, hUart1⟩ := PhysProofSoC.Core64.core_step_inside h hh0
    obtain ⟨c2, hc2Lo, hc2Hi, hNotH2, hSync2, hUart2⟩ :=
      ih hSync1 (fun j hj => by simpa [runStage3] using hNotH (j + 1) (Nat.succ_lt_succ hj))
    refine ⟨c1 + c2, by omega, by omega, ?_, by rw [PhysProofSoC.Core64.run_add]; exact hSync2, ?_⟩
    · intro d hd
      by_cases hd0 : d = 0
      · subst hd0; change s.reg .phase ≠ haltedPhase; rw [h.phase, hh0]; decide
      · by_cases hdc1 : d < c1
        · exact (hIn d (by omega) hdc1).phase
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show c1 ≤ d by omega)
          rw [PhysProofSoC.Core64.run_add]
          exact hNotH2 k (by omega)
    · rw [PhysProofSoC.Core64.sent_add, ← List.append_assoc, ← hUart1]; exact hUart2

private theorem clint_halted_stays {s : State RC M} {m : ClintState}
    (h : SyncClint s m) (hh : m.irq.base.halted = true) (hmie : m.irq.mie = 0#64)
    (ext : Nat → BitVec 1) (n : Nat) :
    SyncClint (PhysProofSoC.Core64Clint.run n ext s) m ∧
    PhysProofSoC.Core64Clint.sent n ext s = [] := by
  induction n generalizing s ext with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    have hPend : m.irq.pending (PhysProofSoC.Core64Clint.linesAt ext s 0) = 0#64 := by
      unfold PhysProofISA.Stage3Irq.IrqState.pending; rw [hmie, BitVec.and_zero]
    have hStepEq : PhysProofISA.Stage3Irq.stepIrq (PhysProofSoC.Core64Clint.linesAt ext s 0) m.irq = m.irq := by
      unfold PhysProofISA.Stage3Irq.stepIrq
      rw [ite_eq_left hh, hPend, beq_self_eq_true, ite_eq_left rfl]
    obtain ⟨hIrq1, hSent1⟩ := PhysProofSoC.Core64Irq.irq_halted h.irq (PhysProofSoC.Core64Clint.linesAt ext s) hh
    rw [hStepEq] at hIrq1
    obtain ⟨q1, q2, q3, q4, q5, _⟩ := PhysProofSoC.Core64Clint.quiet_run 1 ext s fun j hj => by
      obtain rfl : j = 0 := by omega
      exact PhysProofSoC.Core64Clint.first_quiet h.irq
    have hSync1 : SyncClint (PhysProofSoC.Core64Clint.run 1 ext s) m :=
      ⟨PhysProofSoC.Core64Clint.Same.sync (fun l => (q1 l).symm) hIrq1,
       q3.trans h.msip, q4.trans h.mtimecmp, q5.trans h.offset⟩
    have hS1 : PhysProofSoC.Core64Clint.sent 1 ext s = [] := q2.trans hSent1
    obtain ⟨hSyncN, hSentN⟩ := ih hSync1 (fun i => ext (1 + i))
    rw [show n + 1 = 1 + n by omega, PhysProofSoC.Core64Clint.run_add 1 n,
        PhysProofSoC.Core64Clint.sent_add 1 n, hS1, List.nil_append]
    exact ⟨hSyncN, hSentN⟩

private theorem clint_step_quiet_inside {s : State RC M} {m : ClintState}
    (h : SyncClint s m) (ext : Nat → BitVec 1)
    (hh : m.irq.base.halted = false) (hmie : m.irq.mie = 0#64)
    (hIrq : PhysProofISA.Stage3Irq.irqAccess m.irq.base = none)
    (hClint : clintAccess m.irq.base = none) :
    ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
      (∀ d, d < c → (base (PhysProofSoC.Core64Clint.run d ext s)).reg .phase ≠ haltedPhase) ∧
      SyncClint (PhysProofSoC.Core64Clint.run c ext s)
        { m with irq := { m.irq with base := stepStage3 m.irq.base } } ∧
      (stepStage3 m.irq.base).uartTx = m.irq.base.uartTx ++ PhysProofSoC.Core64Clint.sent c ext s := by
  have ht : m.irq.taken (PhysProofSoC.Core64Clint.linesAt ext s 0) = none := by
    unfold PhysProofISA.Stage3Irq.IrqState.taken PhysProofISA.Stage3Irq.IrqState.pending
    rw [hmie, BitVec.and_zero]; simp
  obtain ⟨c, c1, c2, hi, hs, hu⟩ := PhysProofSoC.Core64.core_step_inside h.irq.core hh
  have hOrd (j : Nat) (hj : j ≤ c) :=
    PhysProofSoC.Core64Clint.ordinary_run h.irq (PhysProofSoC.Core64Clint.linesAt ext s) hh ht hIrq j
      (fun u u0 u1 => hi u u0 (by omega))
  have hHit (j : Nat) (hj : j < c) :
      PhysProofSoC.Core64.hit (PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run j
        (PhysProofSoC.Core64Clint.linesAt ext s) (PhysProofSoC.Core64Clint.inner s))) = 0#1 := by
    rw [(hOrd j (by omega)).inner]
    exact PhysProofSoC.Core64.no_hit h.irq.core hh hClint hi j hj
  have hQ (j : Nat) (hj : j ≤ c) :=
    PhysProofSoC.Core64Clint.quiet_run j ext s (fun u hu => hHit u (by omega))
  obtain ⟨o1, o2, o3, o4⟩ := hOrd c (Nat.le_refl c)
  obtain ⟨q1, q2, q3, q4, q5, _⟩ := hQ c (Nat.le_refl c)
  have hIrqSync : PhysProofSoC.Core64Irq.SyncIrq
      (PhysProofSoC.Core64Irq.run c (PhysProofSoC.Core64Clint.linesAt ext s) (PhysProofSoC.Core64Clint.inner s))
      { m.irq with base := stepStage3 m.irq.base } :=
    ⟨by rw [o1]; exact hs, o2.trans h.irq.mie, o3.trans h.irq.soft⟩
  refine ⟨c, c1, c2, ?_,
    ⟨PhysProofSoC.Core64Clint.Same.sync (fun l => (q1 l).symm) hIrqSync,
     q3.trans h.msip, q4.trans h.mtimecmp, q5.trans h.offset⟩,
    by rw [q2, o4]; exact hu⟩
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0; change (base s).reg .phase ≠ haltedPhase; rw [h.irq.core.phase, hh]; decide
  · have hb : base (PhysProofSoC.Core64Clint.run d ext s) = core.run d (base s) :=
      (hQ d (by omega)).inner.inner.trans (hOrd d (by omega)).inner
    rw [hb]
    exact (hi d (by omega) hd).phase

private theorem clint_runs_quiet_inside (n : Nat) {s : State RC M} {m : ClintState}
    (h : SyncClint s m) (ext : Nat → BitVec 1) (hmie : m.irq.mie = 0#64)
    (hQuiet : ∀ j, j < n →
      (runStage3 j m.irq.base).halted = false ∧
      PhysProofISA.Stage3Irq.irqAccess (runStage3 j m.irq.base) = none ∧
      clintAccess (runStage3 j m.irq.base) = none) :
    ∃ c, n ≤ c ∧ c ≤ 75 * n ∧
      (∀ d, d < c → (base (PhysProofSoC.Core64Clint.run d ext s)).reg .phase ≠ haltedPhase) ∧
      SyncClint (PhysProofSoC.Core64Clint.run c ext s)
        { m with irq := { m.irq with base := runStage3 n m.irq.base } } ∧
      (runStage3 n m.irq.base).uartTx = m.irq.base.uartTx ++ PhysProofSoC.Core64Clint.sent c ext s := by
  induction n generalizing s m ext with
  | zero =>
    exact ⟨0, Nat.le_refl _, Nat.le_refl _, fun d hd => absurd hd (Nat.not_lt_zero d),
      h, (List.append_nil _).symm⟩
  | succ n ih =>
    obtain ⟨hh0, hIrq0, hCl0⟩ := hQuiet 0 (Nat.succ_pos n)
    obtain ⟨c1, hc1Lo, hc1Hi, hNotH1, hSync1, hUart1⟩ :=
      clint_step_quiet_inside h ext hh0 hmie hIrq0 hCl0
    obtain ⟨c2, hc2Lo, hc2Hi, hNotH2, hSync2, hUart2⟩ :=
      ih hSync1 (fun i => ext (c1 + i)) hmie (fun j hj => by simpa [runStage3] using hQuiet (j + 1) (Nat.succ_lt_succ hj))
    refine ⟨c1 + c2, by omega, by omega, ?_,
      by rw [PhysProofSoC.Core64Clint.run_add]; exact hSync2, ?_⟩
    · intro d hd
      by_cases hdc1 : d < c1
      · exact hNotH1 d hdc1
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show c1 ≤ d by omega)
        rw [PhysProofSoC.Core64Clint.run_add]
        exact hNotH2 k (by omega)
    · rw [PhysProofSoC.Core64Clint.sent_add, ← List.append_assoc, ← hUart1]; exact hUart2

private theorem ramByte_initMem (f : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) :
    let s : State R M := {
      reg := fun r => core.init r
      mem := fun {_ _} m => match m with
        | .regs => r0
        | .bank i => fun row => f (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val))
    }
    ∀ a, inDram a = true → ramByte s a = f a := by
  intro s a ha
  show f _ = f a
  congr 1
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl] at ha
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at ha
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at *
  omega

private theorem resetMem_of_dram_eq {m1 m2 : BitVec 64 → BitVec 8}
    (hEq : ∀ a, inDram a = true → m1 a = m2 a) :
    (WordsLoaded m2 CARTPOLE_ROM_PA cartpoleBootRom → WordsLoaded m1 CARTPOLE_ROM_PA cartpoleBootRom) ∧
    (∀ ws, ws.length = 242 → WordsLoaded m2 CARTPOLE_CODE_PA ws → WordsLoaded m1 CARTPOLE_CODE_PA ws) ∧
    (∀ x, ArenaInputs m2 CARTPOLE_ARENA_PA x → ArenaInputs m1 CARTPOLE_ARENA_PA x) := by
  refine ⟨fun h i hi => ?_, fun ws hLen h i hi => ?_, fun x h => ?_⟩
  · have hRomLen : cartpoleBootRom.length = 55 := by decide
    have hD : inDramRange (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i)) 4 = true := by
      unfold inDramRange
      have hd (k : Nat) (hk : k < 4) : inDram (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) = true := by
        simp only [inDram, DRAM_BASE, RESET_PC, DRAM_SIZE, CARTPOLE_ROM_PA, MROM_BASE,
          Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hd0 := hd 0 (by decide); simp only [BitVec.add_zero] at hd0
      simp only [hd0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide)]; rfl
    rw [readU32_of_mem_eq_dram hD hEq]; exact h i hi
  · have hD : inDramRange (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * i)) 4 = true := by
      unfold inDramRange
      have hd (k : Nat) (hk : k < 4) : inDram (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) = true := by
        simp only [inDram, DRAM_BASE, RESET_PC, DRAM_SIZE, CARTPOLE_CODE_PA, DOMA_CODE_BASE,
          Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hd0 := hd 0 (by decide); simp only [BitVec.add_zero] at hd0
      simp only [hd0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide)]; rfl
    rw [readU32_of_mem_eq_dram hD hEq]; exact h i hi
  · exact ⟨by rw [readU64_of_mem_eq_dram (by decide) hEq]; exact h.1,
           by rw [readU64_of_mem_eq_dram (by decide) hEq]; exact h.2.1,
           by rw [readU64_of_mem_eq_dram (by decide) hEq]; exact h.2.2.1,
           by rw [readU64_of_mem_eq_dram (by decide) hEq]; exact h.2.2.2⟩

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
  obtain ⟨c, hcLo, hcHi, hSyncC, hUartC⟩ := PhysProofSoC.Core64.core_runs 242 hSync
  obtain ⟨_, h242⟩ := cartpole_stage3_direct_correct x hx st hReady
  have hSent : sent c s = [] := by
    have hEq : st.uartTx = st.uartTx ++ sent c s := h242.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hUartC
    exact (List.append_right_eq_self (xs := st.uartTx) (ys := sent c s)).mp hEq.symm
  have hA7 : (core.run c s).mem .regs 17#5 = 93#64 :=
    (hSyncC.rel.regs 17#5 (by decide)).trans h242.2.2.2.2.2.2.1
  have hA0 : (core.run c s).mem .regs 10#5 = BitVec.ofInt 64 (cartpoleNet x) :=
    (hSyncC.rel.regs 10#5 (by decide)).trans h242.2.2.2.2.2.2.2.1
  have hRam : readU64 (ramByte (core.run c s)) (CARTPOLE_ARENA_PA + 32#64) = BitVec.ofInt 64 (cartpoleNet x) := by
    rw [readU64_of_mem_eq_dram (by decide) hSyncC.rel.ram]
    exact h242.2.2.2.2.2.2.2.2.2.1
  refine ⟨c, hcLo, hcHi,
    hSyncC.rel.priv.trans h242.2.1,
    (hSyncC.rel.csr .mcause).trans h242.2.2.1,
    (hSyncC.rel.csr .mepc).trans h242.2.2.2.1,
    hA7, hA0, ?_, hRam, ?_, hSent⟩
  · unfold core64ForceA0; rw [hSyncC.rel.regs 10#5 (by decide)]; exact h242.2.2.2.2.2.2.2.2.1
  · unfold core64ForceRam; rw [readU64_of_mem_eq_dram (by decide) hSyncC.rel.ram]; exact h242.2.2.2.2.2.2.2.2.2.2.1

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
  have hSync0 : Sync s (mkCartPoleResetState (ramByte s) (s.mem .regs)) :=
    PhysProofSoC.Core64.reset_sync hReset.reset
  have hS3 := cartpole_stage3_from_reset x hx (ramByte s) hReset.mem (s.mem .regs)
  obtain ⟨_, hNotH, hAfter⟩ := hS3
  obtain ⟨c, hcLo, hcHi, hBefore, hSyncC, hUartC⟩ := core64_runs_inside CARTPOLE_TOTAL_STEPS hSync0 hNotH
  have hEnd := hAfter CARTPOLE_TOTAL_STEPS (Nat.le_refl _)
  dsimp only at hEnd
  have hSentC : sent c s = [] := by
    have h0 : (mkCartPoleResetState (ramByte s) (s.mem .regs)).uartTx = [] := rfl
    rw [hEnd.2.2.2.2.2.2.2.2.2, h0, List.nil_append] at hUartC
    exact hUartC.symm
  refine ⟨c, hcLo, hcHi, hBefore, fun d hd => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hSyncD, hSentN⟩ := core64_stays hSyncC hEnd.1 n
  rw [← PhysProofSoC.Core64.run_add] at hSyncD
  exact {
    halted  := by rw [hSyncD.phase, hEnd.1]; rfl
    priv    := hSyncD.rel.priv.trans hEnd.2.1
    mcause  := (hSyncD.rel.csr .mcause).trans hEnd.2.2.1
    mepc    := (hSyncD.rel.csr .mepc).trans hEnd.2.2.2.1
    a7      := (hSyncD.rel.regs 17#5 (by decide)).trans hEnd.2.2.2.2.1
    a0Word  := (hSyncD.rel.regs 10#5 (by decide)).trans hEnd.2.2.2.2.2.1
    a0Int   := by rw [hSyncD.rel.regs 10#5 (by decide)]; exact hEnd.2.2.2.2.2.2.1
    ramWord := by rw [readU64_of_mem_eq_dram (by decide) hSyncD.rel.ram]; exact hEnd.2.2.2.2.2.2.2.1
    ramInt  := by rw [readU64_of_mem_eq_dram (by decide) hSyncD.rel.ram]; exact hEnd.2.2.2.2.2.2.2.2.1
    uart    := by rw [PhysProofSoC.Core64.sent_add, hSentC, hSentN]; rfl
  }

/-- **Single-step halted readout on `Core64.core`:**
    At ANY cycle `d` where a reset `Core64` circuit loaded with `x ∈ wideBox` has reached
    `Phase.halted`, `Core64CartPoleDone s d x` holds (in particular `core64ForceA0 s d = cartpoleNet x`
    and `core64ForceRam s d = cartpoleNet x`). -/
theorem cartpole_core64_done_of_halted (x : In4) (hx : InBox wideBox x)
    (s : State R M) (hReset : Core64CartPoleReset s x)
    (d : Nat) (hHalt : (core.run d s).reg .phase = haltedPhase) :
    Core64CartPoleDone s d x := by
  obtain ⟨c, _, _, hBefore, hAfter⟩ := cartpole_core64_from_reset x hx s hReset
  by_cases hdc : d < c
  · exact absurd hHalt (hBefore d hdc)
  · exact hAfter d (by omega)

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
  let m0 : ClintState := { irq := { base := mkCartPoleResetState (ramByte (base s)) ((base s).mem .regs) } }
  have hSync0 : SyncClint s m0 :=
    ⟨⟨PhysProofSoC.Core64.reset_sync (fun r => hReset.reset (.irq (.core r))),
      hReset.reset (.irq .mie), hReset.reset (.irq .soft)⟩,
     hReset.reset .msip, hReset.reset .mtimecmp, hReset.reset .offset⟩
  have hQuiet := cartpole_stage3_from_reset_quiet (ramByte (base s)) hReset.mem.rom hReset.mem.code ((base s).mem .regs)
  have hS3 := cartpole_stage3_from_reset x hx (ramByte (base s)) hReset.mem ((base s).mem .regs)
  obtain ⟨c, hcLo, hcHi, hBefore, hSyncC, hUartC⟩ :=
    clint_runs_quiet_inside CARTPOLE_TOTAL_STEPS hSync0 ext rfl hQuiet
  dsimp only [m0] at hSyncC hUartC
  have hEnd := hS3.2.2 CARTPOLE_TOTAL_STEPS (Nat.le_refl _)
  dsimp only at hEnd
  generalize runStage3 CARTPOLE_TOTAL_STEPS (mkCartPoleResetState (ramByte (base s)) ((base s).mem .regs)) = stEnd at hSyncC hUartC hEnd
  have hSentC : PhysProofSoC.Core64Clint.sent c ext s = [] := by
    have h0 : (mkCartPoleResetState (ramByte (base s)) ((base s).mem .regs)).uartTx = [] := rfl
    rw [h0, List.nil_append] at hUartC
    exact (hEnd.2.2.2.2.2.2.2.2.2.symm.trans hUartC).symm
  refine ⟨c, hcLo, hcHi, hBefore, fun d hd => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hSyncD, hSentN⟩ := clint_halted_stays hSyncC hEnd.1 rfl (fun i => ext (c + i)) n
  rw [← PhysProofSoC.Core64Clint.run_add] at hSyncD
  exact {
    halted  := by rw [hSyncD.irq.core.phase, hEnd.1]; rfl
    priv    := hSyncD.irq.core.rel.priv.trans hEnd.2.1
    mcause  := (hSyncD.irq.core.rel.csr .mcause).trans hEnd.2.2.1
    mepc    := (hSyncD.irq.core.rel.csr .mepc).trans hEnd.2.2.2.1
    a7      := (hSyncD.irq.core.rel.regs 17#5 (by decide)).trans hEnd.2.2.2.2.1
    a0Word  := (hSyncD.irq.core.rel.regs 10#5 (by decide)).trans hEnd.2.2.2.2.2.1
    a0Int   := by rw [hSyncD.irq.core.rel.regs 10#5 (by decide)]; exact hEnd.2.2.2.2.2.2.1
    ramWord := by rw [readU64_of_mem_eq_dram (by decide) hSyncD.irq.core.rel.ram]; exact hEnd.2.2.2.2.2.2.2.1
    ramInt  := by rw [readU64_of_mem_eq_dram (by decide) hSyncD.irq.core.rel.ram]; exact hEnd.2.2.2.2.2.2.2.2.1
    uart    := by rw [PhysProofSoC.Core64Clint.sent_add, hSentC, hSentN]; rfl
  }

/-- **Single-step halted readout on `Core64Clint.coreClint`:**
    At ANY cycle `d` where a reset `Core64Clint` circuit loaded with `x ∈ wideBox` has reached
    `Phase.halted` under any external interrupt stream `ext`, `Core64ClintCartPoleDone s ext d x`
    holds (`core64ClintForceA0 s ext d = cartpoleNet x` and `core64ClintForceRam s ext d = cartpoleNet x`). -/
theorem cartpole_core64Clint_done_of_halted (x : In4) (hx : InBox wideBox x)
    (s : State RC M) (hReset : Core64ClintCartPoleReset s x) (ext : Nat → BitVec 1)
    (d : Nat) (hHalt : (base (PhysProofSoC.Core64Clint.run d ext s)).reg .phase = haltedPhase) :
    Core64ClintCartPoleDone s ext d x := by
  obtain ⟨c, _, _, hBefore, hAfter⟩ := cartpole_core64Clint_from_reset x hx s hReset ext
  by_cases hdc : d < c
  · exact absurd hHalt (hBefore d hdc)
  · exact hAfter d (by omega)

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
  obtain ⟨hGoodMem, hMutMem, _⟩ := cartpole_stage3_nonvacuity bg r0
  let sGood : State R M := {
    reg := fun r => core.init r
    mem := fun {_ _} m => match m with
      | .regs => r0
      | .bank i => fun row => initCartPoleMem cartpoleCodeWords x bg (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val))
  }
  have hRamGood : ∀ a, inDram a = true → ramByte sGood a = initCartPoleMem cartpoleCodeWords x bg a :=
    ramByte_initMem (initCartPoleMem cartpoleCodeWords x bg) r0
  have hLiftGood := resetMem_of_dram_eq hRamGood
  have hGoodReset : Core64CartPoleReset sGood x :=
    ⟨fun _ => rfl, ⟨hLiftGood.1 (hGoodMem x).rom,
      hLiftGood.2.1 cartpoleCodeWords cartpoleCodeWords_length (hGoodMem x).code,
      hLiftGood.2.2 x (hGoodMem x).inputs⟩⟩
  let sClint : State RC M := {
    reg := fun r => coreClint.init r
    mem := fun {_ _} m => match m with
      | .regs => r0
      | .bank i => fun row => initCartPoleMem cartpoleCodeWords x bg (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val))
  }
  have hRamClint : ∀ a, inDram a = true → ramByte (base sClint) a = initCartPoleMem cartpoleCodeWords x bg a :=
    ramByte_initMem (initCartPoleMem cartpoleCodeWords x bg) r0
  have hLiftClint := resetMem_of_dram_eq hRamClint
  have hClintReset : Core64ClintCartPoleReset sClint x :=
    ⟨fun _ => rfl, ⟨hLiftClint.1 (hGoodMem x).rom,
      hLiftClint.2.1 cartpoleCodeWords cartpoleCodeWords_length (hGoodMem x).code,
      hLiftClint.2.2 x (hGoodMem x).inputs⟩⟩
  let sMut : State R M := {
    reg := fun r => core.init r
    mem := fun {_ _} m => match m with
      | .regs => r0
      | .bank i => fun row => initCartPoleMem mutantCodeWords xInit bg (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val))
  }
  have hRamMut : ∀ a, inDram a = true → ramByte sMut a = initCartPoleMem mutantCodeWords xInit bg a :=
    ramByte_initMem (initCartPoleMem mutantCodeWords xInit bg) r0
  have hLiftMut := resetMem_of_dram_eq hRamMut
  exact ⟨⟨sGood, hGoodReset, hRamGood, fun _ => rfl⟩,
    ⟨sClint, hClintReset, hRamClint, fun _ => rfl⟩,
    ⟨sMut, fun _ => rfl, hLiftMut.1 hMutMem.1, hLiftMut.2.1 mutantCodeWords mutantCodeWords_length hMutMem.2.1, hLiftMut.2.2 xInit hMutMem.2.2⟩⟩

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
  have hSync0 : Sync s (mkCartPoleResetState (ramByte s) (s.mem .regs)) :=
    PhysProofSoC.Core64.reset_sync hReset
  have hM3 := cartpole_stage3_mutant_refuted (ramByte s) hRom hMut hIn (s.mem .regs)
  obtain ⟨hNotH, hAfter⟩ := hM3
  obtain ⟨c, hcLo, hcHi, _, hSyncC, _⟩ := core64_runs_inside CARTPOLE_TOTAL_STEPS hSync0 hNotH
  have hEnd := hAfter CARTPOLE_TOTAL_STEPS (Nat.le_refl _)
  dsimp only at hEnd
  refine ⟨c, hcLo, hcHi, fun d hd => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hSyncD, _⟩ := core64_stays hSyncC hEnd.1 n
  rw [← PhysProofSoC.Core64.run_add] at hSyncD
  have hA0 : core64ForceA0 s (c + n) = 101051 := by
    unfold core64ForceA0; rw [hSyncD.rel.regs 10#5 (by decide)]; exact hEnd.2.1
  have hRam : core64ForceRam s (c + n) = 101051 := by
    unfold core64ForceRam; rw [readU64_of_mem_eq_dram (by decide) hSyncD.rel.ram]; exact hEnd.2.2.1
  exact ⟨by rw [hSyncD.phase, hEnd.1]; rfl, hA0, hRam,
    by rw [hA0, net_xInit]; decide, by rw [hRam, net_xInit]; decide⟩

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
  intro k hCert
  have hDone := cartpole_core64_done_of_halted (X k) (certBox_sub_wide (X k) hCert)
    (hwState k) (hReset k) (cycles k) (hHalt k)
  rcases hMotor k with hA0 | hRam
  · exact hA0.trans hDone.a0Int
  · exact hRam.trans hDone.ramInt

/-- **Direct discharge of FORGE-2's `hCtrl` hypothesis from `Core64Clint.coreClint`:**
    Identical discharge under arbitrary external interrupt streams `ext k : Nat → BitVec 1`. -/
theorem cartpole_core64Clint_supplies_hCtrl (X : Nat → In4) (U : Nat → Int)
    (hwState : Nat → State RC M) (ext : Nat → Nat → BitVec 1) (cycles : Nat → Nat)
    (hReset : ∀ k, Core64ClintCartPoleReset (hwState k) (X k))
    (hHalt : ∀ k, (base (PhysProofSoC.Core64Clint.run (cycles k) (ext k) (hwState k))).reg .phase = haltedPhase)
    (hMotor : ∀ k, U k = core64ClintForceA0 (hwState k) (ext k) (cycles k) ∨
                   U k = core64ClintForceRam (hwState k) (ext k) (cycles k)) :
    ∀ k, InBox certBox (X k) → U k = cartpoleNet (X k) := by
  intro k hCert
  have hDone := cartpole_core64Clint_done_of_halted (X k) (certBox_sub_wide (X k) hCert)
    (hwState k) (hReset k) (ext k) (cycles k) (hHalt k)
  rcases hMotor k with hA0 | hRam
  · exact hA0.trans hDone.a0Int
  · exact hRam.trans hDone.ramInt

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
  have hCtrl := cartpole_core64_supplies_hCtrl X U hwState cycles hLoop.reset_k hLoop.halted_k hLoop.motor_k
  have hSafe := hForge2 traj X U hInit hLoop.sensor_k hCtrl hLoop.plant_k
  intro k
  obtain ⟨hSk, hBk⟩ := hSafe k
  have hDone := cartpole_core64_done_of_halted (X k) (certBox_sub_wide (X k) hBk)
    (hwState k) (hLoop.reset_k k) (cycles k) (hLoop.halted_k k)
  exact ⟨hSk, hBk, hDone.a0Int, hDone.ramInt, hCtrl k hBk⟩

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
  let traj : Nat → StateTy := Nat.rec s0 (fun _ st => model.plant st (model.act (cartpoleNet (sensor st))))
  let X : Nat → In4 := fun k => sensor (traj k)
  let U : Nat → Int := fun k => cartpoleNet (X k)
  have hSafe : ∀ k, model.Safe (traj k) ∧ InBox certBox (X k) :=
    hForge2 traj X U hInit (fun k => hSens (traj k)) (fun _ _ => rfl) (fun _ => rfl)
  have hEx : ∀ k, ∃ (s : State R M) (c : Nat),
      Core64CartPoleReset s (X k) ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      Core64CartPoleDone s c (X k) := by
    intro k
    obtain ⟨⟨s, hR, _, _⟩, _, _⟩ := cartpole_core_reset_exists (X k) (fun _ => 0#8) (fun _ => 0#64)
    obtain ⟨c, hcLo, hcHi, _, hAfter⟩ := cartpole_core64_from_reset (X k) (certBox_sub_wide (X k) (hSafe k).2) s hR
    exact ⟨s, c, hR, hcLo, hcHi, hAfter c (Nat.le_refl c)⟩
  let hwState : Nat → State R M := fun k => Classical.choose (hEx k)
  let cycles : Nat → Nat := fun k => Classical.choose (Classical.choose_spec (hEx k))
  have hSpec (k : Nat) := Classical.choose_spec (Classical.choose_spec (hEx k))
  refine ⟨traj, X, U, hwState, cycles, rfl,
    { sensor_k := fun k => hSens (traj k)
      reset_k  := fun k => (hSpec k).1
      halted_k := fun k => (hSpec k).2.2.2.halted
      motor_k  := fun k => Or.inl (hSpec k).2.2.2.a0Int.symm
      plant_k  := fun _ => rfl },
    fun k => ⟨(hSpec k).2.1, (hSpec k).2.2.1⟩, hSafe⟩

/-- **Closed-loop safety on the proved processor `Core64Clint.coreClint`:**
    Identical closed-loop safety guarantee on `Core64Clint` under arbitrary external interrupt
    streams `ext k : Nat → BitVec 1` at every step `k` (composing directly with
    `Core64PrinterSound.core64Clint_verilog_sound`). -/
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
  have hCtrl := cartpole_core64Clint_supplies_hCtrl X U hwState ext cycles hLoop.reset_k hLoop.halted_k hLoop.motor_k
  have hSafe := hForge2 traj X U hInit hLoop.sensor_k hCtrl hLoop.plant_k
  intro k
  obtain ⟨hSk, hBk⟩ := hSafe k
  have hDone := cartpole_core64Clint_done_of_halted (X k) (certBox_sub_wide (X k) hBk)
    (hwState k) (hLoop.reset_k k) (ext k) (cycles k) (hLoop.halted_k k)
  exact ⟨hSk, hBk, hDone.a0Int, hDone.ramInt, hCtrl k hBk⟩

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
  let traj : Nat → StateTy := Nat.rec s0 (fun _ st => model.plant st (model.act (cartpoleNet (sensor st))))
  let X : Nat → In4 := fun k => sensor (traj k)
  let U : Nat → Int := fun k => cartpoleNet (X k)
  have hSafe : ∀ k, model.Safe (traj k) ∧ InBox certBox (X k) :=
    hForge2 traj X U hInit (fun k => hSens (traj k)) (fun _ _ => rfl) (fun _ => rfl)
  have hEx : ∀ k, ∃ (s : State RC M) (c : Nat),
      Core64ClintCartPoleReset s (X k) ∧
      CARTPOLE_TOTAL_STEPS ≤ c ∧ c ≤ 75 * CARTPOLE_TOTAL_STEPS ∧
      Core64ClintCartPoleDone s (ext k) c (X k) := by
    intro k
    obtain ⟨_, ⟨s, hR, _, _⟩, _⟩ := cartpole_core_reset_exists (X k) (fun _ => 0#8) (fun _ => 0#64)
    obtain ⟨c, hcLo, hcHi, _, hAfter⟩ := cartpole_core64Clint_from_reset (X k) (certBox_sub_wide (X k) (hSafe k).2) s hR (ext k)
    exact ⟨s, c, hR, hcLo, hcHi, hAfter c (Nat.le_refl c)⟩
  let hwState : Nat → State RC M := fun k => Classical.choose (hEx k)
  let cycles : Nat → Nat := fun k => Classical.choose (Classical.choose_spec (hEx k))
  have hSpec (k : Nat) := Classical.choose_spec (Classical.choose_spec (hEx k))
  refine ⟨traj, X, U, hwState, cycles, rfl,
    { sensor_k := fun k => hSens (traj k)
      reset_k  := fun k => (hSpec k).1
      halted_k := fun k => (hSpec k).2.2.2.halted
      motor_k  := fun k => Or.inl (hSpec k).2.2.2.a0Int.symm
      plant_k  := fun _ => rfl },
    fun k => ⟨(hSpec k).2.1, (hSpec k).2.2.1⟩, hSafe⟩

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
  have hxInitCert : InBox certBox xInit := by simp only [InBox, certBox, xInit]; decide
  have hF2 : Forge2SafetyContract witnessModel := by
    intro S X U hInit hSens hCtrl hPlant
    have hEq : ∀ k, S k = xInit ∧ X k = xInit ∧ InBox certBox (X k) := by
      intro k
      induction k with
      | zero =>
        have hS0 : S 0 = xInit := hInit
        have hX0 : X 0 = xInit := (hSens 0).trans hS0
        exact ⟨hS0, hX0, by rw [hX0]; exact hxInitCert⟩
      | succ k ih =>
        have hUk : U k = 101132 := by rw [hCtrl k ih.2.2, ih.2.1, net_xInit]
        have hSk1 : S (k + 1) = xInit := by
          rw [hPlant k]; change witnessPlant (S k) (U k) = xInit
          unfold witnessPlant; rw [hUk, ite_eq_left rfl, ih.1]
        have hXk1 : X (k + 1) = xInit := (hSens (k + 1)).trans hSk1
        exact ⟨hSk1, hXk1, by rw [hXk1]; exact hxInitCert⟩
    intro k
    exact ⟨by rw [(hEq k).1]; exact hxInitCert, (hEq k).2.2⟩
  obtain ⟨traj, X, U, hwState, cycles, h0, hLoop, hCyc, _⟩ :=
    cartpole_core64_closed_loop_exists witnessModel hF2 id (fun _ => rfl) xInit rfl
  have hSafeAll := cartpole_core64_closed_loop_safe witnessModel hF2 traj X U hwState cycles h0 hLoop
  have hTrajEq : ∀ k, traj k = xInit := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hXk : X k = xInit := (hLoop.sensor_k k).trans ih
      have hUk : U k = 101132 := by rw [(hSafeAll k).2.2.2.2, hXk, net_xInit]
      rw [hLoop.plant_k k]; change witnessPlant (traj k) (U k) = xInit
      unfold witnessPlant; rw [hUk, ite_eq_left rfl, ih]
  refine ⟨hF2, traj, X, U, hwState, cycles, h0, hLoop, hCyc, fun k => ?_⟩
  have hXk : X k = xInit := (hLoop.sensor_k k).trans (hTrajEq k)
  exact ⟨(hSafeAll k).1, by rw [(hSafeAll k).2.2.2.2, hXk, net_xInit]⟩

end PhysProofSystem.CartPoleCore64
