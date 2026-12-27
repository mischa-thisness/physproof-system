import PhysProofSoC.Core64Clint
import PhysProofSoC.Core64ClintAccess
import PhysProofSoC.Core64IrqCorrect

/-!
# PhysProofSoC.Core64ClintCorrect — the processor with a programmable timer runs programs as the model does

`core64_clint_correct` is the main result: after a reset, for every content of the memory, all values of the external line in every
cycle and every number of steps, the circuit `coreClint` goes through the states of `PhysProofISA.Stage3Clint.runClint`. The model
gets the external line and the number of clock cycles since the reset, both as they are at the beginning of each step.

The proof reuses the ones for `coreIrq` and `core`. In a cycle in which no load or store reaches the timer, the part of the state
that belongs to `coreIrq` does what `coreIrq` does (`quiet_step`), with the lines that the circuit computes. The only new case is the
cycle in which an instruction accesses the timer (`device_step`).

What this does not say is what `PhysProofSoC.Core64IrqCorrect` does not say either, except that the timer and the software
interrupt are now part of the circuit. The external line is still an input. The time in cycles that a step takes is bounded, but not
given, so the theorem does not say in which step the timer interrupt comes.
-/

namespace PhysProofSoC.Core64Clint

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M Csr Sync Rel ramByte hit atWord atDword DataWord Placed Inside csrOf)
open PhysProofSoC.Core64Irq (RI WI coreIrq SyncIrq Ordinary)
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint

variable {s : State RC M} {m : ClintState}

/-! ### The parts of the circuit -/

abbrev valc {w : Nat} (s : State RC M) (x : WC w) : BitVec w := coreClint.settle s x

theorem valc_eq {w : Nat} (x : WC w) : valc s x = (wire x).eval s (coreClint.settle s) := coreClint.settle_eq coreClint_acyclic s x

/-- The part of the state that belongs to `core`. -/
abbrev base (s : State RC M) : State R M := Core64Irq.inner (inner s)

theorem settle_base {w : Nat} (x : W w) : coreClint.settle s (.irq (.core x)) = Core64.val (base s) x :=
  (settle_irq s _).trans (Core64Irq.settle_core _ x)

theorem atMsip_eq : valc s .atMsip = atWord (base s) := by
  rw [valc_eq]; unfold atWord; rw [← settle_base, ← settle_base]; rfl
theorem atCmp_eq : valc s .atCmp = atDword (base s) MTIMECMP_ADDR := by
  rw [valc_eq]; unfold atDword; rw [← settle_base, ← settle_base, ← settle_base]; rfl
theorem atTime_eq : valc s .atTime = atDword (base s) MTIME_ADDR := by
  rw [valc_eq]; unfold atDword; rw [← settle_base, ← settle_base, ← settle_base]; rfl

theorem dev_eq : valc s .dev = hit (base s) := by
  unfold hit
  rw [← atMsip_eq, ← atCmp_eq, ← atTime_eq, ← settle_base, ← settle_base, ← settle_base, ← settle_base, valc_eq]; rfl

theorem put_eq : valc s .put = hit (base s) &&& Core64.val (base s) .isStore := by
  rw [← dev_eq, ← settle_base, valc_eq]; rfl

theorem stateI_ext {a b : State RI M} (h1 : ∀ {w} (r : RI w), a.reg r = b.reg r)
    (h2 : ∀ {x d} (k : M x d) (i : BitVec x), a.mem k i = b.mem k i) : a = b := by
  cases a; cases b
  congr
  · funext w r; exact h1 r
  · funext x d k i; exact h2 k i

/-- The states of `coreIrq` are equal but for the lines. -/
def Same (a b : State RI M) : Prop := ∀ l, Core64Irq.drive l a = Core64Irq.drive l b

theorem Same.sync {a b : State RI M} {i : IrqState} (e : Same a b) (h : SyncIrq a i) : SyncIrq b i := by
  have h' : SyncIrq (Core64Irq.drive 0#3 a) i := ⟨h.core, h.mie, h.soft⟩
  rw [e 0#3] at h'
  exact ⟨h'.core, h'.mie, h'.soft⟩

theorem Same.inner {a b : State RI M} (e : Same a b) : Core64Irq.inner a = Core64Irq.inner b := by
  have := congrArg Core64Irq.inner (e 0#3)
  exact this

theorem Same.trans {a b c : State RI M} (e : Same a b) (e' : Same b c) : Same a c := fun l => (e l).trans (e' l)

theorem Same.run {a b : State RI M} (e : Same a b) (c : Nat) (lines : Nat → BitVec 3) :
    Same (Core64Irq.run c lines a) (Core64Irq.run c lines b) := by
  cases c with
  | zero => exact e
  | succ c => intro l; rw [Core64Irq.run, e (lines 0)]; rfl

theorem Same.sent {a b : State RI M} (e : Same a b) (c : Nat) (lines : Nat → BitVec 3) :
    Core64Irq.sent c lines a = Core64Irq.sent c lines b := by
  cases c with
  | zero => rfl
  | succ c => rw [Core64Irq.sent, Core64Irq.sent, e (lines 0), e.inner]

theorem inner_drive (l : BitVec 1) (s : State RC M) : inner (drive l s) = Core64Irq.drive (valc (drive l s) .lines) (inner s) := by
  apply stateI_ext
  · intro w r; cases r <;> rfl
  · intro x d k i; rfl

/-! ### One cycle without an access to the timer -/

/-- The part that belongs to `coreIrq` does what `coreIrq` does. -/
theorem quiet_step (h : hit (base s) = 0#1) : Same (inner (coreClint.step s)) (coreIrq.step (inner s)) := by
  have hd : coreClint.settle s .dev = 0#1 := dev_eq.trans h
  intro l
  apply stateI_ext
  · intro w r
    cases r
    case lines => rfl
    case core r =>
      cases r
      case phase =>
        change (if coreClint.settle s .dev = 1#1 then _ else (lift (Core64Irq.next (.core .phase))).eval s _) = _
        rw [Core64Irq.mux_off hd]; exact lift_eq s _
      case pc =>
        change (if coreClint.settle s .dev = 1#1 then _ else (lift (Core64Irq.next (.core .pc))).eval s _) = _
        rw [Core64Irq.mux_off hd]; exact lift_eq s _
      all_goals exact lift_eq s _
    all_goals exact lift_eq s _
  · intro x d k i
    cases k
    case regs =>
      change (if (lift (Core64Irq.write .regs).en).eval s (coreClint.settle s) ||| (coreClint.settle s .dev &&& _ &&& _) = 1#1 ∧
        i = (lift (Core64Irq.write .regs).addr).eval s (coreClint.settle s) then
        (if coreClint.settle s .dev = 1#1 then _ else (lift (Core64Irq.write .regs).data).eval s (coreClint.settle s)) else _) = _
      rw [Core64Irq.mux_off hd, hd, BitVec.zero_and, BitVec.zero_and, BitVec.or_zero, lift_eq, lift_eq, lift_eq]; rfl
    case bank j =>
      change (if (lift (Core64Irq.write (.bank j)).en).eval s (coreClint.settle s) = 1#1 ∧
        i = (lift (Core64Irq.write (.bank j)).addr).eval s (coreClint.settle s) then
        (lift (Core64Irq.write (.bank j)).data).eval s (coreClint.settle s) else _) = _
      rw [lift_eq, lift_eq, lift_eq]; rfl

/-- Without a store to them the registers of the timer keep their values. -/
theorem quiet_regs (h : valc s .put = 0#1) : (coreClint.step s).reg .msip = s.reg .msip ∧
    (coreClint.step s).reg .mtimecmp = s.reg .mtimecmp ∧ (coreClint.step s).reg .offset = s.reg .offset := by
  have hp : coreClint.settle s .put = 0#1 := h
  refine ⟨?_, ?_, ?_⟩
  · change (if coreClint.settle s .put &&& _ = 1#1 then _ else s.reg .msip) = _; rw [hp, BitVec.zero_and]; rfl
  · change (if coreClint.settle s .put &&& _ = 1#1 then _ else s.reg .mtimecmp) = _; rw [hp, BitVec.zero_and]; rfl
  · change (if coreClint.settle s .put &&& _ = 1#1 then _ else s.reg .offset) = _; rw [hp, BitVec.zero_and]; rfl

theorem held_step : (coreClint.step s).reg .tickHeld = if Core64.val (base s) .begins = 1#1 then s.reg .tick else s.reg .tickHeld := by
  rw [← settle_base]; rfl

/-! ### Several cycles -/

/-- The bytes sent in the first `n` cycles. -/
def sent : Nat → (Nat → BitVec 1) → State RC M → List (BitVec 8)
  | 0,     _,   _ => []
  | n + 1, ext, s => Core64.tx (base s) ++ sent n (fun i => ext (i + 1)) (coreClint.step (drive (ext 0) s))

/-- The interrupt lines that the circuit computes in cycle `i`. -/
def linesAt (ext : Nat → BitVec 1) (s : State RC M) (i : Nat) : BitVec 3 := valc (drive (ext i) (run i ext s)) .lines

theorem run_add (a b : Nat) (ext : Nat → BitVec 1) (s : State RC M) :
    run (a + b) ext s = run b (fun i => ext (a + i)) (run a ext s) := by
  induction a generalizing ext s with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, run, ih, run]
    congr 1; funext i; congr 1; omega

theorem sent_add (a b : Nat) (ext : Nat → BitVec 1) (s : State RC M) :
    sent (a + b) ext s = sent a ext s ++ sent b (fun i => ext (a + i)) (run a ext s) := by
  induction a generalizing ext s with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, sent, ih, sent, List.append_assoc, run]
    congr 3; funext i; congr 1; omega

/-- What `c` cycles without an access to the timer have done. -/
structure Quiet (c : Nat) (ext : Nat → BitVec 1) (s : State RC M) : Prop where
  inner    : Same (inner (run c ext s)) (Core64Irq.run c (linesAt ext s) (inner s))
  sent     : sent c ext s = Core64Irq.sent c (linesAt ext s) (Core64Clint.inner s)
  msip     : (run c ext s).reg .msip = s.reg .msip
  mtimecmp : (run c ext s).reg .mtimecmp = s.reg .mtimecmp
  offset   : (run c ext s).reg .offset = s.reg .offset
  tick     : (run c ext s).reg .tick = s.reg .tick + BitVec.ofNat 64 c

theorem quiet_run : ∀ (c : Nat) (ext : Nat → BitVec 1) (s : State RC M),
    (∀ j, j < c → hit (Core64Irq.inner (Core64Irq.run j (linesAt ext s) (inner s))) = 0#1) → Quiet c ext s
  | 0, _, _, _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, (BitVec.add_zero _).symm⟩
  | c + 1, ext, s, h => by
    have h0 : hit (base (drive (ext 0) s)) = 0#1 := h 0 (Nat.succ_pos _)
    have q := quiet_step h0
    rw [inner_drive] at q
    obtain ⟨r1, r2, r3⟩ := quiet_regs (s := drive (ext 0) s) (by rw [put_eq, h0, BitVec.zero_and])
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := quiet_run c (fun i => ext (i + 1)) (coreClint.step (drive (ext 0) s)) fun j hj => by
      rw [(q.run j _).inner]
      exact h (j + 1) (by omega)
    refine ⟨o1.trans (q.run c _), ?_, o3.trans r1, o4.trans r2, o5.trans r3, o6.trans ?_⟩
    · change _ ++ Core64Clint.sent c _ _ = _ ++ _
      rw [o2, q.sent c]; rfl
    · change s.reg .tick + 1#64 + _ = _
      rw [BitVec.add_assoc]; congr 1
      rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-! ### Steps of `coreIrq` without an access to the timer -/

variable {i : IrqState} {x : State RI M}

/-- The first `c` cycles of an instruction that takes no interrupt and does not access `mie` or `mip`. -/
theorem ordinary_run (h : SyncIrq x i) (lines : Nat → BitVec 3) (hh : i.base.halted = false) (ht : i.taken (lines 0) = none)
    (ha : irqAccess i.base = none) (c : Nat) (hc : ∀ j, 0 < j → j < c → Inside i.base (Core64.core.run j (Core64Irq.inner x))) :
    Ordinary c lines x := by
  cases c with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ d =>
    obtain ⟨p, _⟩ := h.begins hh
    have h1 : coreIrq.settle (Core64Irq.drive (lines 0) x) .take = 0#1 := by
      have := h.take hh (lines 0); rw [ht] at this; exact this
    have h2 : coreIrq.settle (Core64Irq.drive (lines 0) x) .wake = 0#1 := by
      have := Core64Irq.wake_view (s := Core64Irq.drive (lines 0) x)
      rw [Core64Irq.inner_drive, p] at this; exact this.trans BitVec.zero_and
    have h3 := Core64Irq.access_off (s := Core64Irq.drive (lines 0) x) (by rw [Core64Irq.inner_drive, p]; decide)
    refine .cons h1 h2 h3 (Core64Irq.inside_run ha d _ _ fun j hj => ?_)
    rw [Core64Irq.inner_step h1 h2 h3]
    exact hc (j + 1) (Nat.succ_pos _) (by omega)

theorem ordinary_one (h : SyncIrq x i) (lines : Nat → BitVec 3) (hh : i.base.halted = false) (ht : i.taken (lines 0) = none) :
    Core64Irq.inner (Core64Irq.run 1 lines x) = Core64.core.step (Core64Irq.inner x) := by
  obtain ⟨p, _⟩ := h.begins hh
  refine Core64Irq.inner_step (s := Core64Irq.drive (lines 0) x) ?_ ?_
    (Core64Irq.access_off (s := Core64Irq.drive (lines 0) x) (by rw [Core64Irq.inner_drive, p]; decide))
  · have := h.take hh (lines 0); rw [ht] at this; exact this
  · exact Core64Irq.wake_zero (by change (Core64Irq.inner x).reg .phase ≠ _; rw [p]; decide)

theorem first_quiet (h : SyncIrq x i) : hit (Core64Irq.inner x) = 0#1 := by
  refine Core64.hit_phase ?_
  rw [h.core.phase]; split <;> decide

/-- A step of the model with interrupts that does not access the timer. No cycle of the processor does either. -/
theorem irq_step_quiet (h : SyncIrq x i) (lines : Nat → BitVec 3)
    (hn : i.base.halted = false → i.taken (lines 0) = none → clintAccess i.base = none) : ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
    SyncIrq (Core64Irq.run c lines x) (stepIrq (lines 0) i) ∧
    (stepIrq (lines 0) i).base.uartTx = i.base.uartTx ++ Core64Irq.sent c lines x ∧
    ∀ j, j < c → hit (Core64Irq.inner (Core64Irq.run j lines x)) = 0#1 := by
  have one (j : Nat) (hj : j < 1) : hit (Core64Irq.inner (Core64Irq.run j lines x)) = 0#1 := by
    obtain rfl : j = 0 := by omega
    exact first_quiet h
  cases hh : i.base.halted
  case true =>
    obtain ⟨a, b⟩ := Core64Irq.irq_halted h lines hh
    refine ⟨1, Nat.le_refl _, by decide, a, ?_, one⟩
    rw [b, List.append_nil]
    unfold stepIrq; rw [ite_eq_left hh]; split <;> rfl
  have e : stepIrq (lines 0) i = match i.taken (lines 0) with
    | some code => { i with base := enterIrq i.base code }
    | none => match irqAccess i.base with
      | some a => i.access (lines 0) a
      | none => { i with base := stepStage3 i.base } := by
    unfold stepIrq; rw [hh]; rfl
  rw [e]
  cases ht : i.taken (lines 0) with
  | some c =>
    obtain ⟨a, b⟩ := Core64Irq.irq_taken h lines hh ht
    exact ⟨1, Nat.le_refl _, by decide, a, by rw [b, List.append_nil]; rfl, one⟩
  | none =>
    cases ha : irqAccess i.base with
    | some a =>
      obtain ⟨y, z⟩ := Core64Irq.irq_access_step h lines hh ht ha
      refine ⟨3, by decide, by decide, y, ?_, ?_⟩
      · rw [z, List.append_nil]
        exact Core64.writeReg3_uart _ _ _
      · intro j hj
        obtain ⟨w, hw, cw, hp, _⟩ := Core64Irq.irqAccess_word ha
        obtain ⟨p1, r2, _, _⟩ := Core64Irq.ready_direct h.core hh hp hw
        have i1 : Core64Irq.inner (Core64Irq.run 1 lines x) = Core64.core.step (Core64Irq.inner x) :=
          (ordinary_one h lines hh ht).trans rfl
        by_cases j0 : j < 1
        · exact one j j0
        by_cases j1 : j = 1
        · subst j1; rw [i1]; exact Core64.hit_phase (by rw [p1]; decide)
        obtain rfl : j = 2 := by omega
        have i2 : Core64Irq.inner (Core64Irq.run 2 lines x) = Core64.core.step (Core64.core.step (Core64Irq.inner x)) := by
          rw [← i1] at p1 ⊢
          obtain ⟨b1, e1, _⟩ := Core64.phase_decode p1
          exact Core64Irq.inner_step (s := Core64Irq.drive (lines 1) (Core64Irq.run 1 lines x))
            (Core64Irq.take_zero (by rw [Core64Irq.inner_drive, Core64.begins_eq, b1, BitVec.zero_and]))
            (Core64Irq.wake_zero (by change (Core64Irq.inner (Core64Irq.run 1 lines x)).reg .phase ≠ _; rw [p1]; decide))
            (Core64Irq.access_zero e1)
        rw [i2]
        refine Core64.hit_kind ?_ ?_
        · rw [Core64.val_eq]; change BitVec.ofBool (Core64.val _ .op == 0b0000011#7) &&& _ = _
          rw [show Core64.val _ .op = _ from Core64.op_val, r2.ir, cw.op]; exact BitVec.zero_and
        · rw [Core64.val_eq]; change BitVec.ofBool (Core64.val _ .op == 0b0100011#7) &&& _ = _
          rw [show Core64.val _ .op = _ from Core64.op_val, r2.ir, cw.op]; exact BitVec.zero_and
    | none =>
      obtain ⟨c, c1, c2, hi, hs, hu⟩ := Core64.core_step_inside h.core hh
      obtain ⟨o1, o2, o3, o4⟩ := ordinary_run h lines hh ht ha c hi
      refine ⟨c, c1, c2, ⟨by rw [o1]; exact hs, o2.trans h.mie, o3.trans h.soft⟩, by rw [o4]; exact hu, fun j hj => ?_⟩
      rw [(ordinary_run h lines hh ht ha j fun u u0 u1 => hi u u0 (by omega)).inner]
      exact Core64.no_hit h.core hh (hn hh ht) hi j hj

/-! ### The cycle of an access to the timer -/

/-- The word of a load or store is no access to `mie` or `mip`. -/
theorem no_irqAccess {st : Stage3State} {w : BitVec 32} {a : DataAccess} (hw : fetchWord st = some w)
    (ha : dataAccessOf st (decodeStage3 w) = some a) : irqAccess st = none := by
  unfold irqAccess
  rw [hw]
  dsimp only
  generalize decodeStage3 w = d at ha
  cases d with
  | base b => cases b <;> first | rfl | cases ha
  | _ => first | rfl | cases ha

/-- The address, the size and the wires of the circuit for each register and part. -/
theorem at_table {pa : BitVec 64} {n : BitVec 3} {r : ClintReg} {q : Part} (h : clintAt pa (n.toNat + 1) = some (r, q)) :
    (r = .msip ∧ q = .low ∧ pa = MSIP_ADDR ∧ n = 3#3) ∨
    (r = .mtimecmp ∧ q = .whole ∧ pa = MTIMECMP_ADDR ∧ n = 7#3) ∨ (r = .mtimecmp ∧ q = .low ∧ pa = MTIMECMP_ADDR ∧ n = 3#3) ∨
    (r = .mtimecmp ∧ q = .high ∧ pa = MTIMECMP_ADDR + 4#64 ∧ n = 3#3) ∨
    (r = .mtime ∧ q = .whole ∧ pa = MTIME_ADDR ∧ n = 7#3) ∨ (r = .mtime ∧ q = .low ∧ pa = MTIME_ADDR ∧ n = 3#3) ∨
    (r = .mtime ∧ q = .high ∧ pa = MTIME_ADDR + 4#64 ∧ n = 3#3) := by
  unfold clintAt at h
  split at h
  · next e =>
    obtain rfl : n = 7#3 := by rw [← BitVec.toNat_inj]; exact Nat.succ.inj e
    split at h
    · cases h; simp_all
    split at h
    · cases h; simp_all
    · cases h
  split at h
  · next e =>
    obtain rfl : n = 3#3 := by rw [← BitVec.toNat_inj]; exact Nat.succ.inj e
    split at h
    · cases h; simp_all
    split at h
    · cases h; simp_all
    split at h
    · cases h; simp_all
    split at h
    · cases h; simp_all
    split at h
    · cases h; simp_all
    · cases h
  · cases h

/-- What an instruction sees in the register `r`. -/
def seen (s : State RC M) : ClintReg → BitVec 64
  | .msip     => (s.reg .msip).zeroExtend 64
  | .mtimecmp => s.reg .mtimecmp
  | .mtime    => s.reg .tickHeld + s.reg .offset

theorem at_bits {pa : BitVec 64} {n : BitVec 3} {r : ClintReg} {q : Part} (h : clintAt pa (n.toNat + 1) = some (r, q)) :
    BitVec.ofBool (pa == MSIP_ADDR) &&& BitVec.ofBool (n == 3#3) = BitVec.ofBool (r == .msip) ∧
      BitVec.ofBool (pa.extractLsb' 3 61 == MTIMECMP_ADDR.extractLsb' 3 61) &&&
        (BitVec.ofBool (pa.extractLsb' 0 3 &&& n == 0#3) &&& n.extractLsb' 1 1) = BitVec.ofBool (r == .mtimecmp) ∧
      BitVec.ofBool (pa.extractLsb' 3 61 == MTIME_ADDR.extractLsb' 3 61) &&&
        (BitVec.ofBool (pa.extractLsb' 0 3 &&& n == 0#3) &&& n.extractLsb' 1 1) = BitVec.ofBool (r == .mtime) ∧
      pa.extractLsb' 2 1 = (if q = .high then 1#1 else 0#1) ∧ n.extractLsb' 2 1 = (if q = .whole then 1#1 else 0#1) := by
  rcases at_table h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

theorem old_eq : valc s .old = if valc s .atMsip = 1#1 then (s.reg .msip).zeroExtend 64 else
    if valc s .atCmp = 1#1 then s.reg .mtimecmp else s.reg .tickHeld + s.reg .offset := valc_eq _

theorem word_eq : valc s .word = if (Core64.val (base s) .addr).extractLsb' 2 1 = 1#1 then (valc s .old).extractLsb' 32 32 else
    (valc s .old).extractLsb' 0 32 := by rw [← settle_base]; exact valc_eq _

theorem loaded_eq : valc s .loaded = if (Core64.val (base s) .size).extractLsb' 2 1 = 1#1 then valc s .old else
    if (Core64.val (base s) .f3).extractLsb' 2 1 = 1#1 then (valc s .word).zeroExtend 64 else (valc s .word).signExtend 64 := by
  rw [← settle_base, ← settle_base]; exact valc_eq _

theorem new_eq : valc s .new = if (Core64.val (base s) .size).extractLsb' 2 1 = 1#1 then (base s).reg .b else
    if (Core64.val (base s) .addr).extractLsb' 2 1 = 1#1 then
      (((base s).reg .b).extractLsb' 0 32 ++ (valc s .old).extractLsb' 0 32 : BitVec (32 + 32)) else
      ((valc s .old).extractLsb' 32 32 ++ ((base s).reg .b).extractLsb' 0 32 : BitVec (32 + 32)) := by
  rw [← settle_base, ← settle_base]; exact valc_eq _

/-- The device part of the circuit, for an access to the part `q` of the register `r`. -/
theorem device_wires {pa : BitVec 64} {r : ClintReg} {q : Part} (ha : Core64.val (base s) .addr = pa)
    (h : clintAt pa ((Core64.val (base s) .size).toNat + 1) = some (r, q)) :
    valc s .atMsip = BitVec.ofBool (r == .msip) ∧ valc s .atCmp = BitVec.ofBool (r == .mtimecmp) ∧
    valc s .atTime = BitVec.ofBool (r == .mtime) ∧
    valc s .loaded = (if q = .whole then seen s r else if (Core64.val (base s) .f3).getLsbD 2 = true then
      (if q = .low then (seen s r).extractLsb' 0 32 else (seen s r).extractLsb' 32 32).zeroExtend 64
      else (if q = .low then (seen s r).extractLsb' 0 32 else (seen s r).extractLsb' 32 32).signExtend 64) ∧
    valc s .new = q.store (seen s r) ((base s).reg .b) := by
  have hold := old_eq (s := s)
  have hword := word_eq (s := s)
  have hload := loaded_eq (s := s)
  have hnew := new_eq (s := s)
  have hf : ((Core64.val (base s) .f3).extractLsb' 2 1 = 1#1) = ((Core64.val (base s) .f3).getLsbD 2 = true) := by
    rw [Core64.bit_eq, Core64.ofBool_eq_one]
  simp only [hf] at hload
  have h1 := atMsip_eq (s := s)
  have h2 := atCmp_eq (s := s)
  have h3 := atTime_eq (s := s)
  unfold atWord at h1
  unfold atDword at h2 h3
  rw [Core64.alignedWire_eq, ha] at h2 h3
  rw [ha] at h1 hword hnew
  generalize Core64.val (base s) .size = n at h h1 h2 h3 hload hnew
  have t := at_bits h
  obtain ⟨t1, t2, t3, t4, t5⟩ := t
  replace h1 := h1.trans t1
  replace h2 := h2.trans t2
  refine ⟨h1, h2, h3.trans t3, ?_⟩
  rw [h1, h2] at hold
  rw [t4] at hword hnew
  rw [t5] at hload hnew
  have o : valc s .old = seen s r := by rw [hold]; cases r <;> rfl
  rw [o] at hword hload hnew
  rw [hword] at hload
  rw [hload, hnew]
  have z : ¬ (0#1 = 1#1) := by decide
  cases q <;> simp only [reduceCtorEq, ↓reduceIte, z, Part.store, and_self]

/-- The control registers and the mode are only changed by `coreIrq`. -/
theorem keep_csr (c : Csr) : (base (coreClint.step s)).reg (.csr c) = (Core64Irq.inner (coreIrq.step (inner s))).reg (.csr c) := lift_eq s _
theorem keep_priv : (base (coreClint.step s)).reg .priv = (Core64Irq.inner (coreIrq.step (inner s))).reg .priv := lift_eq s _
theorem keep_physical : (base (coreClint.step s)).reg .physical = (Core64Irq.inner (coreIrq.step (inner s))).reg .physical := lift_eq s _
theorem keep_mie : (coreClint.step s).reg (.irq .mie) = (coreIrq.step (inner s)).reg .mie := lift_eq s _
theorem keep_soft : (coreClint.step s).reg (.irq .soft) = (coreIrq.step (inner s)).reg .soft := lift_eq s _

theorem store_low (x y : BitVec 64) : (Part.store .low x y).extractLsb' 0 1 = y.extractLsb' 0 1 := by
  have e : Part.store .low x y = (x.extractLsb' 32 32 ++ y.extractLsb' 0 32 : BitVec (32 + 32)) := rfl
  rw [← BitVec.toNat_inj, Core64.toNat_part, Core64.toNat_part, e, Core64.toNat_cat, Core64.toNat_part, Core64.toNat_part]
  omega

theorem csrOf_write (st : Stage3State) (r : BitVec 5) (v p : BitVec 64) (c : Csr) :
    csrOf { writeReg3 st r v with pc := p } c = csrOf st c := by
  unfold writeReg3; split <;> cases c <;> rfl
theorem csrOf_pc (st : Stage3State) (p : BitVec 64) (c : Csr) : csrOf { st with pc := p } c = csrOf st c := by cases c <;> rfl

/-- **The cycle in which a load or store accesses the timer.** The circuit does what `ClintState.access` does. -/
theorem device_step {st : Stage3State} {w : BitVec 32} {k : Core64.Kind} {a : DataAccess} {imm pa : BitVec 64} {r : ClintReg} {q : Part}
    (d : DataWord w k a.acc imm) (hd : dataAccessOf st (decodeStage3 w) = some a) (p : Placed (base s) (bumpDataWalk (PhysProofISA.Stage3Clint.running st)) a.acc a.va pa)
    (hw : (base s).reg .ir = w) (hb : (base s).reg .b = readReg3 st (w.extractLsb' 20 5)) (hx : hit (base s) = 1#1)
    (hc : clintAt pa a.width = some (r, q))
    (hi : Core64Irq.inner (coreIrq.step (inner s)) = Core64.core.step (base s)) :
    let st1 := bumpDataWalk (PhysProofISA.Stage3Clint.running st)
    let new := q.store (seen s r) a.val
    Rel (base (coreClint.step s)) { (if a.acc = .write then st1 else writeReg3 st1 a.rd (q.load a.signed (seen s r))) with pc := st1.pc + 4#64 } ∧
    (base (coreClint.step s)).reg .phase = Core64.Phase.fetch ∧ (base (coreClint.step s)).reg .physical = 0#1 ∧
    (coreClint.step s).reg (.irq .mie) = (coreIrq.step (inner s)).reg .mie ∧
    (coreClint.step s).reg (.irq .soft) = (coreIrq.step (inner s)).reg .soft ∧
    (coreClint.step s).reg .msip = (if a.acc = .write ∧ r = .msip then new.extractLsb' 0 1 else s.reg .msip) ∧
    (coreClint.step s).reg .mtimecmp = (if a.acc = .write ∧ r = .mtimecmp then new else s.reg .mtimecmp) ∧
    (coreClint.step s).reg .offset = (if a.acc = .write ∧ r = .mtime then new - s.reg .tickHeld else s.reg .offset) := by
  intro st1 new
  have f := d.flags _ hw
  obtain ⟨-, -, a3, a4, a5⟩ := d.some st a hd
  have h3 : Core64.val (base s) .f3 = w.extractLsb' 12 3 := Core64.f3_val.trans (by rw [hw])
  have hz : (Core64.val (base s) .size).toNat + 1 = a.width := by rw [Core64.size_eq p.phase, h3, a3]
  obtain ⟨d1, d2, d3, d4, d5⟩ := device_wires (s := s) p.addr (by rw [hz]; exact hc)
  obtain ⟨g1, _, g3, g4⟩ := Core64.hit_rel d p hw hx
  have hdev : coreClint.settle s .dev = 1#1 := dev_eq.trans hx
  have on {v : Nat} (x y : BitVec v) : (if coreClint.settle s .dev = 1#1 then x else y) = x := by rw [hdev]; rfl
  have hst : Core64.val (base s) .isStore = BitVec.ofBool (decide (a.acc = .write)) := by
    rw [f.store]; rcases d.kind with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> rfl
  have hld : Core64.val (base s) .isLoad = BitVec.ofBool (decide (a.acc ≠ .write)) := by
    rw [f.load]; rcases d.kind with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> rfl
  have hput : coreClint.settle s .put = BitVec.ofBool (decide (a.acc = .write)) := by
    rw [show coreClint.settle s .put = _ from put_eq, hx, hst]
    generalize decide (a.acc = .write) = x; revert x; decide
  have hnew : a.acc = .write → valc s .new = new := fun e => by rw [d5, hb, ← a5 e]
  have hload : a.acc ≠ .write → valc s .loaded = q.load a.signed (seen s r) := by
    intro e
    have hr : a.acc = .read := by rcases d.kind with ⟨_, e'⟩ | ⟨_, e'⟩; exact e'; exact absurd e' e
    rw [d4, h3]
    have big : w.extractLsb' 12 3 = 3#3 → q = .whole := by
      intro e
      rw [a3, e] at hc
      rcases at_table (n := 7#3) hc with h | h | h | h | h | h | h <;> first | exact h.2.1 | exact absurd h.2.2.2 (by decide)
    rcases a4 hr with ⟨_, e2⟩ | ⟨_, e2⟩
    · rw [e2]
      cases q <;> cases (w.extractLsb' 12 3).getLsbD 2 <;> rfl
    · rw [big e2]; rfl
  have hram (x : BitVec 64) : ramByte (base (coreClint.step s)) x = ramByte (Core64.core.step (base s)) x := by
    rw [← hi]
    change (if (lift _).eval s (coreClint.settle s) = 1#1 ∧ _ = (lift _).eval s (coreClint.settle s) then
      (lift _).eval s (coreClint.settle s) else _) = _
    rw [lift_eq, lift_eq, lift_eq]; rfl
  have hrf (x : BitVec 5) : (base (coreClint.step s)).mem .regs x =
      if a.acc ≠ .write ∧ x ≠ 0#5 ∧ x = w.extractLsb' 7 5 then valc s .loaded else (base s).mem .regs x := by
    have he : (lift (Core64Irq.write .regs).en).eval s (coreClint.settle s) = 0#1 :=
      (lift_eq s _).trans ((Core64Irq.eval_core (inner s) _).trans g3)
    have hr : (lift (Core64Irq.write .regs).addr).eval s (coreClint.settle s) = w.extractLsb' 7 5 :=
      (lift_eq s _).trans ((Core64Irq.eval_core (inner s) _).trans (Core64.rd_val.trans (by rw [hw])))
    have hc : coreClint.settle s .dev &&& coreClint.settle s (.irq (.core .isLoad)) &&&
        ~~~BitVec.ofBool (coreClint.settle s (.irq (.core .rd)) == 0#5) =
          BitVec.ofBool (decide (a.acc ≠ .write) && !(w.extractLsb' 7 5 == 0#5)) := by
      rw [hdev, settle_base, settle_base, hld, show Core64.val (base s) .rd = _ from Core64.rd_val, hw]
      generalize decide (a.acc ≠ .write) = x; generalize (w.extractLsb' 7 5 == 0#5) = y
      revert x y; decide
    change (if (lift (Core64Irq.write .regs).en).eval s (coreClint.settle s) ||| (coreClint.settle s .dev &&&
        coreClint.settle s (.irq (.core .isLoad)) &&& ~~~BitVec.ofBool (coreClint.settle s (.irq (.core .rd)) == 0#5)) = 1#1 ∧
        x = (lift (Core64Irq.write .regs).addr).eval s (coreClint.settle s) then
        (if coreClint.settle s .dev = 1#1 then valc s .loaded else _) else (base s).mem .regs x) = _
    rw [he, hr, hc, on, BitVec.zero_or]
    simp only [Core64.ofBool_eq_one]
    by_cases e1 : a.acc = .write
    · simp [e1]
    by_cases e2 : x = w.extractLsb' 7 5
    · subst e2; simp [e1]
    · simp [e2]
  refine ⟨⟨?_, fun x h0 => ?_, fun x h0 => ?_, fun c => ?_, ?_⟩, on _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (on _ _).trans ?_
    have e : coreClint.settle s (.irq (.core .pc4)) = Core64.val (base s) .pc4 := settle_base _
    refine e.trans ((Core64.val_eq _ _).trans ?_)
    change (base s).reg .pc + 4#64 = _
    rw [p.rel.pc]
  · rw [hrf, p.rel.regs x h0]
    by_cases e1 : a.acc = .write
    · simp only [e1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; rfl
    · have hr : a.acc = .read := by rcases d.kind with ⟨_, e'⟩ | ⟨_, e'⟩; exact e'; exact absurd e' e1
      have hrd : a.rd = w.extractLsb' 7 5 := by rcases a4 hr with e | e <;> exact e.1
      simp only [e1, ne_eq, not_false_eq_true, true_and, h0, ↓reduceIte]
      rw [hload e1, hrd]
      unfold writeReg3
      cases hz : w.extractLsb' 7 5 == 0#5
      · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]; rfl
      · rw [beq_iff_eq] at hz
        rw [ite_eq_right (fun e => h0 (e.trans hz))]; rfl
  · rw [hram, g1.ram x h0]
    by_cases e1 : a.acc = .write
    · simp only [e1, ↓reduceIte]; rfl
    · simp only [e1, ↓reduceIte]; unfold writeReg3; split <;> rfl
  · rw [keep_csr, hi, g1.csr c]
    by_cases e1 : a.acc = .write
    · simp only [e1, ↓reduceIte]; exact (csrOf_pc _ _ c).symm
    · simp only [e1, ↓reduceIte]; exact (csrOf_write _ _ _ _ c).symm
  · rw [keep_priv, hi, g1.priv]
    by_cases e1 : a.acc = .write
    · simp only [e1, ↓reduceIte]; rfl
    · simp only [e1, ↓reduceIte]; unfold writeReg3; split <;> rfl
  · rw [keep_physical, hi, g4]
  · exact keep_mie
  · exact keep_soft
  · change (if coreClint.settle s .put &&& coreClint.settle s .atMsip = 1#1 then ((base s).reg .b).extractLsb' 0 1 else s.reg .msip) = _
    rw [hput, show coreClint.settle s .atMsip = _ from d1, BitVec.ofBool_and_ofBool]
    simp only [Core64.ofBool_eq_one]
    by_cases e1 : a.acc = .write
    · by_cases e2 : r = .msip
      · subst e2
        simp only [e1, decide_true, beq_self_eq_true, Bool.and_self, and_self, ↓reduceIte]
        rw [hb, ← a5 e1]
        have hq : q = .low := by
          rcases at_table (n := Core64.val (base s) .size) (by rw [hz]; exact hc) with h | h | h | h | h | h | h <;>
            first | exact h.2.1 | cases h.1
        change _ = (q.store _ _).extractLsb' 0 1
        rw [hq]
        exact (store_low _ _).symm
      · simp [e2]
    · simp [e1]
  · change (if coreClint.settle s .put &&& coreClint.settle s .atCmp = 1#1 then coreClint.settle s .new else s.reg .mtimecmp) = _
    rw [hput, show coreClint.settle s .atCmp = _ from d2, BitVec.ofBool_and_ofBool]
    simp only [Core64.ofBool_eq_one]
    by_cases e1 : a.acc = .write
    · by_cases e2 : r = .mtimecmp
      · simp only [e1, e2, decide_true, beq_self_eq_true, Bool.and_self, and_self, ↓reduceIte]; exact hnew e1
      · simp [e2]
    · simp [e1]
  · change (if coreClint.settle s .put &&& coreClint.settle s .atTime = 1#1 then coreClint.settle s .new - s.reg .tickHeld else s.reg .offset) = _
    rw [hput, show coreClint.settle s .atTime = _ from d3, BitVec.ofBool_and_ofBool]
    simp only [Core64.ofBool_eq_one]
    by_cases e1 : a.acc = .write
    · by_cases e2 : r = .mtime
      · simp only [e1, e2, decide_true, beq_self_eq_true, Bool.and_self, and_self, ↓reduceIte]
        exact congrArg (· - _) (hnew e1)
      · simp [e2]
    · simp [e1]

/-! ### One step of the model -/

/-- The processor with the timer and the model are at the same point. -/
structure SyncClint (s : State RC M) (m : ClintState) : Prop where
  irq      : SyncIrq (inner s) m.irq
  msip     : s.reg .msip = m.msip
  mtimecmp : s.reg .mtimecmp = m.mtimecmp
  offset   : s.reg .offset = m.offset

/-- The lines of the circuit are those of the model. -/
theorem SyncClint.lines (h : SyncClint s m) (ext : Nat → BitVec 1) : linesAt ext s 0 = m.lines ⟨ext 0, s.reg .tick⟩ := by
  have e1 : valc (drive (ext 0) s) .mtime = s.reg .tick + s.reg .offset := valc_eq _
  have e2 : valc (drive (ext 0) s) .mtip = ~~~BitVec.ofBool (BitVec.ult (valc (drive (ext 0) s) .mtime) (s.reg .mtimecmp)) := valc_eq _
  have e3 : valc (drive (ext 0) s) .lines = ext 0 ++ valc (drive (ext 0) s) .mtip ++ s.reg .msip := valc_eq _
  change valc (drive (ext 0) s) .lines = _
  rw [e3, e2, e1, h.msip, h.mtimecmp, h.offset, Core64.not_bool]; rfl

theorem run_succ (n : Nat) (ext : Nat → BitVec 1) (s : State RC M) :
    run (n + 1) ext s = coreClint.step (drive (ext n) (run n ext s)) := run_add n 1 ext s

/-- `tick` counts the clock cycles, whatever the program does. -/
theorem tick_run (n : Nat) (ext : Nat → BitVec 1) (s : State RC M) : (run n ext s).reg .tick = s.reg .tick + BitVec.ofNat 64 n := by
  induction n with
  | zero => exact (BitVec.add_zero _).symm
  | succ n ih =>
    rw [run_succ]
    change (run n ext s).reg .tick + 1#64 = _
    rw [ih, BitVec.add_assoc]; congr 1
    rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- During an instruction `tickHeld` is the value of `tick` in its first cycle. -/
theorem held_run (ext : Nat → BitVec 1) (h0 : Core64.val (base s) .begins = 1#1) : ∀ n,
    (∀ j, 0 < j → j ≤ n → Core64.val (base (run j ext s)) .begins = 0#1) → (run (n + 1) ext s).reg .tickHeld = s.reg .tick
  | 0, _ => by
    rw [run_succ, held_step]
    rw [show base (drive (ext 0) (run 0 ext s)) = base s from rfl, h0]; rfl
  | n + 1, h => by
    rw [run_succ, held_step]
    rw [show base (drive (ext (n + 1)) (run (n + 1) ext s)) = base (run (n + 1) ext s) from rfl, h (n + 1) (Nat.succ_pos _) (Nat.le_refl _)]
    exact held_run ext h0 n fun j a b => h j a (by omega)

theorem seen_eq {i : Sample} (h1 : s.reg .msip = m.msip) (h2 : s.reg .mtimecmp = m.mtimecmp) (h3 : s.reg .offset = m.offset)
    (h4 : s.reg .tickHeld = i.tick) (r : ClintReg) : seen s r = m.read i r := by
  cases r
  · change (s.reg .msip).zeroExtend 64 = _; rw [h1]; rfl
  · exact h2
  · change s.reg .tickHeld + s.reg .offset = _; rw [h3, h4]; rfl

theorem sent_one (ext : Nat → BitVec 1) (s : State RC M) : sent 1 ext s = Core64.tx (base s) := List.append_nil _

/-- The model in the middle of an instruction differs only in its counters. -/
theorem during {st : Stage3State} (h : CsrLegal st) : CsrLegal (bumpDataWalk (PhysProofISA.Stage3Clint.running st)) ∧
    (bumpDataWalk (PhysProofISA.Stage3Clint.running st)).pc = st.pc ∧ (bumpDataWalk (PhysProofISA.Stage3Clint.running st)).halted = st.halted ∧
    (bumpDataWalk (PhysProofISA.Stage3Clint.running st)).uartTx = st.uartTx := by
  obtain ⟨k, hf⟩ := Core64.running st
  rw [show PhysProofISA.Stage3Clint.running st = { Core64.counted st with mmuWalks := k } from hf]
  unfold bumpDataWalk
  split <;> exact ⟨h, rfl, rfl, rfl⟩

theorem halted_write (st : Stage3State) (r : BitVec 5) (v : BitVec 64) : (writeReg3 st r v).halted = st.halted := by
  unfold writeReg3; split <;> rfl
theorem legal_write {st : Stage3State} (h : CsrLegal st) (r : BitVec 5) (v p : BitVec 64) : CsrLegal { writeReg3 st r v with pc := p } := by
  unfold writeReg3; split <;> exact h

/-- **An instruction that accesses the timer.** -/
theorem access_step (h : SyncClint s m) (ext : Nat → BitVec 1) (hh : m.irq.base.halted = false)
    (ht : m.irq.taken (linesAt ext s 0) = none) {a : DataAccess} {r : ClintReg} {q : Part}
    (hc : clintAccess m.irq.base = some (a, r, q)) : ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
    SyncClint (run c ext s) (m.access ⟨ext 0, s.reg .tick⟩ a r q) ∧
    (run c ext s).reg .tick = s.reg .tick + BitVec.ofNat 64 c ∧
    (m.access ⟨ext 0, s.reg .tick⟩ a r q).irq.base.uartTx = m.irq.base.uartTx ++ sent c ext s := by
  obtain ⟨n, pa, w, k, imm, n16, hs, hq, hi, hx, d, hd, p, hw, hb, hat⟩ := Core64.the_hit h.irq.core hh hc
  have hfw : fetchWord m.irq.base = some w := by
    have := ((hi n (by
      apply Nat.pos_of_ne_zero; rintro rfl
      exact absurd ((first_quiet h.irq).symm.trans hx) (by decide)) (Nat.le_refl _)).exec p.phase).1
    rw [this, hw]
  have ha := no_irqAccess hfw hd
  have ord (j : Nat) (hj : j ≤ n) := ordinary_run h.irq (linesAt ext s) hh ht ha j fun u u0 u1 => hi u u0 (by omega)
  have quiet (j : Nat) (hj : j ≤ n) : Quiet j ext s := quiet_run j ext s fun u hu => by
    rw [(ord u (by omega)).inner]; exact hq u (by omega)
  have bases (j : Nat) (hj : j ≤ n) : base (run j ext s) = Core64.core.run j (base s) :=
    (quiet j hj).inner.inner.trans (ord j hj).inner
  have n0 : 0 < n := by
    apply Nat.pos_of_ne_zero; rintro rfl
    exact absurd ((first_quiet h.irq).symm.trans hx) (by decide)
  have held : (run n ext s).reg .tickHeld = s.reg .tick := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    exact held_run ext (h.irq.begins hh).2 u fun j j0 j1 => by rw [bases j (by omega)]; exact (hi j j0 (by omega)).begins
  have qn := quiet n (Nat.le_refl _)
  have on := ord n (Nat.le_refl _)
  -- the state before the access
  obtain ⟨T, hT⟩ : ∃ T, T = drive (ext n) (run n ext s) := ⟨_, rfl⟩
  have bT : base T = Core64.core.run n (base s) := by rw [hT]; exact bases n (Nat.le_refl _)
  have in_n := hi n n0 (Nat.le_refl _)
  change Placed (Core64.core.run n (base s)) _ _ _ _ at p
  change hit (Core64.core.run n (base s)) = _ at hx
  change (Core64.core.run n (base s)).reg .ir = _ at hw
  change (Core64.core.run n (base s)).reg .b = _ at hb
  change Inside _ (Core64.core.run n (base s)) at in_n
  rw [← bT] at p hx hw hb in_n
  have ha0 : coreIrq.settle (inner T) .access = 0#1 := Core64Irq.no_access ha in_n.exec
  have step1 : Core64Irq.inner (coreIrq.step (inner T)) = Core64.core.step (base T) :=
    Core64Irq.inner_step (Core64Irq.take_zero in_n.begins) (Core64Irq.wake_zero in_n.phase) ha0
  obtain ⟨k1, k2⟩ := Core64Irq.regs_kept ha0
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := device_step d hd p hw hb hx hat step1
  have t1 : T.reg .msip = m.msip := by rw [hT]; exact qn.msip.trans h.msip
  have t2 : T.reg .mtimecmp = m.mtimecmp := by rw [hT]; exact qn.mtimecmp.trans h.mtimecmp
  have t3 : T.reg .offset = m.offset := by rw [hT]; exact qn.offset.trans h.offset
  have t4 : T.reg .tickHeld = s.reg .tick := by rw [hT]; exact held
  have t5 : (inner T).reg .mie = m.irq.mie := by
    have := congrArg (fun x : State RI M => x.reg .mie) (qn.inner 0#3)
    rw [hT]; exact this.trans (on.mie.trans h.irq.mie)
  have t6 : (inner T).reg .soft = m.irq.soft := by
    have := congrArg (fun x : State RI M => x.reg .soft) (qn.inner 0#3)
    rw [hT]; exact this.trans (on.soft.trans h.irq.soft)
  have t7 : T.reg .tick = s.reg .tick + BitVec.ofNat 64 n := by rw [hT]; exact qn.tick
  have t8 : Core64.tx (base T) = [] := (Core64.hit_rel d p hw hx).2.1
  have hsn : sent (n + 1) ext s = [] := by
    have t9 : Core64.tx (base (run n ext s)) = [] := by rw [hT] at t8; exact t8
    rw [sent_add, qn.sent, on.sent, sent_one, t9, List.append_nil]
    exact hs
  have hrun : run (n + 1) ext s = coreClint.step T := by rw [hT]; exact run_succ n ext s
  rw [seen_eq (i := ⟨ext 0, s.reg .tick⟩) t1 t2 t3 t4] at e1 e6 e7 e8
  refine ⟨n + 1, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hrun]
    obtain ⟨u1, u2, u3, _⟩ := during (st := m.irq.base) h.irq.core.legal
    have pc4 : jumpMisaligned ((bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base)).pc + 4#64) = false := by
      rw [u2]; exact Core64Irq.next_pc_aligned h.irq.core.pc
    have fetch {st : Stage3State} (e : st.halted = false) :
        (base (coreClint.step T)).reg .phase = if st.halted then Core64.Phase.halted else Core64.Phase.fetch := by rw [e2, e]; rfl
    unfold ClintState.access
    by_cases e : a.acc = .write
    · simp only [e, true_and, ↓reduceIte] at e1 e6 e7 e8 ⊢
      refine ⟨⟨⟨e1, fetch (u3.trans hh), fun _ => e3, u1, pc4⟩, e4.trans (k1.trans t5), e5.trans (k2.trans t6)⟩, ?_, ?_, ?_⟩
      · rw [e6, t1]; cases r <;> rfl
      · rw [e7, t2]; cases r <;> rfl
      · rw [e8, t3, t4]; cases r <;> rfl
    · simp only [e, false_and, ↓reduceIte] at e1 e6 e7 e8 ⊢
      refine ⟨⟨⟨e1, fetch ?_, fun _ => e3, ?_, pc4⟩, e4.trans (k1.trans t5), e5.trans (k2.trans t6)⟩, e6.trans t1, e7.trans t2, e8.trans t3⟩
      · exact (halted_write _ _ _).trans (u3.trans hh)
      · exact legal_write u1 _ _ _
  · rw [hrun]
    change T.reg .tick + 1#64 = _
    rw [t7, BitVec.add_assoc]; congr 1
    rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [hsn, List.append_nil]
    obtain ⟨_, _, _, u4⟩ := during (st := m.irq.base) h.irq.core.legal
    unfold ClintState.access
    by_cases e : a.acc = .write
    · simp only [e, ↓reduceIte]; exact u4
    · simp only [e, ↓reduceIte]; exact (Core64.writeReg3_uart _ _ _).trans u4

/-- **One step of the model** takes the processor at most 75 cycles, for all values of the external line. The model sees the
    external line and the counter of the first of these cycles. -/
theorem clint_step (h : SyncClint s m) (ext : Nat → BitVec 1) : ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
    SyncClint (run c ext s) (stepClint ⟨ext 0, s.reg .tick⟩ m) ∧
    (run c ext s).reg .tick = s.reg .tick + BitVec.ofNat 64 c ∧
    (stepClint ⟨ext 0, s.reg .tick⟩ m).irq.base.uartTx = m.irq.base.uartTx ++ sent c ext s := by
  have hl := h.lines ext
  unfold stepClint
  cases hc : (if m.starts ⟨ext 0, s.reg .tick⟩ then clintAccess m.irq.base else none) with
  | some y =>
    obtain ⟨a, r, q⟩ := y
    split at hc
    case isFalse => cases hc
    next hs =>
    unfold ClintState.starts at hs
    rw [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hs
    exact access_step h ext hs.1 (by rw [hl]; exact hs.2) hc
  | none =>
    obtain ⟨c, c1, c2, g1, g2, g3⟩ := irq_step_quiet h.irq (linesAt ext s) fun hh ht => by
      rw [hl] at ht
      have : m.starts ⟨ext 0, s.reg .tick⟩ = true := by unfold ClintState.starts; rw [hh, ht]; rfl
      rwa [this] at hc
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := quiet_run c ext s g3
    rw [hl] at g1 g2
    refine ⟨c, c1, c2, ⟨Same.sync (fun l => (o1 l).symm) g1, o3.trans h.msip, o4.trans h.mtimecmp, o5.trans h.offset⟩, o6, ?_⟩
    rw [o2]; exact g2

/-! ### Programs -/

theorem runClint_succ (n : Nat) (i : Nat → Sample) (m : ClintState) :
    runClint (n + 1) i m = stepClint (i n) (runClint n i m) := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih => rw [runClint, ih]; rfl

/-- **Every number of steps**, from the same state. `t i` is the cycle in which step `i` of the model begins. -/
theorem clint_runs (h : SyncClint s m) (ext : Nat → BitVec 1) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) ∧ ∀ n,
      let i := fun k => (⟨ext (t k), s.reg .tick + BitVec.ofNat 64 (t k)⟩ : Sample)
      SyncClint (run (t n) ext s) (runClint n i m) ∧
      (runClint n i m).irq.base.uartTx = m.irq.base.uartTx ++ sent (t n) ext s := by
  let P (p : Nat × ClintState) : Prop := SyncClint (run p.1 ext s) p.2 ∧
    (run p.1 ext s).reg .tick = s.reg .tick + BitVec.ofNat 64 p.1 ∧ p.2.irq.base.uartTx = m.irq.base.uartTx ++ sent p.1 ext s
  have next (p : { p // P p }) : ∃ q : { p // P p }, p.1.1 < q.1.1 ∧ q.1.1 ≤ p.1.1 + 75 ∧
      q.1.2 = stepClint ⟨ext p.1.1, s.reg .tick + BitVec.ofNat 64 p.1.1⟩ p.1.2 := by
    obtain ⟨⟨k, x⟩, h1, h2, h3⟩ := p
    obtain ⟨c, c1, c2, c3, c4, c5⟩ := clint_step h1 (fun i => ext (k + i))
    change (run k ext s).reg .tick = _ at h2
    simp only [h2, Nat.add_zero] at c3 c4 c5
    refine ⟨⟨(k + c, stepClint ⟨ext k, s.reg .tick + BitVec.ofNat 64 k⟩ x), ?_, ?_, ?_⟩, by change k < k + c; omega,
      by change k + c ≤ k + 75; omega, rfl⟩
    · change SyncClint (run (k + c) ext s) _; rw [run_add]; exact c3
    · change (run (k + c) ext s).reg .tick = _; rw [run_add, c4, BitVec.add_assoc]; congr 1
      rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · change _ = _ ++ sent (k + c) ext s; rw [sent_add, c5, h3, List.append_assoc]
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice next
  let g (n : Nat) : { p // P p } := Nat.rec ⟨(0, m), h, (BitVec.add_zero _).symm, (List.append_nil _).symm⟩ (fun _ p => f p) n
  have hg (n : Nat) : (g n).1.2 = runClint n (fun k => ⟨ext (g k).1.1, s.reg .tick + BitVec.ofNat 64 (g k).1.1⟩) m := by
    induction n with
    | zero => rfl
    | succ n ih => rw [runClint_succ, ← ih]; exact (hf (g n)).2.2
  refine ⟨fun n => (g n).1.1, rfl, fun i => ⟨(hf (g i)).1, (hf (g i)).2.1⟩, fun n => ?_⟩
  dsimp only
  rw [← hg n]
  exact ⟨(g n).2.1, (g n).2.2.2⟩

/-- The state of the model for the contents of the memories. -/
def modelOf (s : State RC M) : ClintState := { irq := Core64Irq.modelOf (inner s) }

/-- **The processor with a programmable timer runs every program as the model does.** After a reset, for all contents of the memory
    and of the register file and all values of the external line in every cycle, step `i` of the model begins in cycle `t i` of the
    processor, and the model sees the external line and the number of cycles since the reset as they are in that cycle. Then both have the
    same program counter, registers, memory, control registers, mode, `msip`, `mtimecmp` and `mtime`, and have sent the same
    bytes. A step takes at most 75 cycles. -/
theorem core64_clint_correct (h : ∀ {w} (r : RC w), s.reg r = coreClint.init r) (ext : Nat → BitVec 1) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) ∧ ∀ n,
      let i := fun k => (⟨ext (t k), BitVec.ofNat 64 (t k)⟩ : Sample)
      SyncClint (run (t n) ext s) (runClint n i (modelOf s)) ∧
      (runClint n i (modelOf s)).irq.base.uartTx = sent (t n) ext s := by
  have h0 : s.reg .tick = 0#64 := h .tick
  have := clint_runs (m := modelOf s) (s := s) ⟨⟨Core64.reset_sync fun r => h (.irq (.core r)), h (.irq .mie), h (.irq .soft)⟩,
    h .msip, h .mtimecmp, h .offset⟩ ext
  simp only [h0, BitVec.zero_add] at this
  exact this

/-! ### How soon an interrupt is taken -/

/-- An interrupt is taken in one cycle, before the next instruction starts. -/
theorem clint_taken (h : SyncClint s m) (ext : Nat → BitVec 1) (hh : m.irq.base.halted = false) {c : BitVec 4}
    (ht : m.irq.taken (m.lines ⟨ext 0, s.reg .tick⟩) = some c) :
    SyncClint (run 1 ext s) { m with irq := { m.irq with base := enterIrq m.irq.base c } } := by
  rw [← h.lines ext] at ht
  obtain ⟨a, _⟩ := Core64Irq.irq_taken h.irq (linesAt ext s) hh ht
  obtain ⟨o1, _, o3, o4, o5, _⟩ := quiet_run 1 ext s fun j hj => by
    obtain rfl : j = 0 := by omega
    exact first_quiet h.irq
  exact ⟨Same.sync (fun l => (o1 l).symm) a, o3.trans h.msip, o4.trans h.mtimecmp, o5.trans h.offset⟩

/-- **Response time.** After a reset, for every cycle `k`, a step of the model begins less than 75 cycles later, say in cycle `j`,
    with the model in a state `m`. If the machine is not waiting after `wfi` and an interrupt is pending and enabled then, the timer
    with `mtimecmp ≤ mtime` included (`lines_timer`), the processor is at its handler in cycle `j + 1`. -/
theorem clint_response (h : ∀ {w} (r : RC w), s.reg r = coreClint.init r) (ext : Nat → BitVec 1) (k : Nat) :
    ∃ j m, k ≤ j ∧ j < k + 75 ∧ SyncClint (run j ext s) m ∧ (run j ext s).reg .tick = BitVec.ofNat 64 j ∧
      ∀ c, m.irq.base.halted = false → m.irq.taken (m.lines ⟨ext j, BitVec.ofNat 64 j⟩) = some c →
        SyncClint (run (j + 1) ext s) { m with irq := { m.irq with base := enterIrq m.irq.base c } } := by
  obtain ⟨t, t0, t1, t2⟩ := core64_clint_correct h ext
  obtain ⟨i, a, b⟩ := Core64Irq.boundary t0 t1 k
  have ht := tick_run (t i) ext s
  rw [show s.reg .tick = 0#64 from h .tick, BitVec.zero_add] at ht
  refine ⟨t i, _, a, b, (t2 i).1, ht, fun c hh hc => ?_⟩
  rw [run_add]
  exact clint_taken (t2 i).1 (fun i' => ext (t i + i')) hh (by rw [ht]; exact hc)

end PhysProofSoC.Core64Clint
