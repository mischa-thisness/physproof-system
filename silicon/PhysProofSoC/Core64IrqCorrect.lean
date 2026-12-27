import PhysProofSoC.Core64Inside
import PhysProofSoC.Core64IrqAccess

/-!
# PhysProofSoC.Core64IrqCorrect — the processor with interrupts runs programs as the model does

`core64_irq_correct` is the main result: after a reset, for every content of the memory, all values of the three interrupt lines
in every cycle and every number of steps, the circuit `coreIrq` goes through the states of
`PhysProofISA.Stage3Irq.runIrq`. `irq_response` bounds the time until an interrupt is taken.

The proof reuses the one for `core`. In a cycle in which no interrupt is taken, `wfi` does not end and no instruction accesses
`mie` or `mip`, the part of the state that belongs to `core` does what `core` does (`inner_step'`). So only these three cases
are new.

What this does not say is what `PhysProofSoC.Core64Correct` does not say either, except that there are interrupts now. In
addition: the lines are inputs. Nothing is said about the timer or the interrupt controller that drives them.
-/

namespace PhysProofSoC.Core64Irq

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M Csr Sync ramByte Rel csrOf fin8 ofBool_ite Inside core_step_inside)
open PhysProofISA.Rv64 PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq

variable {s : State RI M} {m : IrqState}

/-! ### The part that belongs to `core` -/

abbrev vali {w : Nat} (s : State RI M) (x : WI w) : BitVec w := coreIrq.settle s x

theorem vali_eq {w : Nat} (x : WI w) : vali s x = (wire x).eval s (coreIrq.settle s) := coreIrq.settle_eq coreIrq_acyclic s x

theorem eval_lift' {ws : Wires WI} {w : Nat} (e : Core64.E w) :
    (lift e).eval s ws = e.eval (inner s) (fun x => ws (.core x)) := by
  have hr {w : Nat} (x : Ref R W w) : (x.map (fun r => (.core r : RI _)) (fun x => (.core x : WI _))).val s ws =
      x.val (inner s) (fun x => ws (.core x)) := by cases x <;> rfl
  induction e with
  | ref x => exact hr x
  | lit c => rfl
  | not x ih => exact congrArg _ ih
  | and x y a b | or x y a b | xor x y a b | add x y a b | sub x y a b | eq x y a b | ult x y a b | slt x y a b
  | shl x y a b | lshr x y a b | ashr x y a b | cat x y a b => simp only [Expr.map, Expr.eval] at a b ⊢; rw [a, b]
  | mux c x y a b d => simp only [Expr.map, Expr.eval] at a b d ⊢; rw [a, b, d]
  | bits x _ _ | zext x _ | sext x _ => simp only [Expr.map, Expr.eval, hr]
  | read k x ih => simp only [Expr.map, Expr.eval] at ih ⊢; rw [ih]; rfl

/-- The wires of `core` have the values that they have in `core`. -/
theorem settle_core' {w : Nat} (x : W w) : coreIrq.settle s (.core x) = Core64.val (inner s) x :=
  Core64.core.settle_unique Core64.core_acyclic (inner s) (fun x => coreIrq.settle s (.core x))
    (fun x => (vali_eq (s := s) (.core x)).trans (eval_lift' _)) x

theorem eval_core' {w : Nat} (e : Core64.E w) :
    (lift e).eval s (coreIrq.settle s) = e.eval (inner s) (Core64.core.settle (inner s)) := by
  have h : (fun (w : Nat) (x : W w) => coreIrq.settle s (.core x)) = fun (w : Nat) (x : W w) => Core64.core.settle (inner s) x := by
    funext w x; exact settle_core' x
  exact (eval_lift' e).trans (congrArg (fun ws : (w : Nat) → W w → BitVec w => e.eval (inner s) (fun {w} x => ws w x)) h)


theorem state_ext {a b : State R M} (h1 : ∀ {w} (r : R w), a.reg r = b.reg r)
    (h2 : ∀ {x d} (k : M x d) (i : BitVec x), a.mem k i = b.mem k i) : a = b := by
  cases a; cases b
  congr
  · funext w r; exact h1 r
  · funext x d k i; exact h2 k i

theorem mux_off {w : Nat} {c : BitVec 1} (h : c = 0#1) (x y : BitVec w) : (if c = 1#1 then x else y) = y := by subst h; rfl

/-- The cycle projects to a cycle of `core` if nothing about interrupts happens in it. -/
theorem inner_step' (h1 : coreIrq.settle s .take = 0#1) (h2 : coreIrq.settle s .wake = 0#1)
    (h3 : coreIrq.settle s .access = 0#1) : inner (coreIrq.step s) = Core64.core.step (inner s) := by
  have h4 : vali s .take ||| vali s .wake = 0#1 := by rw [vali, vali, h1, h2]; rfl
  apply state_ext
  · intro w r
    change (next (.core r)).eval s (coreIrq.settle s) = (Core64.next r).eval (inner s) (Core64.core.settle (inner s))
    rw [← eval_core']
    cases r <;> first | rfl | exact mux_off h4 _ _ | exact mux_off h1 _ _
  · intro x d k i
    cases k
    case regs =>
      change (if (lift _).eval s _ = 1#1 ∧ i = (lift _).eval s _ then
        (if coreIrq.settle s .access = 1#1 then _ else (lift _).eval s _) else _) = _
      rw [mux_off h3, eval_core', eval_core', eval_core']; rfl
    case bank j =>
      change (if (lift _).eval s _ = 1#1 ∧ i = (lift _).eval s _ then (lift _).eval s _ else _) = _
      rw [eval_core', eval_core', eval_core']; rfl

theorem we_eq : vali s .we = vali s .access &&& Core64.val (inner s) .csrWrites := by rw [vali_eq, ← settle_core']; rfl

/-- Without an access to `mie` or `mip` both keep their values. -/
theorem regs_kept (h3 : coreIrq.settle s .access = 0#1) :
    (coreIrq.step s).reg .mie = s.reg .mie ∧ (coreIrq.step s).reg .soft = s.reg .soft := by
  have hw : vali s .we = 0#1 := by rw [we_eq, vali, h3]; exact BitVec.zero_and
  constructor
  · change (if vali s .we &&& _ = 1#1 then _ else s.reg .mie) = _; rw [hw, BitVec.zero_and]; rfl
  · change (if vali s .we &&& _ = 1#1 then _ else s.reg .soft) = _; rw [hw, BitVec.zero_and]; rfl

theorem not_exec {s : State R M} {p : BitVec 4} (h : s.reg .phase = p) :
    (p ≠ Core64.Phase.exec → Core64.val s .inExec = 0#1) := by
  intro hp
  rw [Core64.val_eq]; change BitVec.ofBool (s.reg .phase == Core64.Phase.exec) = _
  rw [h, beq_eq_false_iff_ne.mpr hp]; rfl

theorem access_view : vali s .access = Core64.val (inner s) .inExec &&& Core64.val (inner s) .isCsr &&&
    (BitVec.ofBool (Core64.val (inner s) .csrNo == CSR_MIE) ||| BitVec.ofBool (Core64.val (inner s) .csrNo == CSR_MIP)) := by
  rw [vali_eq, ← settle_core', ← settle_core', ← settle_core']; rfl

theorem access_off (h : (inner s).reg .phase ≠ Core64.Phase.exec) : coreIrq.settle s .access = 0#1 := by
  have := access_view (s := s)
  rw [not_exec rfl h, BitVec.zero_and, BitVec.zero_and] at this; exact this

/-- What a cycle writes to the register file. -/
theorem step_regs (r : BitVec 5) : (coreIrq.step s).mem .regs r =
    if Core64.val (inner s) .writeRd = 1#1 ∧ r = Core64.val (inner s) .rd then
      (if vali s .access = 1#1 then vali s .old else Core64.val (inner s) .result) else s.mem .regs r := by
  change (if (lift _).eval s _ = 1#1 ∧ r = (lift _).eval s _ then
    (if coreIrq.settle s .access = 1#1 then _ else (lift _).eval s _) else _) = _
  rw [eval_core', eval_core', eval_core']; rfl

/-- The memory changes as in `core`. -/
theorem step_ram (a : BitVec 64) : ramByte (inner (coreIrq.step s)) a = ramByte (Core64.core.step (inner s)) a := by
  change (if (lift _).eval s _ = 1#1 ∧ _ = (lift _).eval s _ then (lift _).eval s _ else _) = _
  rw [eval_core', eval_core', eval_core']; rfl

/-! ### The interrupts of a cycle -/

theorem mip_eq {l : BitVec 3} (h : s.reg .soft = m.soft) (hl : s.reg .lines = l) : vali s .mip = m.mip l := by
  rw [vali_eq]
  change s.reg .soft ||| (0#52 ++ (s.reg .lines).extractLsb' 2 1 ++ 0#3 ++ (s.reg .lines).extractLsb' 1 1 ++ 0#3 ++
    (s.reg .lines).extractLsb' 0 1 ++ 0#3) = _
  rw [h, hl]; rfl

theorem pend_eq {l : BitVec 3} (h : s.reg .soft = m.soft) (h' : s.reg .mie = m.mie) (hl : s.reg .lines = l) :
    vali s .pend = m.pending l := by
  rw [vali_eq]; change vali s .mip &&& s.reg .mie = _; rw [mip_eq h hl, h']; rfl

theorem somePend_eq {l : BitVec 3} (h : s.reg .soft = m.soft) (h' : s.reg .mie = m.mie) (hl : s.reg .lines = l) :
    vali s .somePend = BitVec.ofBool (m.pending l != 0#64) := by
  rw [vali_eq]; change ~~~BitVec.ofBool (vali s .pend == 0#64) = _; rw [pend_eq h h' hl, Core64.not_bool]; rfl

theorem code_eq {l : BitVec 3} (h : s.reg .soft = m.soft) (h' : s.reg .mie = m.mie) (hl : s.reg .lines = l) :
    vali s .code = firstIrq (m.pending l) := by
  rw [vali_eq]
  change (if (vali s .pend).extractLsb' 11 1 = 1#1 then 11#4 else if (vali s .pend).extractLsb' 3 1 = 1#1 then 3#4 else
    if (vali s .pend).extractLsb' 7 1 = 1#1 then 7#4 else if (vali s .pend).extractLsb' 9 1 = 1#1 then 9#4 else
    if (vali s .pend).extractLsb' 1 1 = 1#1 then 1#4 else 5#4) = _
  simp only [pend_eq h h' hl, Core64.bit_eq, ofBool_ite]; rfl

theorem irqOn_eq (h : Rel (inner s) m.base) : vali s .irqOn = BitVec.ofBool (irqOn m.base) := by
  rw [vali_eq]
  change ~~~BitVec.ofBool ((inner s).reg .priv == PRIV_M) ||| ((inner s).reg (.csr .mstatus)).extractLsb' 3 1 = _
  rw [h.priv, h.csr, Core64.not_bool, Core64.bit_eq, BitVec.ofBool_or_ofBool]; rfl

theorem take_view : vali s .take = Core64.val (inner s) .begins &&& (vali s .irqOn &&& vali s .somePend) := by
  rw [vali_eq, ← settle_core']; rfl

theorem wake_view : vali s .wake = BitVec.ofBool ((inner s).reg .phase == Core64.Phase.halted) &&& vali s .somePend := vali_eq _

theorem taken_eq (l : BitVec 3) : m.taken l =
    if (irqOn m.base && m.pending l != 0#64) then some (firstIrq (m.pending l)) else none := rfl

/-! ### Taking an interrupt -/

theorem code_place (c : BitVec 4) : (0#58 ++ c ++ 0#2 : BitVec (58 + 4 + 2)) = c.zeroExtend 64 <<< 2 := by revert c; decide

theorem mstatusTrap_mpp (m : BitVec 64) (priv : BitVec 2) : (mstatusTrap m priv).extractLsb' 11 2 = priv := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ => simp [mstatusTrap]
  | 1, _ => simp [mstatusTrap]

theorem mstatusTrap_fixed (m : BitVec 64) (priv : BitVec 2) :
    mstatusTrap m priv &&& ~~~MSTATUS_FIELDS = m &&& ~~~MSTATUS_FIELDS := by
  have hp : ∀ p : BitVec 2, (p.zeroExtend 64 <<< 11) &&& ~~~MSTATUS_FIELDS = 0#64 := by decide
  unfold mstatusTrap
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_assoc m,
    show ~~~0x1888#64 &&& ~~~MSTATUS_FIELDS = ~~~MSTATUS_FIELDS by decide, hp,
    BitVec.shiftLeft_and_distrib, BitVec.and_assoc (m <<< 4),
    show 8#64 <<< 4 &&& ~~~MSTATUS_FIELDS = 0#64 by decide, BitVec.and_zero, BitVec.or_zero, BitVec.or_zero]

theorem handler_aligned (t : BitVec 64) (c : BitVec 4) : jumpMisaligned (irqHandler t c) = false := by
  rw [jumpMisaligned_eq_false_iff]
  have h1 : (t &&& ~~~3#64).toNat % 4 = 0 := by
    rw [← jumpMisaligned_eq_false_iff]; exact jumpMisaligned_mask t
  have h2 : (c.zeroExtend 64 <<< 2).toNat % 4 = 0 := by revert c; decide
  unfold irqHandler
  split
  · rw [BitVec.toNat_add]; omega
  · rw [BitVec.toNat_add, show (0#64).toNat = 0 from rfl]; omega

theorem enterIrq_legal {st : Stage3State} (c : BitVec 4) (h : CsrLegal st) (hpc : jumpMisaligned st.pc = false) :
    CsrLegal (enterIrq st c) :=
  ⟨(by decide : PRIV_M ≠ 2#2), by change (mstatusTrap st.mstatus st.privMode).extractLsb' 11 2 ≠ _; rw [mstatusTrap_mpp]; exact h.priv,
    (mstatusTrap_fixed _ _).trans h.mstatus, h.mtvec, hpc, h.satp, h.pmpcfg, h.pmpaddr, h.aux⟩

/-- **An interrupt is taken in one cycle.** -/
theorem take_cycle (h : Rel (inner s) m.base) (hp : (inner s).reg .phase = Core64.Phase.fetch) (hl : CsrLegal m.base)
    (ha : jumpMisaligned m.base.pc = false) (hh : m.base.halted = false) (ht : vali s .take = 1#1) {c : BitVec 4}
    (hc : vali s .code = c) :
    Sync (inner (coreIrq.step s)) (enterIrq m.base c) ∧ Core64.tx (inner s) = [] := by
  obtain ⟨_, p2, p3⟩ := Core64.phase_fetch hp
  have pt := Core64.no_trap_phase (s := inner s) (by rw [hp]; decide)
  obtain ⟨i1, i2, i3, _⟩ := Core64.idle p2 (Core64.not_late p3 (by rw [hp]; decide)) pt
  have on {w : Nat} (x y : BitVec w) : (if coreIrq.settle s .take = 1#1 then x else y) = x := by
    rw [show coreIrq.settle s .take = 1#1 from ht]; rfl
  have on2 {w : Nat} (x y : BitVec w) : (if coreIrq.settle s .take ||| coreIrq.settle s .wake = 1#1 then x else y) = x := by
    rw [show coreIrq.settle s .take = 1#1 from ht, Core64.one_or]; rfl
  refine ⟨⟨⟨?_, fun r h0 => ?_, fun a hd => ?_, fun k => ?_, on _ _⟩, ?_, fun _ => on2 _ _, enterIrq_legal c hl ha,
    handler_aligned _ _⟩, i3⟩
  · refine (on _ _).trans ?_
    change ((inner s).reg (.csr .mtvec) &&& ~~~3#64) + (if ((inner s).reg (.csr .mtvec)).extractLsb' 0 1 = 1#1 then
      (0#58 ++ vali s .code ++ 0#2 : BitVec (58 + 4 + 2)) else 0#64) = _
    rw [hc, h.csr, Core64.bit_eq, ofBool_ite, code_place c]
    rfl
  · refine (step_regs r).trans ?_
    rw [i2, ite_eq_right (fun x => absurd x.1 (by decide))]
    exact h.regs r h0
  · exact (step_ram a).trans ((Core64.step_ram_same i1 a).trans (h.ram a hd))
  · refine (on _ _).trans ?_
    cases k
    case mepc => exact h.pc
    case mcause => change (1#1 ++ 0#59 ++ vali s .code : BitVec 64) = _; rw [hc]; rfl
    case mtval => rfl
    case mstatus =>
      change ((inner s).reg (.csr .mstatus) &&& ~~~0x1888#64) ||| ((inner s).reg .priv).zeroExtend 64 <<< 11 |||
        ((inner s).reg (.csr .mstatus) &&& 8#64) <<< 4 = _
      rw [h.csr, h.priv]; rfl
    case pmpaddr i => revert i; apply fin8 <;> exact h.csr _
    all_goals exact h.csr _
  · refine (on2 _ _).trans ?_
    change _ = if m.base.halted then _ else _; rw [hh]; rfl

/-! ### After `wfi` -/

/-- Waking up changes nothing but the phase. -/
theorem wake_cycle (h : Sync (inner s) m.base) (hh : m.base.halted = true) (hw : vali s .wake = 1#1) :
    Sync (inner (coreIrq.step s)) { m.base with halted := false } := by
  have hp : (inner s).reg .phase = Core64.Phase.halted := by rw [h.phase, hh]; rfl
  have r := (Core64.stopped_stays hp h.rel).2.1
  have ha := access_off (s := s) (by rw [hp]; decide)
  have ht : coreIrq.settle s .take = 0#1 := by
    have := take_view (s := s)
    rw [Core64.begins_eq, show Core64.val (inner s) .inFetch = 0#1 from by
      rw [Core64.val_eq]; change BitVec.ofBool ((inner s).reg .phase == Core64.Phase.fetch) = _; rw [hp]; rfl,
      BitVec.zero_and, BitVec.zero_and] at this
    exact this
  have on2 {w : Nat} (x y : BitVec w) : (if coreIrq.settle s .take ||| coreIrq.settle s .wake = 1#1 then x else y) = x := by
    rw [show coreIrq.settle s .wake = 1#1 from hw, ht]; rfl
  refine ⟨⟨?_, fun i h0 => ?_, fun a hd => (step_ram a).trans (r.ram a hd), fun k => ?_, ?_⟩,
    on2 _ _, fun _ => on2 _ _, h.legal, h.pc⟩
  · exact (mux_off ht _ _).trans ((eval_core' (Core64.next .pc)).trans r.pc)
  · refine (step_regs i).trans ?_
    rw [show vali s .access = 0#1 from ha]
    exact r.regs i h0
  · refine (mux_off ht _ _).trans ((eval_core' (Core64.next (.csr k))).trans ((r.csr k).trans ?_))
    cases k
    case pmpaddr i => revert i; apply fin8 <;> rfl
    all_goals rfl
  · exact (mux_off ht _ _).trans ((eval_core' (Core64.next .priv)).trans r.priv)

/-! ### Ordinary cycles -/

theorem decode_csr {w : BitVec 32} (st : Stage3State) (h : w.extractLsb' 0 7 = 0b1110011#7)
    (h0 : w.extractLsb' 12 3 ≠ 0#3) (h4 : w.extractLsb' 12 3 ≠ 4#3) :
    ∃ a, csrAccessOf st (decodeStage3 w) = some a ∧ a.csr = w.extractLsb' 20 12 := by
  have n (c : BitVec 32) (hc : c.extractLsb' 12 3 = 0#3) : (w == c) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact h0 hc
  have n1 := n encWfi (by decide); have n2 := n encMret (by decide); have n3 := n encEcall (by decide)
  have n4 := n encEbreak (by decide); have n5 := n encSret (by decide)
  unfold decodeStage3 decode
  simp only [h, n1, n2, n3, n4, n5, beq_eq_false_iff_ne.mpr h0, BitVec.reduceBEq, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  rcases Core64.f3_cases (w.extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
  · exact absurd h3 h0
  all_goals first
    | exact absurd h3 h4
    | (simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩)

theorem isCsr_view {s : State R M} (h : Core64.val s .isCsr = 1#1) : (s.reg .ir).extractLsb' 0 7 = 0b1110011#7 ∧
    (s.reg .ir).extractLsb' 12 3 ≠ 0#3 ∧ (s.reg .ir).extractLsb' 12 3 ≠ 4#3 ∧ Core64.val s .csrOk = 1#1 := by
  rw [Core64.val_eq] at h
  change BitVec.ofBool (Core64.val s .op == 0b1110011#7) &&& (Core64.oneOf (.ref (.wire .f3)) [1#3, 2#3, 3#3, 5#3, 6#3, 7#3] : Core64.E 1).eval s _ &&&
    Core64.val s .csrOk = 1#1 at h
  change BitVec.ofBool (Core64.val s .op == 0b1110011#7) &&& (BitVec.ofBool (Core64.val s .f3 == 1#3) ||| (BitVec.ofBool (Core64.val s .f3 == 2#3) |||
    (BitVec.ofBool (Core64.val s .f3 == 3#3) ||| (BitVec.ofBool (Core64.val s .f3 == 5#3) ||| (BitVec.ofBool (Core64.val s .f3 == 6#3) |||
      BitVec.ofBool (Core64.val s .f3 == 7#3)))))) &&&
    Core64.val s .csrOk = 1#1 at h
  rw [show Core64.val s .op = _ from Core64.op_val, show Core64.val s .f3 = _ from Core64.f3_val] at h
  have hx (x y z : BitVec 1) : x &&& y &&& z = 1#1 → x = 1#1 ∧ y = 1#1 ∧ z = 1#1 := by revert x y z; decide
  obtain ⟨h1, h2, h3⟩ := hx _ _ _ h
  rw [Core64.ofBool_eq_one, beq_iff_eq] at h1
  refine ⟨h1, ?_, ?_, h3⟩ <;> (intro e; rw [e] at h2; exact absurd h2 (by decide))

theorem csrOk_priv {s : State R M} (h : Core64.val s .csrOk = 1#1) (h' : (Core64.val s .csrNo).extractLsb' 8 2 = 3#2) :
    s.reg .priv = PRIV_M := by
  rw [Core64.val_eq] at h
  change ~~~BitVec.ofBool (BitVec.ult (s.reg .priv) (if BitVec.ofBool (Core64.val s .csrNo == CSR_SATP) &&& _ = 1#1 then PRIV_M else
    (Core64.val s .csrNo).extractLsb' 8 2)) &&& _ &&& _ = 1#1 at h
  rw [h', show PRIV_M = 3#2 from rfl, ite_self] at h
  have hx (x y z : BitVec 1) : ~~~x &&& y &&& z = 1#1 → x = 0#1 := by revert x y z; decide
  have := hx _ _ _ h
  revert this; generalize s.reg .priv = p; revert p; decide

/-- The wire `access` is 1 only for an instruction that the model finds to access `mie` or `mip`. -/
theorem no_access {st : Stage3State} (hi : irqAccess st = none) (h : (inner s).reg .phase = Core64.Phase.exec →
    fetchWord st = some ((inner s).reg .ir) ∧ (inner s).reg .priv = st.privMode) : coreIrq.settle s .access = 0#1 := by
  by_cases hp : (inner s).reg .phase = Core64.Phase.exec
  case neg => exact access_off hp
  obtain ⟨h1, h2⟩ := h hp
  have two (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
  rcases two (coreIrq.settle s .access) with hz | hz
  · exact hz
  exfalso
  have hv := (access_view (s := s)).symm.trans hz
  have hx (x y z : BitVec 1) : x &&& y &&& z = 1#1 → y = 1#1 ∧ z = 1#1 := by revert x y z; decide
  obtain ⟨c1, c2⟩ := hx _ _ _ hv
  obtain ⟨d1, d2, d3, d4⟩ := isCsr_view c1
  rw [BitVec.ofBool_or_ofBool, Core64.ofBool_eq_one, Core64.csrNo_val] at c2
  have hb : (Core64.val (inner s) .csrNo).extractLsb' 8 2 = 3#2 := by
    rw [Core64.csrNo_val]
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at c2
    rcases c2 with e | e <;> rw [e] <;> decide
  have e1 := csrOk_priv d4 hb
  obtain ⟨a, a1, a2⟩ := decode_csr st d1 d2 d3
  unfold irqAccess at hi
  rw [h1] at hi
  dsimp only at hi
  rw [a1] at hi
  dsimp only at hi
  rw [a2, c2, ← h2, e1] at hi
  cases hi

theorem run_add (a b : Nat) (lines : Nat → BitVec 3) (s : State RI M) :
    run (a + b) lines s = run b (fun i => lines (a + i)) (run a lines s) := by
  induction a generalizing lines s with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, run, ih, run]
    congr 1; funext i; congr 1; omega

theorem sent_add (a b : Nat) (lines : Nat → BitVec 3) (s : State RI M) :
    sent (a + b) lines s = sent a lines s ++ sent b (fun i => lines (a + i)) (run a lines s) := by
  induction a generalizing lines s with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, sent, ih, sent, List.append_assoc, run]
    congr 3; funext i; congr 1; omega

theorem runIrq_succ (n : Nat) (lines : Nat → BitVec 3) (m : IrqState) :
    runIrq (n + 1) lines m = stepIrq (lines n) (runIrq n lines m) := by
  induction n generalizing lines m with
  | zero => rfl
  | succ n ih => rw [runIrq, ih]; rfl

/-- What `c` ordinary cycles have done. -/
structure Ordinary (c : Nat) (lines : Nat → BitVec 3) (s : State RI M) : Prop where
  inner : inner (run c lines s) = Core64.core.run c (inner s)
  mie   : (run c lines s).reg .mie = s.reg .mie
  soft  : (run c lines s).reg .soft = s.reg .soft
  sent  : sent c lines s = Core64.sent c (Core64Irq.inner s)

theorem Ordinary.cons {c : Nat} {lines : Nat → BitVec 3} (h1 : coreIrq.settle (drive (lines 0) s) .take = 0#1)
    (h2 : coreIrq.settle (drive (lines 0) s) .wake = 0#1) (h3 : coreIrq.settle (drive (lines 0) s) .access = 0#1)
    (o : Ordinary c (fun i => lines (i + 1)) (coreIrq.step (drive (lines 0) s))) : Ordinary (c + 1) lines s := by
  have hi := inner_step' h1 h2 h3
  obtain ⟨k1, k2⟩ := regs_kept h3
  obtain ⟨o1, o2, o3, o4⟩ := o
  rw [hi] at o1 o4
  exact ⟨o1, o2.trans k1, o3.trans k2, congrArg (Core64.tx (Core64Irq.inner s) ++ ·) o4⟩

/-- Inside an instruction nothing happens about interrupts. -/
theorem inside_run {st : Stage3State} (hi : irqAccess st = none) : ∀ (c : Nat) (lines : Nat → BitVec 3) (s : State RI M),
    (∀ j, j < c → Inside st (Core64.core.run j (inner s))) → Ordinary c lines s
  | 0, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | c + 1, lines, s, h => by
    have h0 : Inside st (inner (drive (lines 0) s)) := h 0 (Nat.succ_pos _)
    have h1 : coreIrq.settle (drive (lines 0) s) .take = 0#1 := by
      have := take_view (s := drive (lines 0) s)
      rw [h0.begins, BitVec.zero_and] at this; exact this
    have h2 : coreIrq.settle (drive (lines 0) s) .wake = 0#1 := by
      have := wake_view (s := drive (lines 0) s)
      rw [beq_eq_false_iff_ne.mpr h0.phase] at this; exact this.trans BitVec.zero_and
    have h3 := no_access hi h0.exec
    refine .cons h1 h2 h3 (inside_run hi c _ _ fun j hj => ?_)
    rw [inner_step' h1 h2 h3]
    exact h (j + 1) (by omega)

/-! ### One step of the model -/

theorem SyncIrq.begins (h : SyncIrq s m) (hh : m.base.halted = false) :
    (inner s).reg .phase = Core64.Phase.fetch ∧ Core64.val (inner s) .begins = 1#1 := by
  have hp : (inner s).reg .phase = Core64.Phase.fetch := by rw [h.core.phase, hh]; rfl
  exact ⟨hp, by rw [Core64.begins_eq, (Core64.phase_fetch hp).1, h.core.phys hh]; rfl⟩

/-- The wire `take` is 1 exactly if the model takes an interrupt. -/
theorem SyncIrq.take (h : SyncIrq s m) (hh : m.base.halted = false) (l : BitVec 3) :
    vali (drive l s) .take = BitVec.ofBool (m.taken l).isSome := by
  rw [take_view, irqOn_eq (s := drive l s) (m := m) h.core.rel, somePend_eq (s := drive l s) (m := m) (l := l) h.soft h.mie rfl, inner_drive, (h.begins hh).2,
    BitVec.ofBool_and_ofBool, taken_eq]
  cases (irqOn m.base && m.pending l != 0#64) <;> rfl

/-- **An interrupt** that the model takes is taken in one cycle, before the next instruction starts. After this cycle the
    processor is at the handler. -/
theorem irq_taken (h : SyncIrq s m) (lines : Nat → BitVec 3) (hh : m.base.halted = false) {c : BitVec 4}
    (ht : m.taken (lines 0) = some c) :
    SyncIrq (run 1 lines s) { m with base := enterIrq m.base c } ∧ sent 1 lines s = [] := by
  have t : vali (drive (lines 0) s) .take = 1#1 := by rw [h.take hh, ht]; rfl
  have hc : vali (drive (lines 0) s) .code = c := by
    rw [code_eq (s := drive (lines 0) s) (m := m) (l := lines 0) h.soft h.mie rfl]
    rw [taken_eq] at ht
    split at ht
    · exact Option.some.inj ht
    · cases ht
  obtain ⟨a, b⟩ := take_cycle (s := drive (lines 0) s) h.core.rel (h.begins hh).1 h.core.legal h.core.pc hh t hc
  obtain ⟨k1, k2⟩ := regs_kept (access_off (s := drive (lines 0) s) (by rw [inner_drive, (h.begins hh).1]; decide))
  exact ⟨⟨a, k1.trans h.mie, k2.trans h.soft⟩, (List.append_nil _).trans b⟩

/-- After `wfi` the processor waits, or gets ready for the next instruction if an enabled interrupt is pending. -/
theorem irq_halted (h : SyncIrq s m) (lines : Nat → BitVec 3) (hh : m.base.halted = true) :
    SyncIrq (run 1 lines s) (stepIrq (lines 0) m) ∧ sent 1 lines s = [] := by
  have hp : (inner s).reg .phase = Core64.Phase.halted := by rw [h.core.phase, hh]; rfl
  have ha := access_off (s := drive (lines 0) s) (by rw [inner_drive, hp]; decide)
  obtain ⟨k1, k2⟩ := regs_kept ha
  obtain ⟨x1, x2, x3⟩ := Core64.stopped_stays hp h.core.rel
  have w := wake_view (s := drive (lines 0) s)
  rw [somePend_eq (s := drive (lines 0) s) (m := m) (l := lines 0) h.soft h.mie rfl, inner_drive, hp] at w
  refine ⟨?_, (List.append_nil _).trans x3⟩
  unfold stepIrq
  rw [ite_eq_left hh]
  cases hz : m.pending (lines 0) == 0#64
  · rw [bne, hz] at w
    exact ⟨wake_cycle (s := drive (lines 0) s) h.core hh w, k1.trans h.mie, k2.trans h.soft⟩
  · rw [bne, hz] at w
    have ht : coreIrq.settle (drive (lines 0) s) .take = 0#1 := by
      have := take_view (s := drive (lines 0) s)
      rw [Core64.begins_eq, inner_drive, show Core64.val (inner s) .inFetch = 0#1 from by
        rw [Core64.val_eq]; change BitVec.ofBool ((inner s).reg .phase == Core64.Phase.fetch) = _; rw [hp]; rfl,
        BitVec.zero_and, BitVec.zero_and] at this
      exact this
    refine ⟨?_, k1.trans h.mie, k2.trans h.soft⟩
    change Sync (inner (coreIrq.step (drive (lines 0) s))) m.base
    rw [inner_step' ht w ha]
    exact ⟨x2, by rw [hh]; exact x1, fun x => (by rw [hh] at x; cases x), h.core.legal, h.core.pc⟩

/-- **One step of the model** takes the processor at most 75 cycles, for all values of the lines. The model sees the lines of the
    first of these cycles. -/
theorem irq_step (h : SyncIrq s m) (lines : Nat → BitVec 3) : ∃ c, 1 ≤ c ∧ c ≤ 75 ∧
    SyncIrq (run c lines s) (stepIrq (lines 0) m) ∧
    (stepIrq (lines 0) m).base.uartTx = m.base.uartTx ++ sent c lines s := by
  cases hh : m.base.halted
  case true =>
    obtain ⟨a, b⟩ := irq_halted h lines hh
    refine ⟨1, Nat.le_refl _, by decide, a, ?_⟩
    rw [b, List.append_nil]
    unfold stepIrq; rw [ite_eq_left hh]; split <;> rfl
  have e : stepIrq (lines 0) m = match m.taken (lines 0) with
    | some code => { m with base := enterIrq m.base code }
    | none => match irqAccess m.base with
      | some a => m.access (lines 0) a
      | none => { m with base := stepStage3 m.base } := by
    unfold stepIrq; rw [hh]; rfl
  rw [e]
  cases ht : m.taken (lines 0) with
  | some c =>
    obtain ⟨a, b⟩ := irq_taken h lines hh ht
    exact ⟨1, Nat.le_refl _, by decide, a, by rw [b, List.append_nil]; rfl⟩
  | none =>
    cases ha : irqAccess m.base with
    | some a =>
      obtain ⟨x, y⟩ := irq_access_step h lines hh ht ha
      refine ⟨3, by decide, by decide, x, ?_⟩
      rw [y, List.append_nil]
      exact Core64.writeReg3_uart _ _ _
    | none =>
      obtain ⟨c, c1, c2, hi, hs, hu⟩ := core_step_inside h.core hh
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' c1
      obtain ⟨p, _⟩ := h.begins hh
      have h1 : coreIrq.settle (drive (lines 0) s) .take = 0#1 := by
        have := h.take hh (lines 0); rw [ht] at this; exact this
      have h2 : coreIrq.settle (drive (lines 0) s) .wake = 0#1 := by
        have := wake_view (s := drive (lines 0) s)
        rw [inner_drive, p] at this; exact this.trans BitVec.zero_and
      have h3 := access_off (s := drive (lines 0) s) (by rw [inner_drive, p]; decide)
      obtain ⟨o1, o2, o3, o4⟩ : Ordinary (d + 1) lines s := .cons h1 h2 h3 (inside_run ha d _ _ fun j hj => by
        rw [inner_step' h1 h2 h3]
        exact hi (j + 1) (Nat.succ_pos _) (by omega))
      exact ⟨d + 1, c1, c2, ⟨by rw [o1]; exact hs, o2.trans h.mie, o3.trans h.soft⟩, by rw [o4]; exact hu⟩

/-! ### Programs -/

/-- **Every number of steps**, from the same state. `t i` is the cycle in which step `i` of the model begins, and the model sees
    the lines of that cycle. -/
theorem irq_runs (h : SyncIrq s m) (lines : Nat → BitVec 3) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) ∧ ∀ n,
      SyncIrq (run (t n) lines s) (runIrq n (fun i => lines (t i)) m) ∧
      (runIrq n (fun i => lines (t i)) m).base.uartTx = m.base.uartTx ++ sent (t n) lines s := by
  let P (p : Nat × IrqState) : Prop := SyncIrq (run p.1 lines s) p.2 ∧ p.2.base.uartTx = m.base.uartTx ++ sent p.1 lines s
  have next (p : { p // P p }) : ∃ q : { p // P p }, p.1.1 < q.1.1 ∧ q.1.1 ≤ p.1.1 + 75 ∧
      q.1.2 = stepIrq (lines p.1.1) p.1.2 := by
    obtain ⟨⟨k, x⟩, h1, h2⟩ := p
    obtain ⟨c, c1, c2, c3, c4⟩ := irq_step h1 (fun i => lines (k + i))
    refine ⟨⟨(k + c, stepIrq (lines k) x), ?_, ?_⟩, by change k < k + c; omega, by change k + c ≤ k + 75; omega, rfl⟩
    · change SyncIrq (run (k + c) lines s) _; rw [run_add]; exact c3
    · change _ = m.base.uartTx ++ sent (k + c) lines s
      rw [sent_add, ← List.append_assoc, ← h2]; exact c4
  let f (p : { p // P p }) := Classical.choose (next p)
  have hf (p : { p // P p }) := Classical.choose_spec (next p)
  let g : Nat → { p // P p } := fun n => Nat.rec ⟨(0, m), h, (List.append_nil _).symm⟩ (fun _ => f) n
  have hg (n : Nat) : (g n).1.2 = runIrq n (fun i => lines (g i).1.1) m := by
    induction n with
    | zero => rfl
    | succ n ih => rw [runIrq_succ, ← ih]; exact (hf (g n)).2.2
  refine ⟨fun n => (g n).1.1, rfl, fun i => ⟨(hf (g i)).1, (hf (g i)).2.1⟩, fun n => ?_⟩
  rw [← hg n]
  exact (g n).2

/-- The state of the model for the contents of the memories. -/
def modelOf (s : State RI M) : IrqState := { base := Core64.modelOf (inner s) }

/-- **The processor with interrupts runs every program as the model does**, whatever happens on the three interrupt lines. After a
    reset, for all contents of the memory and of the register file and all values of the lines in every cycle, step `i` of
    the model begins in cycle `t i` of the processor, and the model sees the lines as they are in that cycle. Then both have
    the same program counter, registers, memory, control registers (`mie` and `mip` too) and mode, and have sent the same
    bytes. A step takes at most 75 cycles. -/
theorem core64_irq_correct (h : ∀ {w} (r : RI w), s.reg r = coreIrq.init r) (lines : Nat → BitVec 3) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) ∧ ∀ n,
      SyncIrq (run (t n) lines s) (runIrq n (fun i => lines (t i)) (modelOf s)) ∧
      (runIrq n (fun i => lines (t i)) (modelOf s)).base.uartTx = sent (t n) lines s :=
  irq_runs (m := modelOf s) ⟨Core64.reset_sync fun r => h (.core r), h .mie, h .soft⟩ lines

/-! ### How soon an interrupt is taken -/

/-- Some step of the model begins in one of the 75 cycles from `k` on. -/
theorem boundary {t : Nat → Nat} (h0 : t 0 = 0) (ht : ∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) (k : Nat) :
    ∃ i, k ≤ t i ∧ t i < k + 75 := by
  induction k with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨i, a, b⟩ := ih
    by_cases h : k = t i
    · exact ⟨i + 1, by have := ht i; omega, by have := ht i; omega⟩
    · exact ⟨i, by omega, by omega⟩

/-- **Response time.** After a reset, for every cycle `k`, a step of the model begins less than 75 cycles later, say in cycle `j`,
    with the model in a state `m`. If the machine is not waiting after `wfi` and an interrupt on the lines of cycle `j` is
    enabled in `m`, the processor is at its handler in cycle `j + 1`. -/
theorem irq_response (h : ∀ {w} (r : RI w), s.reg r = coreIrq.init r) (lines : Nat → BitVec 3) (k : Nat) :
    ∃ j m, k ≤ j ∧ j < k + 75 ∧ SyncIrq (run j lines s) m ∧ ∀ c, m.base.halted = false → m.taken (lines j) = some c →
      SyncIrq (run (j + 1) lines s) { m with base := enterIrq m.base c } := by
  obtain ⟨t, t0, t1, t2⟩ := core64_irq_correct h lines
  obtain ⟨i, a, b⟩ := boundary t0 t1 k
  refine ⟨t i, _, a, b, (t2 i).1, fun c hh hc => ?_⟩
  rw [run_add]
  exact (irq_taken (t2 i).1 (fun i' => lines (t i + i')) hh hc).1

end PhysProofSoC.Core64Irq
