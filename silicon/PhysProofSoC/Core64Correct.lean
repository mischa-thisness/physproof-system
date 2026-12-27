import PhysProofSoC.Core64Exec

/-!
# PhysProofSoC.Core64Correct — the processor runs programs as the ISA model does

`core64_correct` is the main result: after a reset, for every content of the memory and every number of instructions, the
circuit `core` goes through the states of `PhysProofISA.Stage3Isa.runStage3`. This holds for every program: the
processor has all modes, the memory protection and the address translation of the model.

What this does not say:

* The theorem is about the Lean description of the circuit. The Verilog is printed from it by `Module.verilog`, which is not
  verified; `silicon/scripts/core_lockstep.py` tests the result on programs.
* The model has no interrupts, and its counters count instructions, so the processor has the same.
* The model's `trapped` and `mmuWalks`, which record that an exception found no handler and how often addresses were
  translated, are for the reader of the model. The processor has nothing like them.
* Nothing is said about time below the level of a clock cycle, or about a chip. None has been made.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {s : State R M} {st : Stage3State}

/-! ### Fetch and decode -/

theorem rel_idle (h0 : val s .inFetch = 0#1) (h1 : val s .inExec = 0#1) (h2 : val s .late = 0#1)
    (h3 : val s .inTrap = 0#1) (hr : Rel s st) : Rel (core.step s) st := by
  obtain ⟨i1, i2, _, i4⟩ := idle h1 h2 h3
  exact (data_same hr.data (quiet_idle h0 h1 h3) i1 i2).rel (i4.trans hr.pc)

theorem phase_decode (h : s.reg .phase = Phase.decode) :
    val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

/-- PMP allows to run the instruction at the physical address `pa`. -/
abbrev fetchOk (st : Stage3State) (pa : BitVec 64) : Bool := pmpAllow8Range st st.privMode pa 4 (accessToPmpMask .exec)

/-- An aligned instruction is inside one page. -/
theorem word_inside {va pa : BitVec 64} (h : pa.extractLsb' 0 12 = va.extractLsb' 0 12) (ha : jumpMisaligned va = false) :
    pa.extractLsb' 12 1 ^^^ (pa + (3#3).zeroExtend 64).extractLsb' 12 1 = 0#1 := by
  have := low_mod h
  have := (jumpMisaligned_eq_false_iff va).mp ha
  rw [other_page, decide_eq_false (by rw [show (3#3).toNat = 3 from rfl]; omega)]; rfl

/-- **The cycle that reads an instruction** at the physical address `pa`. `st1` is the state of the model that belongs to the next
    cycle. -/
theorem fetch_cycle {st1 : Stage3State} (h : s.reg .phase = Phase.fetch) (hr : Rel s st) (h1 : Rel (core.step s) st1)
    (hl : CsrLegal st) (ha : jumpMisaligned st.pc = false) {pa : BitVec 64}
    (hp : s.reg .physical = 0#1 ∧ isDirect st = true ∧ pa = st.pc ∨ s.reg .physical = 1#1 ∧ (s.reg .pa).zeroExtend 64 = pa)
    (low : pa.extractLsb' 0 12 = st.pc.extractLsb' 0 12) :
    (fetchOk st pa = true → inDramRange pa 4 = true → (core.step s).reg .phase = Phase.decode ∧
      val (core.step s) .word = readU32 st.mem pa) ∧
    ((fetchOk st pa && inDramRange pa 4) = false → Trapped (core.step s) st1 (trap3 st1 CAUSE_FETCH_FAULT st.pc)) := by
  obtain ⟨p1, p2, p3⟩ := phase_fetch h
  obtain ⟨w1, w2⟩ := not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)
  have hds : val s .dataSide = BitVec.ofBool (MemAccess.exec != .exec) := by
    rw [dataSide_eq, p2, w1, w2, BitVec.or_zero, BitVec.zero_and]; rfl
  have hv : val s .vaddr = st.pc := by
    rw [val_eq]; change (if val s .dataSide = 1#1 then _ else s.reg .pc) = _; rw [hds, hr.pc]; rfl
  have hn : val s .needWalk = 0#1 := by
    rcases hp with ⟨hq, hd, _⟩ | ⟨hq, _⟩
    · rw [needWalk_view hr hl.satp hds w1 (by rw [p1]; exact one_or _) hq]
      change BitVec.ofBool (!isDirect st) = _; rw [hd]; rfl
    · rw [needWalk_eq, hq]; simp
  have hsw := startWalk_zero hn
  have hadd : val s .addr = pa := by
    rw [val_eq]; change (if s.reg .physical = 1#1 then (s.reg .pa).zeroExtend 64 else val s .vaddr) = _
    rcases hp with ⟨hq, _, rfl⟩ | ⟨hq, he⟩
    · rw [hq, hv]; rfl
    · rw [hq]; exact he
  have hsz : val s .size = 3#3 := by
    rw [val_eq]; change (if val s .inWalk = 1#1 then _ else if val s .inExec = 1#1 then _ else 3#3) = _; rw [w1, p2]; rfl
  have hx : val s .crosses = 0#1 := by rw [crosses_eq, hadd, hsz, word_inside low ha, BitVec.and_zero]
  have hw : Wants s st.privMode (accessToPmpMask .exec) := by
    constructor
    · exact accPriv_view (acc := .exec) hr hds w1
    · intro c
      rw [p1]
      change c.extractLsb' 2 1 = _
      revert c; decide
  have hok : val s .permitted &&& val s .inRam = BitVec.ofBool (fetchOk st pa && inDramRange pa 4) := by
    rw [permitted_eq hr hx hn hw hadd hsz (by decide), inRam_eq, inDramRange_eq (n := 3) (by decide), hadd, hsz,
      BitVec.ofBool_and_ofBool]; rfl
  have hph : (core.step s).reg .phase = if fetchOk st pa && inDramRange pa 4 then Phase.decode else Phase.trap := by
    change (if val s .startWalk = 1#1 then _ else if val s .inFetch = 1#1 then
      (if val s .permitted &&& val s .inRam = 1#1 then Phase.decode else Phase.trap) else _) = _
    rw [hsw, p1, hok, ofBool_ite]; rfl
  refine ⟨fun o1 o2 => ⟨by rw [hph, o1, o2]; rfl, ?_⟩, fun o => ?_⟩
  · have hb := banks_read (s := s) (s' := core.step s) (a := pa) (fun i => by rw [step_q, hadd]) (by
      change (val s .addr).extractLsb' 0 3 = _; rw [hadd])
    rw [inDramRange_eq (n := 3) (by decide), Bool.and_eq_true] at o2
    have hm (k : Fin 8) (hk : k.val ≤ 3) : val (core.step s) (.rbyte k) = st.mem (pa + BitVec.ofNat 64 k.val) := by
      rw [hb k]; exact hr.ram _ (inDram_between (by decide) hk o2.1 o2.2)
    rw [val_eq]
    change (val (core.step s) (.rbyte 3) ++ val (core.step s) (.rbyte 2) ++ val (core.step s) (.rbyte 1) ++
      val (core.step s) (.rbyte 0) : BitVec (8 + 8 + 8 + 8)) = _
    rw [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
      show pa + BitVec.ofNat 64 (0 : Fin 8).val = pa from BitVec.add_zero _]
    rfl
  · exact walk_trapped p2 h1 (by rw [hph, o]; rfl) (access_cause (acc := .exec) hds (fun x => absurd rfl x) (by rw [hn, w2]; rfl) hx) hv

/-- The cycle that reads the operands. -/
theorem decode_cycle (h : s.reg .phase = Phase.decode) (hh : st.halted = false) (hr : Rel s st) {w : BitVec 32}
    (hw : val s .word = w) : Ready (core.step s) st w ∧ tx s = [] := by
  obtain ⟨q1, q2, q3⟩ := phase_decode h
  replace q3 := not_late q3 (by rw [h]; decide)
  have qt := no_trap_phase (s := s) (by rw [h]; decide)
  obtain ⟨w1, w2⟩ := not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)
  have hdec : BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 := by rw [h]; rfl
  have rr (lo : Nat) : (next.readReg lo).eval s (core.settle s) = readReg3 st ((val s .word).extractLsb' lo 5) := by
    change (if BitVec.ofBool ((val s .word).extractLsb' lo 5 == 0#5) = 1#1 then 0#64 else
      s.mem .regs ((val s .word).extractLsb' lo 5)) = _
    unfold readReg3
    cases hz : (val s .word).extractLsb' lo 5 == 0#5
    · exact hr.regs _ (beq_eq_false_iff_ne.mp hz)
    · rfl
  refine ⟨⟨?_, ?_, hh, rel_idle q1 q2 q3 qt hr, ?_, ?_, ?_⟩, (idle q2 q3 qt).2.2.1⟩
  · rw [idle_phase q1 q2 (by rw [h]; decide), hdec]; rfl
  · change val s .startWalk ||| val s .inWalk ||| val s .inEntry = _
    rw [(idle_stays q1 q2).2, w1, w2]; rfl
  · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then val s .word else _) = _
    rw [hdec, hw]; rfl
  · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then (next.readReg 15).eval s (core.settle s) else _) = _
    rw [hdec, rr, hw]; rfl
  · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then (next.readReg 20).eval s (core.settle s) else _) = _
    rw [hdec, rr, hw]; rfl

/-! ### One instruction -/

/-- The processor and the model are at the same point: program counter, registers, memory, control registers and mode are
    equal, and the processor is about to fetch the next instruction, or both have stopped at `wfi`. -/
structure Sync (s : State R M) (st : Stage3State) : Prop where
  rel   : Rel s st
  phase : s.reg .phase = if st.halted then Phase.halted else Phase.fetch
  phys  : st.halted = false → s.reg .physical = 0#1
  /-- The control registers of the model have legal values. -/
  legal : CsrLegal st
  /-- The program counter is a multiple of 4. -/
  pc    : jumpMisaligned st.pc = false

theorem translate_fetch (hl : CsrLegal st) (ha : jumpMisaligned st.pc = false) : translateStage3 st st.pc 4 .exec =
    match place st st.pc .exec with
    | .ok pa => if fetchOk st pa then .ok pa else .accessFault
    | .pageFault => .pageFault
    | .accessFault => .accessFault
    | .misaligned => .misaligned := by
  have hc : crossesPageSv39 st st.pc 4 = false := by
    have := (jumpMisaligned_eq_false_iff st.pc).mp ha
    unfold crossesPageSv39
    rw [decide_eq_false (by omega), Bool.and_false]
  rw [translate_eq hl.satp, hc]; rfl

/-- What the model does if the instruction cannot be fetched. -/
theorem step_fetch_fault {stf : Stage3State} (hh : st.halted = false) (hf : bumpWalk (counted st) = stf) :
    (translateStage3 stf st.pc 4 .exec = .pageFault → stepStage3 st = trap3 stf CAUSE_FETCH_PAGE_FAULT st.pc) ∧
    (translateStage3 stf st.pc 4 .exec = .accessFault → stepStage3 st = trap3 stf CAUSE_FETCH_FAULT st.pc) ∧
    (∀ pa, translateStage3 stf st.pc 4 .exec = .ok pa → inDramRange pa 4 = false →
      stepStage3 st = trap3 stf CAUSE_FETCH_FAULT st.pc) := by
  have hs : st.stopped = false := hh
  refine ⟨fun e => ?_, fun e => ?_, fun pa e e' => ?_⟩ <;> unfold stepStage3
  · simp only [hs, hf, e, Bool.false_eq_true, ↓reduceIte]
  · simp only [hs, hf, e, Bool.false_eq_true, ↓reduceIte]
  · simp only [hs, hf, e, e', Bool.false_eq_true, Bool.not_false, ↓reduceIte]

/-- The state of the model while the instruction runs differs from the one before only in its two counters. -/
theorem running (st : Stage3State) : ∃ k, bumpWalk (counted st) = { counted st with mmuWalks := k } := by
  unfold bumpWalk; split
  · exact ⟨_, rfl⟩
  · exact ⟨st.mmuWalks, rfl⟩

theorem Rel.walks {k : Nat} (h : Rel s st) : Rel s { st with mmuWalks := k } :=
  ⟨h.pc, h.regs, h.ram, fun c => (h.csr c).trans (by cases c <;> rfl), h.priv⟩

theorem Trapped.walks {k : Nat} {cause va : BitVec 64} (h : Trapped s st (trap3 st cause va)) :
    Trapped s { st with mmuWalks := k } (trap3 { st with mmuWalks := k } cause va) := by
  obtain ⟨a, b, c⟩ := h
  have e1 := congrArg Stage3State.mcause c
  have e2 := congrArg Stage3State.mtval c
  have m (x : Stage3State) (u v : BitVec 64) : (trap3 x u v).mcause = u ∧ (trap3 x u v).mtval = v := by
    obtain ⟨t, ht⟩ := trap3_view x u v; rw [ht]; exact ⟨rfl, rfl⟩
  rw [(m _ _ _).1, (m _ _ _).1] at e1
  rw [(m _ _ _).2, (m _ _ _).2] at e2
  exact ⟨a, b.walks, by rw [← e1, ← e2]⟩

theorem step_eq {k : Nat} (hh : st.halted = false) (hf : bumpWalk (counted st) = { counted st with mmuWalks := k }) {pa : BitVec 64}
    (ht : translateStage3 { counted st with mmuWalks := k } st.pc 4 .exec = .ok pa) (hd : inDramRange pa 4 = true) :
    stepStage3 st = s3ExecBody { counted st with mmuWalks := k } { counted st with mmuWalks := k } (readU32 st.mem pa)
      (decodeStage3 (readU32 st.mem pa)) :=
  stepStage3_eq_execBody st _ pa _ hh hf ht hd rfl

/-- A cycle of fetch and decode after the first one. -/
def Front (s : State R M) : Prop :=
  Walks s ∨ s.reg .phase = Phase.fetch ∧ s.reg .physical = 1#1 ∨ s.reg .phase = Phase.decode

/-- What has happened `t` cycles after the translation of the program counter has ended: the instruction and its operands are in
    place, or the processor is at the exception of the model. -/
def Fetched (s : State R M) (st : Stage3State) (k t : Nat) : Prop :=
  (∃ pa, translateStage3 { counted st with mmuWalks := k } st.pc 4 .exec = .ok pa ∧ inDramRange pa 4 = true ∧
    Ready (core.step (core.step (core.run t s))) { counted st with mmuWalks := k } (readU32 st.mem pa) ∧
    sent t s = [] ∧ tx (core.run t s) = [] ∧ tx (core.step (core.run t s)) = [] ∧ Calm (t + 2) s ∧
    ∀ j, 0 < j → j < t + 2 → Front (core.run j s)) ∨
  ((∀ pa, translateStage3 { counted st with mmuWalks := k } st.pc 4 .exec = .ok pa → inDramRange pa 4 = false) ∧
    Trapped (core.step (core.run t s)) { counted st with mmuWalks := k } (stepStage3 st) ∧
    sent t s = [] ∧ tx (core.run t s) = [] ∧ Calm (t + 1) s ∧ ∀ j, 0 < j → j < t + 1 → Front (core.run j s))

theorem last_fetch {k t : Nat} {pa : BitVec 64} {st0 : Stage3State} (hh : st.halted = false) (hpc : jumpMisaligned st.pc = false)
    (hf : bumpWalk (counted st) = { counted st with mmuWalks := k })
    (htr : translateStage3 { counted st with mmuWalks := k } st.pc 4 .exec = if fetchOk st pa then .ok pa else .accessFault)
    (low : pa.extractLsb' 0 12 = st.pc.extractLsb' 0 12) (ht : sent t s = []) (hm : Calm t s)
    (h1 : (core.run t s).reg .phase = Phase.fetch) (h2 : Rel (core.run t s) st0) (h3 : Rel (core.step (core.run t s)) (counted st))
    (h4 : tx (core.run t s) = []) (hl : CsrLegal st0) (e : st0.pc = st.pc) (e' : st0.mem = st.mem)
    (e'' : fetchOk st0 pa = fetchOk st pa)
    (hq : (core.run t s).reg .physical = 0#1 ∧ isDirect st0 = true ∧ pa = st0.pc ∨
      (core.run t s).reg .physical = 1#1 ∧ ((core.run t s).reg .pa).zeroExtend 64 = pa)
    (hw : ∀ j, 0 < j → j < t → Walks (core.run j s)) (hz : 0 < t → (core.run t s).reg .physical = 1#1) :
    Fetched s st k t := by
  have w1 : ∀ j, 0 < j → j < t + 1 → Front (core.run j s) := by
    intro j j0 j1
    by_cases hj : j < t
    · exact .inl (hw j j0 hj)
    · obtain rfl : j = t := by omega
      exact .inr (.inl ⟨h1, hz j0⟩)
  have w2 : (core.step (core.run t s)).reg .phase = Phase.decode → ∀ j, 0 < j → j < t + 2 → Front (core.run j s) := by
    intro hd j j0 j1
    by_cases hj : j < t + 1
    · exact w1 j j0 hj
    · obtain rfl : j = t + 1 := by omega
      exact .inr (.inr (by rw [run_add t 1]; exact hd))
  clear hw hz
  have hm1 : Calm (t + 1) s := hm.add (.one (no_store (by rw [h1]; decide)))
  have hm2 (x : (core.step (core.run t s)).reg .phase = Phase.decode) : Calm (t + 2) s :=
    hm.add (.two (by rw [h1]; decide) (by rw [x]; decide))
  unfold Fetched
  generalize core.run t s = s1 at h1 h2 h3 h4 hq hm2 w2 ⊢
  obtain ⟨_, m2, m3⟩ := step_fetch_fault hh hf
  obtain ⟨c1, c2⟩ := fetch_cycle h1 h2 h3 hl (by rw [e]; exact hpc) hq (by rw [e]; exact low)
  rw [e''] at c1 c2
  rw [e'] at c1
  rw [e] at c2
  cases o1 : fetchOk st pa
  · rw [o1] at htr
    refine .inr ⟨fun _ x => (by rw [htr] at x; cases x), ?_, ht, h4, hm1, w1⟩
    rw [m2 htr]
    exact (c2 (by rw [o1]; rfl)).walks
  · rw [o1] at htr
    cases o2 : inDramRange pa 4
    · refine .inr ⟨fun _ x => (by rw [htr] at x; cases x; exact o2), ?_, ht, h4, hm1, w1⟩
      rw [m3 pa htr o2]
      exact (c2 (by rw [o1, o2]; rfl)).walks
    · obtain ⟨d1, d2⟩ := c1 o1 o2
      obtain ⟨d3, d4⟩ := decode_cycle (st := { counted st with mmuWalks := k }) d1 hh h3.walks d2
      exact .inl ⟨pa, htr, o2, d3, ht, h4, d4, hm2 d1, w2 d1⟩

/-- **Fetch and decode** give what the model gives, `transTime` cycles for the translation of the program counter included. -/
theorem fetched (h : s.reg .phase = Phase.fetch) (hq : s.reg .physical = 0#1) (hr : Rel s st) (hl : CsrLegal st)
    (ha : jumpMisaligned st.pc = false) (hh : st.halted = false) {k : Nat}
    (hf : bumpWalk (counted st) = { counted st with mmuWalks := k }) :
    Fetched s st k (transTime (counted st) st.pc .exec) := by
  have htr : translateStage3 { counted st with mmuWalks := k } st.pc 4 .exec =
      match place (counted st) st.pc .exec with
      | .ok pa => if fetchOk st pa then .ok pa else .accessFault
      | .pageFault => .pageFault
      | .accessFault => .accessFault
      | .misaligned => .misaligned :=
    translate_fetch (st := { counted st with mmuWalks := k }) hl ha
  obtain ⟨m1, m2, _⟩ := step_fetch_fault hh hf
  cases hd : isDirect st
  · have e := fetch_translates h hq hr hl hd
    revert e
    generalize transTime (counted st) st.pc .exec = t
    intro e
    cases hp : place (counted st) st.pc .exec with
    | ok pa =>
      rw [hp] at e htr
      obtain ⟨a, m, b, w⟩ := e
      obtain ⟨_, f2, _, f4⟩ := fetch_rel b.phase b.rel
      exact last_fetch hh ha hf htr (place_low hp) a m b.phase b.rel (f2 b.phys) f4 hl rfl rfl rfl (.inr ⟨b.phys, b.pa⟩) w (fun _ => b.phys)
    | pageFault =>
      rw [hp] at e htr
      obtain ⟨a, m, b, w⟩ := e
      rw [sent_add, List.append_eq_nil_iff, sent, sent, List.append_nil] at a
      refine .inr ⟨fun _ x => (by rw [htr] at x; cases x), ?_, a.1, a.2, m, fun j j0 j1 => .inl (w j j0 j1)⟩
      rw [m1 htr]; rw [run_add] at b; exact b.walks
    | accessFault =>
      rw [hp] at e htr
      obtain ⟨a, m, b, w⟩ := e
      rw [sent_add, List.append_eq_nil_iff, sent, sent, List.append_nil] at a
      refine .inr ⟨fun _ x => (by rw [htr] at x; cases x), ?_, a.1, a.2, m, fun j j0 j1 => .inl (w j j0 j1)⟩
      rw [m2 htr]; rw [run_add] at b; exact b.walks
    | misaligned => rw [hp] at e; exact e.elim
  · have hd' : isDirect (counted st) = true := hd
    have ht : transTime (counted st) st.pc .exec = 0 := by unfold transTime; rw [hd']; rfl
    have hp : place (counted st) st.pc .exec = .ok st.pc := by unfold place; rw [hd']; rfl
    obtain ⟨f1, _, _, f4⟩ := fetch_rel h hr
    rw [ht]
    rw [hp] at htr
    exact last_fetch (t := 0) hh ha hf htr rfl rfl .zero h hr (f1 hq) f4 hl rfl rfl rfl (.inl ⟨hq, hd, rfl⟩)
      (fun _ a b => absurd a (by omega)) (fun x => absurd x (by decide))

/-- The instruction that the model runs in `st`, if it can be fetched. -/
def instruction (st : Stage3State) : Option Stage3Instr :=
  match translateStage3 (bumpWalk (counted st)) st.pc 4 .exec with
  | .ok pa => if inDramRange pa 4 then some (decodeStage3 (readU32 st.mem pa)) else none
  | _ => none

/-- A cycle inside the instruction that the model runs in `st`. It is not the first cycle of an instruction, and the processor has
    not stopped. In the phase `exec` it has the word at the program counter, and the mode is still the one of `st`. -/
structure Within (st : Stage3State) (s : State R M) : Prop where
  begins : val s .begins = 0#1
  phase  : s.reg .phase ≠ Phase.halted
  exec   : s.reg .phase = Phase.exec → (∃ pa, translateStage3 (bumpWalk (counted st)) st.pc 4 .exec = .ok pa ∧
    inDramRange pa 4 = true ∧ s.reg .ir = readU32 st.mem pa) ∧ s.reg .priv = st.privMode

theorem within_of {p : BitVec 4} (h : s.reg .phase = p) (h1 : p ≠ Phase.fetch) (h2 : p ≠ Phase.halted) (h3 : p ≠ Phase.exec) :
    Within st s := by
  subst h
  refine ⟨?_, h2, fun e => absurd e h3⟩
  rw [begins_eq, show val s .inFetch = 0#1 from ?_, BitVec.zero_and]
  rw [val_eq]; change BitVec.ofBool (s.reg .phase == Phase.fetch) = _; rw [beq_eq_false_iff_ne.mpr h1]; rfl

theorem Walks.within (h : Walks s) : Within st s := by
  rcases h with h | h <;> exact within_of h (by decide) (by decide) (by decide)

theorem Front.within (h : Front s) : Within st s := by
  rcases h with h | ⟨h, hq⟩ | h
  · exact h.within
  · refine ⟨by rw [begins_eq, hq]; exact BitVec.and_zero, by rw [h]; decide, fun e => absurd (h.symm.trans e) (by decide)⟩
  · exact within_of h (by decide) (by decide) (by decide)

/-- One more cycle. -/
theorem within_snoc {n : Nat} (h : ∀ j, 0 < j → j < n → Within st (core.run j s)) (hn : Within st (core.run n s)) (j : Nat)
    (j0 : 0 < j) (j1 : j < n + 1) : Within st (core.run j s) := by
  by_cases hj : j < n
  · exact h j j0 hj
  · obtain rfl : j = n := by omega
    exact hn

/-- What the processor does in one step of the model: the state after `c` cycles. -/
structure Did (s : State R M) (st st' : Stage3State) (c : Nat) : Prop where
  rel   : Rel (core.run c s) st'
  phase : (core.run c s).reg .phase = if st'.halted then Phase.halted else Phase.fetch
  phys  : st'.halted = false → (core.run c s).reg .physical = 0#1
  sent  : st'.uartTx = st.uartTx ++ sent c s
  once  : Once c s
  within : ∀ j, 0 < j → j < c → Within st (core.run j s)

theorem trap_did {t : Nat} {st0 st' : Stage3State} (x : Trapped (core.run (t + 1) s) st0 st') (y : sent (t + 1) s = []) (m : Calm t s)
    (hu : st0.uartTx = st.uartTx) (hp : st0.halted = false) (hw : ∀ j, 0 < j → j < t + 1 → Within st (core.run j s)) :
    Did s st st' (t + 2) := by
  obtain ⟨c1, c2, c3⟩ := trap_cycle x
  have xo := x.out
  have hh : st'.halted = false := by rw [xo, trap3_halted]; exact hp
  refine ⟨by rw [run_add (t + 1) 1]; exact c2, by rw [run_add (t + 1) 1, hh]; exact c1, fun _ => ?_, ?_,
    m.last2 (by rw [x.phase]; decide), within_snoc hw (within_of x.phase (by decide) (by decide) (by decide))⟩
  · rw [run_add (t + 1) 1]; exact phys_fetch (by rw [x.phase]; decide) (by rw [x.phase]; decide) c1
  · rw [sent_add (t + 1) 1, y, sent, sent, c3, xo, trap3_uart, hu]; exact (List.append_nil _).symm

theorem outcome_did {t : Nat} {st0 st' : Stage3State} (y : sent t s = []) (m : Calm t s) (hu : st0.uartTx = st.uartTx)
    (hp : st0.halted = false) (o : Outcome (core.run t s) st0 st') (hw : ∀ j, 0 < j → j < t + 1 → Within st (core.run j s)) :
    ∃ c, t + 1 ≤ c ∧ c ≤ t + 2 ∧ Did s st st' c := by
  have r1 : core.run (t + 1) s = core.step (core.run t s) := by rw [run_add]; rfl
  have r2 : core.run (t + 2) s = core.step (core.step (core.run t s)) := by rw [run_add]; rfl
  have s1 : sent (t + 1) s = tx (core.run t s) := by rw [sent_add, y, sent, sent]; exact List.append_nil _
  cases o with
  | went x xp =>
    refine ⟨t + 1, Nat.le_refl _, by omega, by rw [r1]; exact x.rel, by rw [r1, xp]; exact x.phase, fun _ => ?_, ?_, m.last, hw⟩
    · rw [r1]; exact phys_fetch (by rw [x.exec]; decide) (by rw [x.exec]; decide) x.phase
    · rw [s1, ← hu]; exact x.sent
  | loaded x1 y1 y2 x2 xr xu xp =>
    refine ⟨t + 2, by omega, Nat.le_refl _, by rw [r2]; exact xr, by rw [r2, xp]; exact x2, fun _ => ?_, ?_,
      m.last2 (by rw [r1, x1]; decide), within_snoc hw (within_of (p := Phase.mem) (by rw [r1]; exact x1) (by decide) (by decide) (by decide))⟩
    · rw [r2]; exact phys_fetch (by rw [x1]; decide) (by rw [x1]; decide) x2
    · rw [sent_add (t + 1) 1, s1, y1, r1, sent, sent, y2, xu, hu]; exact (List.append_nil _).symm
  | halted x xr xh xu xt =>
    refine ⟨t + 1, Nat.le_refl _, by omega, by rw [r1]; exact xr, by rw [r1, xh]; exact x, fun e => ?_, ?_, m.last, hw⟩
    · rw [xh] at e; cases e
    · rw [s1, xt, xu, hu]; exact (List.append_nil _).symm
  | trapped x xt xu xp =>
    exact ⟨t + 2, by omega, Nat.le_refl _, trap_did (by rw [r1]; exact x) (by rw [s1, xt]) m (xu.trans hu) (xp.trans hp) hw⟩

/-- **One instruction**, from the state after its translation, fetch and decode. -/
theorem did_step (h : Sync s st) (hh : st.halted = false) :
    ((∀ i, instruction st = some i → support i ≠ .mulDiv) → ∃ c, 2 ≤ c ∧ c ≤ 18 ∧ Did s st (stepStage3 st) c) ∧
    (∀ i, instruction st = some i → support i = .mulDiv →
      Did s st (stepStage3 st) (transTime (counted st) st.pc .exec + 68) ∧
      (stepStage3 st).halted = false ∧ sent (transTime (counted st) st.pc .exec + 68) s = []) := by
  obtain ⟨k, hf⟩ := running st
  have hp : s.reg .phase = Phase.fetch := by rw [h.phase, hh]; rfl
  have F := fetched hp (h.phys hh) h.rel h.legal h.pc hh hf
  have ht := transTime_le (counted st) st.pc .exec
  unfold instruction
  rw [hf]
  generalize transTime (counted st) st.pc .exec = t at F ht ⊢
  unfold Fetched at F
  generalize hk : ({ counted st with mmuWalks := k } : Stage3State) = stf at F hf ⊢
  have fu : stf.uartTx = st.uartTx := by rw [← hk]
  have fh : stf.halted = false := by rw [← hk]; exact hh
  have fl : CsrLegal stf := by rw [← hk]; exact h.legal
  have fp : stf.privMode = st.privMode := by rw [← hk]
  rcases F with ⟨pa, e1, e2, r, t1, t2, t3, m, tw⟩ | ⟨e1, x, t1, t2, m, tw⟩
  · have hq : stepStage3 st = s3ExecBody stf stf (readU32 st.mem pa) (decodeStage3 (readU32 st.mem pa)) := by
      subst hk; exact step_eq hh hf e1 e2
    have hx := exec_all r fl
    rw [Runs, r.ir, ← hq] at hx
    rw [e1]
    simp only [e2, ↓reduceIte, Option.some.injEq]
    have s2 : sent (t + 2) s = [] := by rw [sent_add, t1, List.nil_append]; exact two_quiet t2 t3
    have r2 : core.run (t + 2) s = core.step (core.step (core.run t s)) := by rw [run_add]; rfl
    rw [← r2] at hx r
    have w0 : ∀ j, 0 < j → j < t + 2 → Within st (core.run j s) := fun j j0 j1 => (tw j j0 j1).within
    have wx {s' : State R M} (a : s'.reg .ir = (core.run (t + 2) s).reg .ir) (b : s'.reg .priv = (core.run (t + 2) s).reg .priv)
        (c : s'.reg .phase = Phase.exec) : Within st s' :=
      ⟨by rw [begins_eq, (phase_exec c).1, BitVec.zero_and], by rw [c]; decide,
        fun _ => ⟨⟨pa, by rw [hf]; exact e1, e2, a.trans r.ir⟩, b.trans (r.rel.priv.trans fp)⟩⟩
    have w1 := within_snoc w0 (wx rfl rfl r.phase)
    constructor
    · intro hs
      cases hm : support (decodeStage3 (readU32 st.mem pa)) with
      | mulDiv => exact absurd hm (hs _ rfl)
      | quick =>
        rw [hm] at hx
        obtain ⟨j, j1, j2, j4, j3, jw⟩ := hx
        have m' := m.add j4
        rw [← run_add] at j3
        obtain ⟨c, c1, c2, c3⟩ := outcome_did (t := t + 2 + j) (st := st) (st0 := stf) (by rw [sent_add, s2, j2]; rfl) m' fu fh j3 fun i i0 i1 => by
          by_cases hi : i < t + 2 + 1
          · exact w1 i i0 hi
          · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show t + 2 ≤ i by omega)
            rw [run_add]
            rcases jw n (by omega) (by omega) with h | ⟨a, b, c⟩
            · exact h.within
            · exact wx b c a
        exact ⟨c, by omega, by omega, c3⟩
    · rintro _ rfl hm
      rw [hm] at hx
      obtain ⟨x1, x0, x2, x3, x4, x5, x7⟩ := hx
      rw [← run_add] at x1 x0 x2
      have x6 : sent (t + 2 + 66) s = [] := by rw [sent_add, s2, x3]; rfl
      have once : Once (t + 2 + 66) s := by
        refine ⟨t + 2, by omega, m, fun i i1 i2 a => ?_⟩
        -- The unit does not write to the RAM.
        have late : ∀ d, 0 < 66 - d → d ≤ 65 → ramByte (core.run (t + 2 + (66 - d)) s) a = ramByte (core.run (t + 2 + 66) s) a := by
          intro d d0 d1
          induction d with
          | zero => rfl
          | succ d ih =>
            rw [← ih (by omega) (by omega), show 66 - d = (66 - (d + 1)) + 1 by omega, ← Nat.add_assoc, run_add _ 1]
            refine (step_ram_same (no_store ?_) a).symm
            rw [run_add, x7 _ (by omega) (by omega)]; decide
        obtain ⟨d, rfl⟩ : ∃ d, i = t + 2 + (66 - d) := ⟨t + 2 + 66 - i, by omega⟩
        by_cases e : 66 - d = 0
        · omega
        · by_cases e' : d ≤ 65
          · exact late d (by omega) e'
          · omega
      rw [show t + 68 = t + 2 + 66 by omega]
      exact ⟨⟨x2, by rw [x5]; exact x1, fun _ => x0, by rw [x4, x6, fu]; exact (List.append_nil _).symm, once, fun i i0 i1 => by
        by_cases hi : i < t + 2 + 1
        · exact w1 i i0 hi
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show t + 2 ≤ i by omega)
          rw [run_add]
          exact within_of (x7 n (by omega) (by omega)) (by decide) (by decide) (by decide)⟩, x5, x6⟩
  · constructor
    · intro _
      exact ⟨t + 2, by omega, by omega, trap_did (st0 := stf) (by rw [run_add]; exact x) (by rw [sent_add, t1, sent, sent, t2]; rfl) (m.mono (Nat.le_succ _)) fu fh
        fun j j0 j1 => (tw j j0 j1).within⟩
    · intro i hi _
      exfalso
      split at hi
      · next pa hpa => rw [e1 pa hpa] at hi; cases hi
      · cases hi

theorem Did.sync {c : Nat} (d : Did s st (stepStage3 st) c) (h : Sync s st) : Sync (core.run c s) (stepStage3 st) :=
  ⟨d.rel, d.phase, d.phys, stepStage3_csrLegal st h.legal h.pc, stepStage3_pc_aligned st h.pc⟩

/-- A processor that has stopped changes nothing that a program can see, and sends nothing. -/
theorem stopped_stays (h : s.reg .phase = Phase.halted) (hr : Rel s st) :
    (core.step s).reg .phase = Phase.halted ∧ Rel (core.step s) st ∧ tx s = [] := by
  have hp : val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide
  obtain ⟨p1, p2, p3⟩ := hp
  have p4 := not_late p3 (by rw [h]; decide)
  have pt := no_trap_phase (s := s) (by rw [h]; decide)
  have hd : BitVec.ofBool (s.reg .phase == Phase.decode) = 0#1 := by rw [h]; rfl
  refine ⟨?_, rel_idle p1 p2 p4 pt hr, (idle p2 p4 pt).2.2.1⟩
  rw [idle_phase p1 p2 (by rw [h]; decide), hd, p4, pt, h]; rfl

/-- **One step of the model.** From the same state, the processor does in at most 75 cycles what the model does, exceptions and
    address translation included, and sends the same bytes. After `wfi` both stand still. In between, the RAM changes at most
    once (`Once`). -/
theorem core_window (h : Sync s st) :
    ∃ c, 1 ≤ c ∧ c ≤ 75 ∧ Sync (core.run c s) (stepStage3 st) ∧ (stepStage3 st).uartTx = st.uartTx ++ sent c s ∧ Once c s := by
  cases hh : st.halted
  · obtain ⟨d1, d2⟩ := did_step h hh
    by_cases hm : ∃ i, instruction st = some i ∧ support i = .mulDiv
    · obtain ⟨i, i1, i2⟩ := hm
      have := transTime_le (counted st) st.pc .exec
      obtain ⟨d, _⟩ := d2 i i1 i2
      exact ⟨_, by omega, by omega, d.sync h, d.sent, d.once⟩
    · obtain ⟨c, c1, c2, d⟩ := d1 fun i i1 i2 => hm ⟨i, i1, i2⟩
      exact ⟨c, by omega, by omega, d.sync h, d.sent, d.once⟩
  · have e : stepStage3 st = st := by
      have hs : st.stopped = true := hh
      unfold stepStage3; simp only [hs, ↓reduceIte]
    have hp : s.reg .phase = Phase.halted := by rw [h.phase, hh]; rfl
    obtain ⟨x1, x2, x3⟩ := stopped_stays hp h.rel
    rw [e]
    exact ⟨1, Nat.le_refl _, by decide, ⟨x2, by rw [hh]; exact x1, fun x => (by rw [hh] at x; cases x), h.legal, h.pc⟩,
      by rw [sent, sent, x3]; exact (List.append_nil _).symm, Calm.zero.last⟩

/-- **One step of the model.** From the same state, the processor does in at most 75 cycles what the model does, exceptions and
    address translation included, and sends the same bytes. After `wfi` both stand still. -/
theorem core_step (h : Sync s st) :
    ∃ c, 1 ≤ c ∧ c ≤ 75 ∧ Sync (core.run c s) (stepStage3 st) ∧ (stepStage3 st).uartTx = st.uartTx ++ sent c s := by
  obtain ⟨c, c1, c2, c3, c4, _⟩ := core_window h
  exact ⟨c, c1, c2, c3, c4⟩

/-- **A multiplication or division always finishes.** From the same state, with one of these instructions at the program
    counter, the processor needs exactly 68 cycles for the step of the model, and up to 7 more if the address of the instruction
    is translated. The operands have no influence on the time. It can neither stop nor trap there, and it sends nothing. -/
theorem core_muldiv (h : Sync s st) (hh : st.halted = false) {i : Stage3Instr} (hi : instruction st = some i)
    (hm : support i = .mulDiv) :
    Sync (core.run (transTime (counted st) st.pc .exec + 68) s) (stepStage3 st) ∧ (stepStage3 st).halted = false ∧
      sent (transTime (counted st) st.pc .exec + 68) s = [] := by
  obtain ⟨d, e⟩ := (did_step h hh).2 i hi hm
  exact ⟨d.sync h, e⟩

/-! ### Programs -/

/-- **Every number of instructions.** While the model does `n` steps, the processor does the same in at most `75 * n` cycles. -/
theorem core_runs (n : Nat) (h : Sync s st) :
    ∃ c, n ≤ c ∧ c ≤ 75 * n ∧ Sync (core.run c s) (runStage3 n st) ∧ (runStage3 n st).uartTx = st.uartTx ++ sent c s := by
  induction n generalizing s st with
  | zero => exact ⟨0, Nat.le_refl _, Nat.le_refl _, h, (List.append_nil _).symm⟩
  | succ n ih =>
    obtain ⟨c, c1, c2, h1, hu⟩ := core_step h
    obtain ⟨d, d1, d2, d3, d4⟩ := ih h1
    refine ⟨c + d, by omega, by omega, by rw [run_add]; exact d3, ?_⟩
    rw [sent_add, ← List.append_assoc, ← hu]; exact d4

/-! ### From reset -/

/-- The state of the model for the contents of the processor's memories: program counter at the reset address, M-mode,
    all other registers of the machine at their reset values. -/
def modelOf (s : State R M) : Stage3State := { regs := s.mem .regs, mem := ramByte s }

theorem reset_sync (h : ∀ {w} (r : R w), s.reg r = core.init r) : Sync s (modelOf s) where
  rel := ⟨h .pc, fun _ _ => rfl, fun _ _ => rfl, fun c => (h (.csr c)).trans (by
    cases c
    case pmpaddr i => revert i; apply fin8 <;> rfl
    all_goals rfl), h .priv⟩
  phase := h .phase
  phys _ := h .physical
  legal := csrLegal_reset [] [] []
  pc := (by decide : jumpMisaligned RESET_PC = false)

/-- **The processor runs every program as the model does.** After a reset, for all contents of the memory and of the
    register file and every number `n` of instructions, the processor has at most `75 * n` cycles later the program counter,
    registers, memory, control registers and mode of the model after `n` steps, and has sent the same bytes to the UART. An
    exception with the jump to its handler is a step. When the model has halted, after `wfi`, the processor has stopped. -/
theorem core64_correct (h : ∀ {w} (r : R w), s.reg r = core.init r) (n : Nat) :
    ∃ c, n ≤ c ∧ c ≤ 75 * n ∧ Sync (core.run c s) (runStage3 n (modelOf s)) ∧
      (runStage3 n (modelOf s)).uartTx = sent c s :=
  core_runs n (reset_sync h)

end PhysProofSoC.Core64
