import PhysProofSoC.Core64Exec

/-!
# PhysProofSoC.Core64Correct — the processor runs programs as the ISA model does

`core64_correct` is the main result: after a reset, for every content of the memory and every number of instructions, the
circuit `core` goes through the states of `PhysProofISA.Stage3Isa.runStage3`, or it stops for one of the reasons in `Stopped`.

What this does not say:

* The theorem is about the Lean description of the circuit. The Verilog is printed from it by `Module.verilog`, which is not
  verified; `silicon/scripts/core_lockstep.py` tests the result on programs.
* The processor has the three modes M, S and U and the memory protection of the model, but no address translation. If a
  program turns translation on for itself or for its data, the processor stops before the next instruction (`supported`), and
  the theorem says nothing about what the model does after that.
* The model has no interrupts, and its counters count instructions, so the processor has the same.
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

theorem phase_fetch (h : s.reg .phase = Phase.fetch) :
    val s .inFetch = 1#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

theorem phase_decode (h : s.reg .phase = Phase.decode) :
    val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

/-- The unit for multiplication and division rests outside its phase. -/
theorem not_late (h1 : val s .inMem = 0#1) (h2 : s.reg .phase ≠ Phase.mulDiv) : val s .late = 0#1 := by
  have : val s .inMulDiv = 0#1 := by
    rw [val_eq]; change BitVec.ofBool (s.reg .phase == Phase.mulDiv) = _; rw [beq_eq_false_iff_ne.mpr h2]; rfl
  rw [late_eq, h1, this, BitVec.zero_and]; rfl

theorem fetch_addr (h : s.reg .phase = Phase.fetch) : val s .addr = s.reg .pc := by
  rw [val_eq]; change (if val s .inExec = 1#1 then _ else s.reg .pc) = _; rw [(phase_fetch h).2.1]; rfl

theorem fetch_inRam (h : s.reg .phase = Phase.fetch) : val s .inRam = BitVec.ofBool (inDramRange (s.reg .pc) 4) := by
  have hs : val s .size = 3#3 := by
    rw [val_eq]; change (if val s .inExec = 1#1 then _ else 3#3) = _; rw [(phase_fetch h).2.1]; rfl
  rw [inRam_eq, inDramRange_eq (n := 3) (by decide), hs, fetch_addr h]; rfl

theorem no_trap_phase (h : s.reg .phase ≠ Phase.trap) : val s .inTrap = 0#1 := by
  rw [inTrap_eq, beq_eq_false_iff_ne.mpr h]; rfl

/-- The processor implements the mode of `st`, see `Direct`. -/
def supported (st : Stage3State) : Bool :=
  satpMode st.satp == SATP_MODE_BARE || effectivePriv st.privMode st.mstatus == PRIV_M

theorem supported_iff : supported st = true ↔ Direct st := by
  simp only [supported, Bool.or_eq_true, beq_iff_eq]; exact Iff.rfl

theorem unsupported_eq (hr : Rel s st) : val s .unsupported = BitVec.ofBool (!supported st) := by
  rw [val_eq]
  change ~~~BitVec.ofBool ((s.reg (.csr .satp)).extractLsb' 60 4 == 0#4) &&&
    ~~~BitVec.ofBool (wire.dataPriv.eval s (core.settle s) == PRIV_M) = _
  rw [hr.csr, dataPriv_eq hr, not_bool, not_bool, BitVec.ofBool_and_ofBool, ← Bool.not_or]; rfl

/-- The instruction can be fetched: PMP allows it and it lies in the memory. -/
def fetchable (st : Stage3State) : Bool :=
  pmpAllow8Range st st.privMode st.pc 4 (accessToPmpMask .exec) && inDramRange st.pc 4

theorem fetch_permitted (h : s.reg .phase = Phase.fetch) (hr : Rel s st) :
    val s .permitted &&& val s .inRam = BitVec.ofBool (fetchable st) := by
  have p2 := (phase_fetch h).2.1
  have hw : Wants s st.privMode (accessToPmpMask .exec) := by
    constructor
    · rw [val_eq]; change (if val s .inExec = 1#1 then _ else s.reg .priv) = _; rw [p2]; exact hr.priv
    · intro c
      rw [p2]
      change c.extractLsb' 2 1 = _
      revert c; decide
  have hs : val s .size = 3#3 := by
    rw [val_eq]; change (if val s .inExec = 1#1 then _ else 3#3) = _; rw [p2]; rfl
  rw [fetch_inRam h, permitted_eq hr hw ((fetch_addr h).trans hr.pc) hs (by decide), hr.pc, BitVec.ofBool_and_ofBool]
  rfl

theorem fetch_phase (h : s.reg .phase = Phase.fetch) (hr : Rel s st) : (core.step s).reg .phase =
    if supported st then (if fetchable st then Phase.decode else Phase.trap) else Phase.unsupported := by
  change (if val s .inFetch = 1#1 then (if val s .unsupported = 1#1 then Phase.unsupported else
    if val s .permitted &&& val s .inRam = 1#1 then Phase.decode else Phase.trap) else _) = _
  rw [(phase_fetch h).1, fetch_permitted h hr, unsupported_eq hr]
  cases supported st <;> cases fetchable st <;> rfl

/-- The model with the counters of one more step. -/
abbrev counted (st : Stage3State) : Stage3State := { st with mcycle := st.mcycle + 1 }

theorem count_one (n : Nat) (x : BitVec 64) : BitVec.ofNat 64 n + x + 1#64 = BitVec.ofNat 64 (n + 1) + x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The first cycle counts the instruction and changes nothing else that a program can see. -/
theorem fetch_rel (h : s.reg .phase = Phase.fetch) (hr : Rel s st) (hs : supported st = true) :
    Rel (core.step s) (counted st) ∧ tx s = [] := by
  obtain ⟨p1, p2, p3⟩ := phase_fetch h
  have pt := no_trap_phase (s := s) (by rw [h]; decide)
  obtain ⟨i1, i2, i3, i4⟩ := idle p2 (not_late p3 (by rw [h]; decide)) pt
  refine ⟨⟨i4.trans hr.pc, fun r h0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩, i3⟩
  · simp only [step_regs, i2, hr.regs r h0]; rfl
  · rw [step_ram_same i1, hr.ram a ha]
  · change (if val s .begins = 1#1 then (next.counted c).eval s (core.settle s) else _) = _
    rw [begins_eq, p1, unsupported_eq hr, hs]
    change (next.counted c).eval s (core.settle s) = _
    have c1 := hr.csr .cycle
    have c2 := hr.csr .instret
    cases c
    case cycle => change s.reg (.csr .cycle) + 1#64 = _; rw [c1]; exact count_one _ _
    case instret => change s.reg (.csr .instret) + 1#64 = _; rw [c2]; exact count_one _ _
    case pmpaddr i => revert i; apply fin8 <;> exact hr.csr _
    all_goals exact hr.csr _
  · change (if val s .inTrap = 1#1 then _ else if val s .inExec &&& _ = 1#1 then _ else if val s .inExec &&& _ = 1#1 then _
      else s.reg .priv) = _
    rw [pt, p2, BitVec.zero_and, BitVec.zero_and]; exact hr.priv

/-- With address translation, which the processor lacks, it stops before the instruction. -/
theorem fetch_unsupported (h : s.reg .phase = Phase.fetch) (hr : Rel s st) (hs : supported st = false) :
    (core.step s).reg .phase = Phase.unsupported ∧ Rel (core.step s) st ∧ tx s = [] := by
  obtain ⟨p1, p2, p3⟩ := phase_fetch h
  have pt := no_trap_phase (s := s) (by rw [h]; decide)
  obtain ⟨i1, i2, i3, i4⟩ := idle p2 (not_late p3 (by rw [h]; decide)) pt
  have q : Quiet s := by
    refine ⟨?_, pt, ?_, ?_⟩
    · rw [begins_eq, unsupported_eq hr, hs, p1]; rfl
    · rw [csrWe_eq, p2, BitVec.zero_and, BitVec.zero_and]
    · rw [p2, BitVec.zero_and]
  exact ⟨by rw [fetch_phase h hr, hs]; rfl, (data_same hr.data q i1 i2).rel (i4.trans hr.pc), i3⟩

theorem fetch_fault (h : s.reg .phase = Phase.fetch) (hr : Rel s st) (hs : supported st = true)
    (hd : fetchable st = false) :
    Trapped (core.step s) (counted st) (trap3 (counted st) CAUSE_FETCH_FAULT st.pc) := by
  obtain ⟨p1, _, _⟩ := phase_fetch h
  refine ⟨by rw [fetch_phase h hr, hs, hd]; rfl, (fetch_rel h hr hs).1, ?_⟩
  have h1 : (core.step s).reg .cause = 1#4 := by
    change (if val s .inFetch = 1#1 then 1#4 else _) = _; rw [p1]; rfl
  have h2 : (core.step s).reg .tval = st.pc := by
    change (if val s .inFetch = 1#1 then s.reg .pc else _) = _; rw [p1, hr.pc]; rfl
  rw [h1, h2]; rfl

theorem fetched_word (h : s.reg .phase = Phase.fetch) (hr : Rel s st) (hs : supported st = true)
    (hd : fetchable st = true) : val (core.step s) .word = readU32 st.mem st.pc := by
  have h' : (core.step s).reg .phase = Phase.decode := by rw [fetch_phase h hr, hs, hd]; rfl
  obtain ⟨p1, p2, p3⟩ := phase_fetch h
  have hpc := (idle p2 (not_late p3 (by rw [h]; decide)) (no_trap_phase (by rw [h]; decide))).2.2.2
  have hb := banks_read (s := s) (s' := core.step s) (a := st.pc)
    (fun i => by rw [step_q, fetch_addr h, hr.pc]) (by
      rw [val_eq]
      change (if val (core.step s) .inMem = 1#1 then _ else ((core.step s).reg .pc).extractLsb' 0 3) = _
      rw [(phase_decode h').2.2, hpc, hr.pc]; rfl)
  replace hd := (Bool.and_eq_true _ _ ▸ hd : _ ∧ _).2
  rw [inDramRange_eq (n := 3) (by decide), Bool.and_eq_true] at hd
  have hm (k : Fin 8) (hk : k.val ≤ 3) : val (core.step s) (.rbyte k) = st.mem (st.pc + BitVec.ofNat 64 k.val) := by
    rw [hb k]; exact hr.ram _ (inDram_between (by decide) hk hd.1 hd.2)
  rw [val_eq]
  change (val (core.step s) (.rbyte 3) ++ val (core.step s) (.rbyte 2) ++ val (core.step s) (.rbyte 1) ++
    val (core.step s) (.rbyte 0) : BitVec (8 + 8 + 8 + 8)) = _
  rw [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
    show st.pc + BitVec.ofNat 64 (0 : Fin 8).val = st.pc from BitVec.add_zero _]
  rfl

/-- After fetch and decode the word and its operands are in place. -/
theorem ready_of_fetch (h : s.reg .phase = Phase.fetch) (hs : supported st = true) (hh : st.halted = false) (hr : Rel s st)
    (hd : fetchable st = true) :
    Ready (core.step (core.step s)) (counted st) (readU32 st.mem st.pc) ∧ tx s = [] ∧ tx (core.step s) = [] := by
  have h' : (core.step s).reg .phase = Phase.decode := by rw [fetch_phase h hr, hs, hd]; rfl
  have hw := fetched_word h hr hs hd
  obtain ⟨hr', t⟩ := fetch_rel h hr hs
  generalize core.step s = s1 at h' hw hr' ⊢
  obtain ⟨q1, q2, q3⟩ := phase_decode h'
  replace q3 := not_late q3 (by rw [h']; decide)
  have qt := no_trap_phase (s := s1) (by rw [h']; decide)
  have hp := supported_iff.mp hs
  have hdec : BitVec.ofBool (s1.reg .phase == Phase.decode) = 1#1 := by rw [h']; rfl
  have rr (lo : Nat) : (next.readReg lo).eval s1 (core.settle s1) = readReg3 st ((val s1 .word).extractLsb' lo 5) := by
    change (if BitVec.ofBool ((val s1 .word).extractLsb' lo 5 == 0#5) = 1#1 then 0#64 else
      s1.mem .regs ((val s1 .word).extractLsb' lo 5)) = _
    unfold readReg3
    cases hz : (val s1 .word).extractLsb' lo 5 == 0#5
    · exact hr'.regs _ (beq_eq_false_iff_ne.mp hz)
    · rfl
  refine ⟨⟨?_, hh, rel_idle q1 q2 q3 qt hr', ?_, ?_, ?_, hp⟩, t, (idle q2 q3 qt).2.2.1⟩
  · change (if val s1 .inFetch = 1#1 then _ else
      if BitVec.ofBool (s1.reg .phase == Phase.decode) = 1#1 then Phase.exec else _) = _
    rw [q1, hdec]; rfl
  · change (if BitVec.ofBool (s1.reg .phase == Phase.decode) = 1#1 then val s1 .word else _) = _
    rw [hdec, hw]; rfl
  · change (if BitVec.ofBool (s1.reg .phase == Phase.decode) = 1#1 then
      (next.readReg 15).eval s1 (core.settle s1) else _) = _
    rw [hdec, rr, hw]; rfl
  · change (if BitVec.ofBool (s1.reg .phase == Phase.decode) = 1#1 then
      (next.readReg 20).eval s1 (core.settle s1) else _) = _
    rw [hdec, rr, hw]; rfl

/-! ### One instruction -/

/-- The processor is about to fetch, and its program counter, registers, memory and control registers are those of the
    model. -/
structure Sync (s : State R M) (st : Stage3State) : Prop where
  phase : s.reg .phase = Phase.fetch
  runs  : st.halted = false
  rel   : Rel s st

/-- The processor has stopped in `s'`. The model was in `st` before the last instruction and is in `st'` after it. -/
inductive Stopped (s' : State R M) (st st' : Stage3State) : Prop where
  /-- After `wfi`. The model has halted, too. -/
  | halted (h : s'.reg .phase = Phase.halted) (hr : Rel s' st') (hh : st'.halted = true) (hu : st'.uartTx = st.uartTx)
  /-- Before an instruction with address translation, which the processor lacks. -/
  | unsupported (h : s'.reg .phase = Phase.unsupported) (hr : Rel s' st) (hi : supported st = false)

theorem step_eq (hp : Direct st) (hh : st.halted = false) (hd : fetchable st = true) :
    stepStage3 st = s3ExecBody (counted st) (counted st) (readU32 st.mem st.pc)
      (decodeStage3 (readU32 st.mem st.pc)) := by
  rw [fetchable, Bool.and_eq_true] at hd
  have hp' : Direct (counted st) := hp
  refine stepStage3_eq_execBody st _ st.pc _ hh hp'.bumpWalk ?_ hd.2 rfl
  rw [translate_direct hp'.priv]
  change (if pmpAllow8Range st st.privMode st.pc 4 (accessToPmpMask .exec) = true then _ else _) = _
  rw [hd.1]; rfl

theorem step_fault (hp : Direct st) (hh : st.halted = false) (hd : fetchable st = false) :
    stepStage3 st = trap3 (counted st) CAUSE_FETCH_FAULT st.pc := by
  have hp' : Direct (counted st) := hp
  have hs : st.stopped = false := hh
  have ht := translate_direct hp'.priv st.pc 4 .exec
  change _ = if pmpAllow8Range st st.privMode st.pc 4 (accessToPmpMask .exec) = true then _ else _ at ht
  unfold stepStage3
  simp only [hs, hp'.bumpWalk, ht, Bool.false_eq_true, ↓reduceIte]
  unfold fetchable at hd
  cases hx : pmpAllow8Range st st.privMode st.pc 4 (accessToPmpMask .exec)
  · rfl
  · rw [hx, Bool.true_and] at hd
    simp only [hd, ↓reduceIte, Bool.not_false]

/-- The result of the phase `exec` after a fetch. -/
theorem exec_of_fetch (h : Sync s st) (hs : supported st = true) (hd : fetchable st = true) :
    Result (core.step (core.step s)) (counted st) (stepStage3 st) (support (decodeStage3 (readU32 st.mem st.pc))) ∧
      tx s = [] ∧ tx (core.step s) = [] := by
  obtain ⟨h, hh, hr⟩ := h
  obtain ⟨r, t⟩ := ready_of_fetch h hs hh hr hd
  have hx := exec_all r
  rw [Runs, r.ir] at hx
  rw [step_eq (supported_iff.mp hs) hh hd]
  exact ⟨hx, t⟩

/-- **One instruction.** From the same state, the processor does in 2, 3, 4 or 68 cycles what the model does in one step,
    exceptions included, and sends the same bytes; or it stops. The 68 cycles are for the instructions of the M
    extension, and only for them, so the time that a multiplication or division takes says nothing about its operands. -/
theorem core_step (h : Sync s st) :
    (∃ c, (c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 68) ∧
      (c = 68 ↔ fetchable st = true ∧ support (decodeStage3 (readU32 st.mem st.pc)) = .mulDiv) ∧
      Sync (core.run c s) (stepStage3 st) ∧ (stepStage3 st).uartTx = st.uartTx ++ sent c s) ∨
    (∃ c, (c = 1 ∨ c = 3) ∧ Stopped (core.run c s) st (stepStage3 st) ∧ sent c s = []) := by
  have h0 := h
  obtain ⟨h, hh, hr⟩ := h
  cases hs : supported st
  · obtain ⟨u1, u2, u3⟩ := fetch_unsupported h hr hs
    exact .inr ⟨1, .inl rfl, .unsupported u1 u2 hs, by rw [sent, sent, u3]; rfl⟩
  cases hd : fetchable st
  · have ht := fetch_fault h hr hs hd
    obtain ⟨c1, c2, c3⟩ := trap_cycle ht
    rw [step_fault (supported_iff.mp hs) hh hd]
    refine .inl ⟨2, .inl rfl, by simp, ⟨c1, (trap3_halted _ _ _).trans hh, c2⟩, ?_⟩
    simp only [sent, (fetch_rel h hr hs).2, c3, List.append_nil]; exact trap3_uart _ _ _
  · obtain ⟨hx, t1, t2⟩ := exec_of_fetch h0 hs hd
    generalize stepStage3 st = st' at hx ⊢
    have sent3 : sent 3 s = tx (core.step (core.step s)) := by
      simp only [sent, t1, t2, List.nil_append, List.append_nil]
    cases hm : support (decodeStage3 (readU32 st.mem st.pc))
    · rw [hm] at hx
      cases hx with
      | went x xp => exact .inl ⟨3, .inr (.inl rfl), by simp, ⟨x.phase, xp, x.rel⟩, by rw [sent3]; exact x.sent⟩
      | loaded x1 y1 y2 x2 xr xu xp =>
        refine .inl ⟨4, .inr (.inr (.inl rfl)), by simp, ⟨x2, xp, xr⟩, ?_⟩
        simp only [sent, t1, t2, y1, y2, List.append_nil]; exact xu
      | halted x xr xh xu xt => exact .inr ⟨3, .inr rfl, .halted x xr xh xu, by rw [sent3, xt]⟩
      | trapped x xt =>
        obtain ⟨c1, c2, c3⟩ := trap_cycle x
        have xo := x.out
        refine .inl ⟨4, .inr (.inr (.inl rfl)), by simp, ⟨c1, ?_, c2⟩, ?_⟩
        · rw [xo, trap3_halted]; exact hh
        · simp only [sent, t1, t2, xt, c3, List.append_nil]; rw [xo, trap3_uart]
    · rw [hm] at hx
      obtain ⟨x1, x2, x3, x4, x5⟩ := hx
      refine .inl ⟨68, .inr (.inr (.inr rfl)), by simp, ?_, ?_⟩
      · rw [run_add 2 66]; exact ⟨x1, x5, x2⟩
      · rw [sent_add 2 66, show core.run 2 s = core.step (core.step s) from rfl, x3, sent, sent, t1, t2, sent, x4]
        exact (List.append_nil _).symm

/-- **A multiplication or division always finishes.** From the same state, with one of these instructions at the program
    counter, the processor needs exactly 68 cycles for the step of the model. It can neither stop nor trap there, and it
    sends nothing. -/
theorem core_muldiv (h : Sync s st) (hs : supported st = true) (hd : fetchable st = true)
    (hm : support (decodeStage3 (readU32 st.mem st.pc)) = .mulDiv) :
    Sync (core.run 68 s) (stepStage3 st) ∧ (stepStage3 st).uartTx = st.uartTx ∧ sent 68 s = [] := by
  obtain ⟨hx, t1, t2⟩ := exec_of_fetch h hs hd
  rw [hm] at hx
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨by rw [run_add 2 66]; exact ⟨x1, x5, x2⟩, x4, ?_⟩
  rw [sent_add 2 66, show core.run 2 s = core.step (core.step s) from rfl, x3, sent, sent, t1, t2, sent]
  rfl

/-! ### Programs -/

/-- **Every number of instructions.** While the model does `n` steps, the processor either does the same in at most
    `68 * n` cycles, or it stops at one of these steps and has agreed with the model up to there. -/
theorem core_runs (n : Nat) (h : Sync s st) :
    (∃ c, 2 * n ≤ c ∧ c ≤ 68 * n ∧ Sync (core.run c s) (runStage3 n st) ∧
      (runStage3 n st).uartTx = st.uartTx ++ sent c s) ∨
    (∃ m c, m < n ∧ c ≤ 68 * m + 3 ∧ Stopped (core.run c s) (runStage3 m st) (runStage3 (m + 1) st) ∧
      (runStage3 m st).uartTx = st.uartTx ++ sent c s) := by
  induction n generalizing s st with
  | zero => exact .inl ⟨0, Nat.le_refl _, Nat.le_refl _, h, (List.append_nil _).symm⟩
  | succ n ih =>
    rcases core_step h with ⟨c, hc, _, h1, hu⟩ | ⟨c, hc, h1, hu⟩
    · rcases ih h1 with ⟨d, d1, d2, d3, d4⟩ | ⟨m, d, d1, d2, d3, d4⟩
      · refine .inl ⟨c + d, by omega, by omega, by rw [run_add]; exact d3, ?_⟩
        rw [sent_add, ← List.append_assoc, ← hu]; exact d4
      · refine .inr ⟨m + 1, c + d, by omega, by omega, by rw [run_add]; exact d3, ?_⟩
        rw [sent_add, ← List.append_assoc, ← hu]; exact d4
    · exact .inr ⟨0, c, Nat.succ_pos n, by omega, h1, by rw [hu, List.append_nil]; rfl⟩

/-- A processor that has stopped changes nothing that a program can see, and sends nothing. -/
theorem stopped_stays (h : s.reg .phase = Phase.halted ∨ s.reg .phase = Phase.unsupported) :
    (core.step s).reg .phase = s.reg .phase ∧ (core.step s).reg .pc = s.reg .pc ∧
    (∀ c, (core.step s).reg (.csr c) = s.reg (.csr c)) ∧ (core.step s).reg .priv = s.reg .priv ∧
    (∀ r, (core.step s).mem .regs r = s.mem .regs r) ∧ (∀ a, ramByte (core.step s) a = ramByte s a) ∧ tx s = [] := by
  have hp : val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val] <;>
      rcases h with h | h <;> rw [h] <;> decide
  have hd : BitVec.ofBool (s.reg .phase == Phase.decode) = 0#1 := by rcases h with h | h <;> rw [h] <;> decide
  obtain ⟨p1, p2, p3⟩ := hp
  have p4 := not_late p3 (by rcases h with h | h <;> rw [h] <;> decide)
  have pt := no_trap_phase (s := s) (by rcases h with h | h <;> rw [h] <;> decide)
  obtain ⟨i1, i2, i3, i4⟩ := idle p2 p4 pt
  have q := quiet_idle p1 p2 pt
  refine ⟨?_, i4, q.csr, q.priv, fun r => ?_, step_ram_same i1, i3⟩
  · change (if val s .inFetch = 1#1 then _ else if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else
      if val s .inExec = 1#1 then _ else if val s .late ||| val s .inTrap = 1#1 then _ else s.reg .phase) = _
    rw [p1, hd, p2, p4, pt]; rfl
  · simp only [step_regs, i2]; rfl

/-! ### From reset -/

/-- The state of the model for the contents of the processor's memories: program counter at the reset address, M-mode,
    all other registers of the machine at their reset values. -/
def modelOf (s : State R M) : Stage3State := { regs := s.mem .regs, mem := ramByte s }

theorem reset_sync (h : ∀ {w} (r : R w), s.reg r = core.init r) : Sync s (modelOf s) :=
  ⟨h .phase, rfl, ⟨h .pc, fun _ _ => rfl, fun _ _ => rfl, fun c => (h (.csr c)).trans (by
    cases c
    case pmpaddr i => revert i; apply fin8 <;> rfl
    all_goals rfl), h .priv⟩⟩

/-- **The processor runs every program as the model does.** After a reset, for all contents of the memory and of the
    register file and every number `n` of instructions, one of two things holds.

    1. At most `68 * n` cycles later the processor has the program counter, registers, memory, control registers and mode of
       the model after `n` steps, and has sent the same bytes to the UART. An exception with the jump to its handler is a step.
    2. It has stopped at an earlier step: after `wfi`, or before the first instruction with address translation, which it does not
       implement (`supported`). Until then it agreed with the model. -/
theorem core64_correct (h : ∀ {w} (r : R w), s.reg r = core.init r) (n : Nat) :
    (∃ c, 2 * n ≤ c ∧ c ≤ 68 * n ∧ Sync (core.run c s) (runStage3 n (modelOf s)) ∧
      (runStage3 n (modelOf s)).uartTx = sent c s) ∨
    (∃ m c, m < n ∧ c ≤ 68 * m + 3 ∧
      Stopped (core.run c s) (runStage3 m (modelOf s)) (runStage3 (m + 1) (modelOf s)) ∧
      (runStage3 m (modelOf s)).uartTx = sent c s) :=
  core_runs n (reset_sync h)

end PhysProofSoC.Core64

