import PhysProofSoC.Core64Exec

/-!
# PhysProofSoC.Core64Correct — the processor runs programs as the ISA model does

`core64_correct` is the main result: after a reset, for every content of the memory and every number of instructions, the
circuit `core` goes through the states of `PhysProofISA.Stage3Isa.runStage3`, or it stops for one of the reasons in `Stopped`.

What this does not say:

* The theorem is about the Lean description of the circuit. The Verilog is printed from it by `Module.verilog`, which is not
  verified; `silicon/scripts/core_lockstep.py` tests the result on programs.
* The model is compared in the state after reset, in M-mode without PMP or address translation. The processor has neither, and
  no CSRs, so a program can't leave that state (`supported`).
* Nothing is said about time below the level of a clock cycle, or about a chip. None has been made.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {s : State R M} {st : Stage3State}

/-! ### Fetch and decode -/

theorem idle (h1 : val s .inExec = 0#1) (h2 : val s .inMem = 0#1) :
    val s .store = 0#1 ∧ val s .writeRd = 0#1 ∧ tx s = [] ∧ (core.step s).reg .pc = s.reg .pc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [val_eq]; change val s .inExec &&& val s .isStore &&& val s .inRam = _; rw [h1]; simp
  · rw [val_eq]
    change _ &&& (val s .inMem ||| (val s .inExec &&& ~~~val s .unsupported &&& ~~~val s .trap &&& _)) = _
    rw [h1, h2]
    generalize (_ : BitVec 1) = x
    simp
  · have : val s .uartValid = 0#1 := by
      rw [val_eq]; change val s .inExec &&& val s .storeUart &&& _ = _; rw [h1]; simp
    rw [tx, this]; rfl
  · change (if val s .inMem = 1#1 then _ else if val s .inExec &&& _ = 1#1 then _ else s.reg .pc) = _
    rw [h1, h2, BitVec.zero_and]; rfl

theorem rel_idle (h1 : val s .inExec = 0#1) (h2 : val s .inMem = 0#1) (hr : Rel s st) : Rel (core.step s) st := by
  obtain ⟨i1, i2, _, i4⟩ := idle h1 h2
  have hd := data_same hr.data i1 i2
  exact ⟨i4.trans hr.pc, hd.regs, hd.ram⟩

theorem phase_fetch (h : s.reg .phase = Phase.fetch) :
    val s .inFetch = 1#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

theorem phase_decode (h : s.reg .phase = Phase.decode) :
    val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

theorem fetch_addr (h : s.reg .phase = Phase.fetch) : val s .addr = s.reg .pc := by
  rw [val_eq]; change (if val s .inExec = 1#1 then _ else s.reg .pc) = _; rw [(phase_fetch h).2.1]; rfl

theorem fetch_inRam (h : s.reg .phase = Phase.fetch) : val s .inRam = BitVec.ofBool (inDramRange (s.reg .pc) 4) := by
  have hs : val s .size = 3#3 := by
    rw [val_eq]; change (if val s .inExec = 1#1 then _ else 3#3) = _; rw [(phase_fetch h).2.1]; rfl
  rw [inRam_eq, inDramRange_eq (n := 3) (by decide), hs, fetch_addr h]; rfl

/-- The first cycle: the banks read the word at the program counter. -/
theorem fetch_cycle (h : s.reg .phase = Phase.fetch) (hd : inDramRange (s.reg .pc) 4 = true) :
    (core.step s).reg .phase = Phase.decode := by
  change (if val s .inFetch = 1#1 then (if val s .inRam = 1#1 then Phase.decode else _) else _) = _
  rw [(phase_fetch h).1, fetch_inRam h, hd]; rfl

theorem fetch_fault (h : s.reg .phase = Phase.fetch) (hp : Plain st) (hr : Rel s st)
    (hd : inDramRange (s.reg .pc) 4 = false) :
    Trapped (core.step s) st (trap3 st CAUSE_FETCH_FAULT st.pc) := by
  obtain ⟨p1, p2, p3⟩ := phase_fetch h
  have hr' := rel_idle p2 p3 hr
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hp.trap CAUSE_FETCH_FAULT st.pc
  refine ⟨?_, ⟨fun r h0 => by rw [t1]; exact hr'.regs r h0, fun a ha => by rw [t2]; exact hr'.ram a ha⟩, t4, ?_, ?_,
    by rw [t7, hr'.pc], t3⟩
  · change (if val s .inFetch = 1#1 then (if val s .inRam = 1#1 then _ else Phase.trapped) else _) = _
    rw [p1, fetch_inRam h, hd]; rfl
  · rw [t5]; change _ = BitVec.zeroExtend 64 (if val s .inFetch = 1#1 then 1#4 else _); rw [p1]; rfl
  · rw [t6]; change _ = (if val s .inFetch = 1#1 then s.reg .pc else _); rw [p1, hr.pc]; rfl

theorem fetched_word (h : s.reg .phase = Phase.fetch) (hr : Rel s st) (hd : inDramRange st.pc 4 = true) :
    val (core.step s) .word = readU32 st.mem st.pc := by
  have h' := fetch_cycle h (by rw [hr.pc]; exact hd)
  obtain ⟨p1, p2, p3⟩ := phase_fetch h
  have hpc := (idle p2 p3).2.2.2
  have hb := banks_read (s := s) (s' := core.step s) (a := st.pc)
    (fun i => by rw [step_q, fetch_addr h, hr.pc]) (by
      rw [val_eq]
      change (if val (core.step s) .inMem = 1#1 then _ else ((core.step s).reg .pc).extractLsb' 0 3) = _
      rw [(phase_decode h').2.2, hpc, hr.pc]; rfl)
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
theorem ready_of_fetch (h : s.reg .phase = Phase.fetch) (hp : Plain st) (hr : Rel s st)
    (hd : inDramRange st.pc 4 = true) :
    Ready (core.step (core.step s)) st (readU32 st.mem st.pc) ∧ tx s = [] ∧ tx (core.step s) = [] := by
  have h' := fetch_cycle h (by rw [hr.pc]; exact hd)
  have hw := fetched_word h hr hd
  obtain ⟨_, p2, p3⟩ := phase_fetch h
  have hr' := rel_idle p2 p3 hr
  have t := (idle p2 p3).2.2.1
  generalize core.step s = s1 at h' hw hr' ⊢
  obtain ⟨q1, q2, q3⟩ := phase_decode h'
  have hdec : BitVec.ofBool (s1.reg .phase == Phase.decode) = 1#1 := by rw [h']; rfl
  have rr (lo : Nat) : (next.readReg lo).eval s1 (core.settle s1) = readReg3 st ((val s1 .word).extractLsb' lo 5) := by
    change (if BitVec.ofBool ((val s1 .word).extractLsb' lo 5 == 0#5) = 1#1 then 0#64 else
      s1.mem .regs ((val s1 .word).extractLsb' lo 5)) = _
    unfold readReg3
    cases hz : (val s1 .word).extractLsb' lo 5 == 0#5
    · exact hr'.regs _ (beq_eq_false_iff_ne.mp hz)
    · rfl
  refine ⟨⟨?_, hp, rel_idle q2 q3 hr', ?_, ?_, ?_⟩, t, (idle q2 q3).2.2.1⟩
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

/-- The bytes that `n` cycles from `s` on send to the UART. -/
def sent : Nat → State R M → List (BitVec 8)
  | 0,     _ => []
  | n + 1, s => tx s ++ sent n (core.step s)

/-- The processor is about to fetch, and its program counter, registers and memory are those of the model. -/
structure Sync (s : State R M) (st : Stage3State) : Prop where
  phase : s.reg .phase = Phase.fetch
  plain : Plain st
  rel   : Rel s st

/-- The processor has stopped in `s'`. The model was in `st` before the last instruction and is in `st'` after it. -/
inductive Stopped (s' : State R M) (st st' : Stage3State) : Prop where
  /-- After `wfi`. The model has halted, too. -/
  | halted (h : s'.reg .phase = Phase.halted) (hr : Rel s' st') (hh : st'.halted = true) (hu : st'.uartTx = st.uartTx)
  /-- At an exception, with the cause and the value of the model. -/
  | trapped (h : Trapped s' st st')
  /-- Before an instruction that the processor does not implement. -/
  | unsupported (h : s'.reg .phase = Phase.unsupported) (hr : Rel s' st)
      (hi : supported (decodeStage3 (readU32 st.mem st.pc)) = false)

theorem step_eq (hp : Plain st) (hd : inDramRange st.pc 4 = true) :
    stepStage3 st = s3ExecBody { st with mcycle := st.mcycle + 1 } { st with mcycle := st.mcycle + 1 }
      (readU32 st.mem st.pc) (decodeStage3 (readU32 st.mem st.pc)) := by
  have hp' : Plain { st with mcycle := st.mcycle + 1 } := ⟨hp.priv, hp.pmp, hp.mprv, hp.mtvec, hp.runs⟩
  exact stepStage3_eq_execBody st _ st.pc _ hp.runs hp'.bumpWalk (hp'.translate _ _ (n := 3) (by decide)) hd rfl

theorem step_fault (hp : Plain st) (hd : inDramRange st.pc 4 = false) :
    stepStage3 st = trap3 { st with mcycle := st.mcycle + 1 } CAUSE_FETCH_FAULT st.pc := by
  have hp' : Plain { st with mcycle := st.mcycle + 1 } := ⟨hp.priv, hp.pmp, hp.mprv, hp.mtvec, hp.runs⟩
  have hs : st.stopped = false := hp.runs
  unfold stepStage3
  simp only [hs, hp'.bumpWalk, hp'.translate st.pc .exec (n := 3) (by decide), hd, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false]

/-- **One instruction.** From the same state, the processor needs three or four cycles for what the model does in one
    step, and sends the same bytes; or it stops. -/
theorem core_step (h : Sync s st) :
    (∃ c, (c = 3 ∨ c = 4) ∧ Sync (core.run c s) (stepStage3 st) ∧ (stepStage3 st).uartTx = st.uartTx ++ sent c s) ∨
    (∃ c, (c = 1 ∨ c = 3) ∧ Stopped (core.run c s) st (stepStage3 st) ∧ sent c s = []) := by
  obtain ⟨h, hp, hr⟩ := h
  have hp' : Plain { st with mcycle := st.mcycle + 1 } := ⟨hp.priv, hp.pmp, hp.mprv, hp.mtvec, hp.runs⟩
  have hr' : Rel s { st with mcycle := st.mcycle + 1 } := ⟨hr.pc, hr.regs, hr.ram⟩
  cases hd : inDramRange st.pc 4
  · rw [step_fault hp hd]
    have ht := fetch_fault h hp' hr' (by rw [hr.pc]; exact hd)
    obtain ⟨_, p2, p3⟩ := phase_fetch h
    exact .inr ⟨1, .inl rfl, .trapped ⟨ht.phase, ht.data, ht.trapped, ht.cause, ht.tval, ht.epc, ht.sent⟩, by
      rw [sent, sent, (idle p2 p3).2.2.1]; rfl⟩
  · obtain ⟨r, t1, t2⟩ := ready_of_fetch h hp' hr' hd
    have hx := exec_all r
    rw [Runs, r.ir] at hx
    rw [step_eq hp hd]
    change Result _ _ (s3ExecBody _ _ (readU32 st.mem st.pc) (decodeStage3 (readU32 st.mem st.pc)))
      (supported (decodeStage3 (readU32 st.mem st.pc))) at hx
    generalize s3ExecBody { st with mcycle := st.mcycle + 1 } { st with mcycle := st.mcycle + 1 }
      (readU32 st.mem st.pc) (decodeStage3 (readU32 st.mem st.pc)) = st' at hx ⊢
    have run3 : core.run 3 s = core.step (core.step (core.step s)) := rfl
    have sent3 : sent 3 s = tx (core.step (core.step s)) := by
      simp only [sent, t1, t2, List.nil_append, List.append_nil]
    cases hs : supported (decodeStage3 (readU32 st.mem st.pc))
    · rw [hs] at hx
      obtain ⟨x1, x2, x3⟩ := hx
      exact .inr ⟨3, .inr rfl, .unsupported x1 ⟨x2.pc, x2.regs, x2.ram⟩ hs, by rw [sent3, x3]⟩
    · rw [hs] at hx
      cases hx with
      | went x xp => exact .inl ⟨3, .inl rfl, ⟨x.phase, xp, x.rel⟩, by rw [sent3]; exact x.sent⟩
      | loaded x1 y1 y2 x2 xr xu xp =>
        refine .inl ⟨4, .inr rfl, ⟨x2, xp, xr⟩, ?_⟩
        simp only [sent, t1, t2, y1, y2, List.append_nil]; exact xu
      | halted x xr xh xu xt => exact .inr ⟨3, .inr rfl, .halted x xr xh xu, by rw [sent3, xt]⟩
      | trapped x xt =>
        exact .inr ⟨3, .inr rfl, .trapped ⟨x.phase, x.data, x.trapped, x.cause, x.tval, x.epc, x.sent⟩, by
          rw [sent3, xt]⟩

/-! ### Programs -/

theorem run_add (a b : Nat) (s : State R M) : core.run (a + b) s = core.run b (core.run a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih _

theorem sent_add (a b : Nat) (s : State R M) : sent (a + b) s = sent a s ++ sent b (core.run a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, sent, sent, ih, List.append_assoc]; rfl

/-- **Every number of instructions.** While the model does `n` steps, the processor either does the same in at most
    `4 * n` cycles, or it stops at one of these steps and has agreed with the model up to there. -/
theorem core_runs (n : Nat) (h : Sync s st) :
    (∃ c, 3 * n ≤ c ∧ c ≤ 4 * n ∧ Sync (core.run c s) (runStage3 n st) ∧
      (runStage3 n st).uartTx = st.uartTx ++ sent c s) ∨
    (∃ m c, m < n ∧ c ≤ 4 * m + 3 ∧ Stopped (core.run c s) (runStage3 m st) (runStage3 (m + 1) st) ∧
      (runStage3 m st).uartTx = st.uartTx ++ sent c s) := by
  induction n generalizing s st with
  | zero => exact .inl ⟨0, Nat.le_refl _, Nat.le_refl _, h, (List.append_nil _).symm⟩
  | succ n ih =>
    rcases core_step h with ⟨c, hc, h1, hu⟩ | ⟨c, hc, h1, hu⟩
    · rcases ih h1 with ⟨d, d1, d2, d3, d4⟩ | ⟨m, d, d1, d2, d3, d4⟩
      · refine .inl ⟨c + d, by omega, by omega, by rw [run_add]; exact d3, ?_⟩
        rw [sent_add, ← List.append_assoc, ← hu]; exact d4
      · refine .inr ⟨m + 1, c + d, by omega, by omega, by rw [run_add]; exact d3, ?_⟩
        rw [sent_add, ← List.append_assoc, ← hu]; exact d4
    · exact .inr ⟨0, c, Nat.succ_pos n, by omega, h1, by rw [hu, List.append_nil]; rfl⟩

/-- A processor that has stopped changes nothing that a program can see, and sends nothing. -/
theorem stopped_stays (h : s.reg .phase = Phase.halted ∨ s.reg .phase = Phase.trapped ∨ s.reg .phase = Phase.unsupported) :
    (core.step s).reg .phase = s.reg .phase ∧ (core.step s).reg .pc = s.reg .pc ∧
    (core.step s).reg .cause = s.reg .cause ∧ (core.step s).reg .tval = s.reg .tval ∧
    (∀ r, (core.step s).mem .regs r = s.mem .regs r) ∧ (∀ a, ramByte (core.step s) a = ramByte s a) ∧ tx s = [] := by
  have hp : val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val] <;>
      rcases h with h | h | h <;> rw [h] <;> decide
  have hd : BitVec.ofBool (s.reg .phase == Phase.decode) = 0#1 := by rcases h with h | h | h <;> rw [h] <;> decide
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨i1, i2, i3, i4⟩ := idle p2 p3
  refine ⟨?_, i4, ?_, ?_, fun r => ?_, step_ram_same i1, i3⟩
  · change (if val s .inFetch = 1#1 then _ else if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else
      if val s .inExec = 1#1 then _ else if val s .inMem = 1#1 then _ else s.reg .phase) = _
    rw [p1, hd, p2, p3]; rfl
  · change (if val s .inFetch = 1#1 then _ else if val s .inExec = 1#1 then _ else s.reg .cause) = _
    rw [p1, p2]; rfl
  · change (if val s .inFetch = 1#1 then _ else if val s .inExec = 1#1 then _ else s.reg .tval) = _
    rw [p1, p2]; rfl
  · simp only [step_regs, i2]; rfl

/-! ### From reset -/

/-- The state of the model for the contents of the processor's memories: program counter at the reset address, M-mode,
    all other registers of the machine at their reset values. -/
def modelOf (s : State R M) : Stage3State := { regs := s.mem .regs, mem := ramByte s }

theorem reset_sync (h : ∀ {w} (r : R w), s.reg r = core.init r) : Sync s (modelOf s) :=
  ⟨h .phase, ⟨rfl, rfl, (by decide : (0x0000000A00001800#64).getLsbD 17 = false), rfl, rfl⟩,
    ⟨h .pc, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- **The processor runs every program as the model does.** After a reset, for all contents of the memory and of the
    register file and every number `n` of instructions, one of two things holds.

    1. At most `4 * n` cycles later the processor has the program counter, registers and memory of the model after `n`
       steps, and has sent the same bytes to the UART.
    2. It has stopped at an earlier step: after `wfi`, at an exception with the cause and value of the model, or before an
       instruction that it does not implement (`supported`). Until then it agreed with the model. -/
theorem core64_correct (h : ∀ {w} (r : R w), s.reg r = core.init r) (n : Nat) :
    (∃ c, 3 * n ≤ c ∧ c ≤ 4 * n ∧ Sync (core.run c s) (runStage3 n (modelOf s)) ∧
      (runStage3 n (modelOf s)).uartTx = sent c s) ∨
    (∃ m c, m < n ∧ c ≤ 4 * m + 3 ∧
      Stopped (core.run c s) (runStage3 m (modelOf s)) (runStage3 (m + 1) (modelOf s)) ∧
      (runStage3 m (modelOf s)).uartTx = sent c s) :=
  core_runs n (reset_sync h)

end PhysProofSoC.Core64

