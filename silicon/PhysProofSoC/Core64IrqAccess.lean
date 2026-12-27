import PhysProofSoC.Core64IrqSync

/-!
# PhysProofSoC.Core64IrqAccess — instructions that access `mie` or `mip`

`core` runs such an instruction in three cycles and reads 0. `coreIrq` does the same with the value of `mie` or `mip`, and
writes its own registers (`irq_access_step`).
-/

namespace PhysProofSoC.Core64Irq

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M Csr Sync ramByte)
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq

variable {s : State RI M} {m : IrqState}

/-! ### The decoder of the model -/

/-- The operand of an instruction for CSRs: a register, or the number `rs1` itself. -/
def csrSource (st : Stage3State) (w : BitVec 32) : BitVec 64 :=
  if (w.extractLsb' 12 3).extractLsb' 2 1 = 1#1 then (w.extractLsb' 15 5).zeroExtend 64 else readReg3 st (w.extractLsb' 15 5)

/-- The fields of an instruction for CSRs, as the circuit takes them from the word. -/
structure CsrWord (st : Stage3State) (w : BitVec 32) (a : CsrAccess) : Prop where
  op     : w.extractLsb' 0 7 = 0b1110011#7
  f3     : w.extractLsb' 12 3 ≠ 0#3 ∧ w.extractLsb' 12 3 ≠ 4#3
  rd     : a.rd = w.extractLsb' 7 5
  csr    : a.csr = w.extractLsb' 20 12
  writes : a.writes = ((w.extractLsb' 12 3).extractLsb' 0 2 == 1#2 || w.extractLsb' 15 5 != 0#5)
  new    : ∀ old, a.new old = if (w.extractLsb' 12 3).extractLsb' 1 1 = 1#1 then
      (if (w.extractLsb' 12 3).extractLsb' 0 1 = 1#1 then old &&& ~~~csrSource st w else old ||| csrSource st w)
    else csrSource st w

theorem csrAccessOf_op {st : Stage3State} {w : BitVec 32} {a : CsrAccess} (h : csrAccessOf st (decodeStage3 w) = some a) :
    w.extractLsb' 0 7 = 0b1110011#7 := by
  apply Classical.byContradiction
  intro hop
  have o := beq_eq_false_iff_ne.mpr hop
  obtain ⟨n1, n2, n3, _, n5, _⟩ := Core64.not_system rfl hop
  unfold decodeStage3 decode at h
  simp only [o, n1, n2, n3, n5, Bool.false_and, Bool.false_eq_true, ↓reduceIte, apply_ite Stage3Instr.base,
    apply_ite (csrAccessOf st)] at h
  simp only [csrAccessOf, ite_self] at h
  cases h

theorem csrAccessOf_word {st : Stage3State} {w : BitVec 32} {a : CsrAccess} (h : csrAccessOf st (decodeStage3 w) = some a) :
    CsrWord st w a := by
  have hop := csrAccessOf_op h
  by_cases c1 : w = encWfi
  · subst c1; exact absurd h (by rw [show decodeStage3 encWfi = .base .wfi from by decide]; exact nofun)
  by_cases c2 : w = encMret
  · subst c2; exact absurd h (by rw [show decodeStage3 encMret = .base .mret from by decide]; exact nofun)
  by_cases c3 : w = encEcall
  · subst c3; exact absurd h (by rw [show decodeStage3 encEcall = .base .ecall from by decide]; exact nofun)
  by_cases c5 : w = encSret
  · subst c5; exact absurd h (by rw [show decodeStage3 encSret = .sret from by decide]; exact nofun)
  have n1 := beq_eq_false_iff_ne.mpr c1
  have n2 := beq_eq_false_iff_ne.mpr c2
  have n3 := beq_eq_false_iff_ne.mpr c3
  have n5 := beq_eq_false_iff_ne.mpr c5
  unfold decodeStage3 decode at h
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
  rcases Core64.f3_cases (w.extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    simp only [h3, BitVec.reduceBEq, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
  case inl =>
    simp only [apply_ite Stage3Instr.base, apply_ite (csrAccessOf st)] at h
    simp only [csrAccessOf, ite_self] at h
    cases h
  case inr.inr.inr.inr.inl =>
    simp only [apply_ite Stage3Instr.base, apply_ite (csrAccessOf st)] at h
    simp only [csrAccessOf, ite_self] at h
    cases h
  all_goals
    cases h
    refine ⟨hop, by rw [h3]; decide, rfl, rfl, by rw [h3]; rfl, fun old => ?_⟩
    unfold csrSource
    rw [h3]; rfl

/-- What `irqAccess` says about the instruction. -/
theorem irqAccess_word {st : Stage3State} {a : CsrAccess} (h : irqAccess st = some a) :
    ∃ w, PhysProofISA.Stage3Irq.fetchWord st = some w ∧ CsrWord st w a ∧ st.privMode = PRIV_M ∧ (a.csr = CSR_MIE ∨ a.csr = CSR_MIP) := by
  unfold irqAccess at h
  split at h
  · cases h
  · next w hw =>
    split at h
    · cases h
    · next a' ha =>
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        exact ⟨w, hw, csrAccessOf_word ha, hc.1, hc.2⟩
      · cases h

/-! ### Fetch and decode -/

/-- In M-mode the first two cycles read the instruction and its operands. -/
theorem ready_direct {s : State R M} {st : Stage3State} (h : Sync s st) (hh : st.halted = false) (hp : st.privMode = PRIV_M)
    {w : BitVec 32} (hw : PhysProofISA.Stage3Irq.fetchWord st = some w) :
    (Core64.core.step s).reg .phase = Core64.Phase.decode ∧
    Core64.Ready (Core64.core.step (Core64.core.step s)) (Core64.counted st) w ∧ Core64.tx s = [] ∧
      Core64.tx (Core64.core.step s) = [] := by
  have hd : Core64.isDirect (Core64.counted st) = true := by
    unfold Core64.isDirect; rw [show (Core64.counted st).privMode = PRIV_M from hp]; rfl
  have hf : bumpWalk (Core64.counted st) = Core64.counted st := by
    unfold bumpWalk; rw [show (Core64.counted st).privMode = PRIV_M from hp]; rfl
  have ht := Core64.translate_fetch (st := Core64.counted st) h.legal h.pc
  rw [show Core64.place (Core64.counted st) (Core64.counted st).pc .exec = .ok st.pc from by
    unfold Core64.place; rw [hd]; rfl] at ht
  change translateStage3 (Core64.counted st) st.pc 4 .exec = if Core64.fetchOk st st.pc then .ok st.pc else .accessFault at ht
  unfold PhysProofISA.Stage3Irq.fetchWord at hw
  change (match translateStage3 (bumpWalk (Core64.counted st)) st.pc 4 .exec with
    | .ok pa => if inDramRange pa 4 then some (readU32 st.mem pa) else none
    | _ => none) = some w at hw
  rw [hf, ht] at hw
  have h1 : s.reg .phase = Core64.Phase.fetch := by rw [h.phase, hh]; rfl
  obtain ⟨f1, _, _, f4⟩ := Core64.fetch_rel h1 h.rel
  have r1 := f1 (h.phys hh)
  obtain ⟨c1, _⟩ := Core64.fetch_cycle h1 h.rel r1 h.legal h.pc (.inl ⟨h.phys hh, hd, rfl⟩) rfl
  cases o1 : Core64.fetchOk st st.pc
  · rw [o1] at hw; cases hw
  · cases o2 : inDramRange st.pc 4
    · rw [o1] at hw; simp only [o2, ↓reduceIte] at hw; cases hw
    · rw [o1] at hw; simp only [o2, ↓reduceIte, Option.some.injEq] at hw
      subst hw
      obtain ⟨d1, d2⟩ := c1 o1 o2
      obtain ⟨d3, d4⟩ := Core64.decode_cycle (st := Core64.counted st) d1 hh r1 d2
      exact ⟨d1, d3, f4, d4⟩

theorem flags_csr {s : State R M} {st : Stage3State} {w : BitVec 32} {a : CsrAccess} (hw : CsrWord st w a)
    (hir : s.reg .ir = w) (ho : Core64.val s .csrOk = 1#1) : Core64.Flags s .csr := by
  obtain ⟨hop, ⟨f0, f4⟩, -, -, -, -⟩ := hw
  subst hir
  have nz {c : BitVec 32} (hc : c.extractLsb' 12 3 = 0#3) : (s.reg .ir == c) = false :=
    beq_eq_false_iff_ne.mpr fun e => f0 (by rw [e, hc])
  have n1 := nz (c := encWfi) (by decide)
  have n2 := nz (c := encMret) (by decide)
  have n3 := nz (c := encEcall) (by decide)
  have n4 := nz (c := encEbreak) (by decide)
  have n5 := nz (c := encSret) (by decide)
  change Core64.core.settle s .csrOk = 1#1 at ho
  rcases Core64.f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
  case inl => exact absurd h3 f0
  case inr.inr.inr.inr.inl => exact absurd h3 f4
  all_goals flags [hop, h3, ho, n1, n2, n3, n4, n5]

/-! ### The phase `exec` -/

theorem csrSrc_eq {s : State R M} {st : Stage3State} {w : BitVec 32} (r : Core64.Ready s st w) :
    Core64.val s .csrSrc = csrSource st w := by
  have h : Core64.val s .csrSrc = if (Core64.val s .f3).extractLsb' 2 1 = 1#1 then (Core64.val s .rs1).zeroExtend 64
    else s.reg .a := Core64.val_eq s _
  rw [h, show Core64.val s .f3 = _ from Core64.f3_val, Core64.rs1_val, r.a, r.ir]; rfl

/-- The numbers of `mie` and `mip` belong to no register of `core`. -/
theorem no_number {csr : BitVec 12} (h : csr = CSR_MIE ∨ csr = CSR_MIP) : (∀ c, csr ≠ Core64.numberOf c) ∧ csr ≠ CSR_SSTATUS := by
  constructor
  · intro c
    cases c
    case pmpaddr i => rcases h with rfl | rfl <;> revert i <;> decide
    all_goals rcases h with rfl | rfl <;> decide
  · rcases h with rfl | rfl <;> decide

/-- What `core` does in the phase `exec`, with the registers of the register file left out. -/
theorem core_access {s : State R M} {st : Stage3State} {w : BitVec 32} {a : CsrAccess} (r : Core64.Ready s st w)
    (hw : CsrWord st w a) (hp : st.privMode = PRIV_M) (hc : a.csr = CSR_MIE ∨ a.csr = CSR_MIP) :
    Core64.val s .isCsr = 1#1 ∧ Core64.val s .csrNo = a.csr ∧ Core64.val s .csrWrites = BitVec.ofBool a.writes ∧
    Core64.val s .writeRd = BitVec.ofBool (!(a.rd == 0#5)) ∧ Core64.val s .rd = a.rd ∧ Core64.tx s = [] ∧
    (Core64.core.step s).reg .phase = Core64.Phase.fetch ∧ (Core64.core.step s).reg .physical = 0#1 ∧
    (Core64.core.step s).reg .pc = st.pc + 4#64 ∧ (Core64.core.step s).reg .priv = st.privMode ∧
    (∀ c, (Core64.core.step s).reg (.csr c) = Core64.csrOf st c) ∧
    (∀ x, inDram x = true → ramByte (Core64.core.step s) x = st.mem x) := by
  have hn : Core64.val s .csrNo = a.csr := by rw [Core64.csrNo_val, r.ir, hw.csr]
  have hwr : Core64.val s .csrWrites = BitVec.ofBool a.writes := by rw [Core64.csrWrites_eq, r.ir, hw.writes]
  have hrd : Core64.val s .rd = a.rd := by rw [show Core64.val s .rd = _ from Core64.rd_val, r.ir, hw.rd]
  have hok : Core64.val s .csrOk = 1#1 := by
    rw [Core64.csrOk_eq r.rel hn hwr]
    unfold Core64.csrRefused
    rw [hp]
    rcases hc with e | e <;> rw [e] <;> cases a.writes <;> cases st.mstatus.getLsbD 20 <;>
      simp [csrPriv, CSR_MIE, CSR_MIP, CSR_SATP, csrMinPriv, csrReadOnly, csrExists, PRIV_M]
  have f := flags_csr hw r.ir hok
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Core64.control_cycle r.phase f (.inl rfl)
  have W := (Core64.went_csr r.phase r.rel f hn hwr rfl hrd).rel
  obtain ⟨w1, w2⟩ := no_number hc
  refine ⟨f.csr, hn, hwr, ?_, hrd, h5, h1, Core64.phys_fetch (by rw [r.phase]; decide) (by rw [r.phase]; decide) h1, W.pc, ?_,
    fun c => ?_, fun x hx => ?_⟩
  · rw [h6, hrd]; cases a.rd == 0#5 <;> rfl
  · refine W.priv.trans ?_
    cases a.writes
    · exact Core64.priv_writeReg _ _ _
    · exact (Core64.writeCsr3_rest _ _).2.2.1.trans (Core64.priv_writeReg _ _ _)
  · refine (W.csr c).trans ?_
    cases a.writes
    · exact congrFun (Core64.csrOf_writeReg _ _ _) c
    · exact (congrFun (Core64.writeCsr3_none w1 w2 _) c).trans (congrFun (Core64.csrOf_writeReg _ _ _) c)
  · rw [Core64.step_ram_same h4, r.rel.ram x hx]

/-! ### The three cycles -/

theorem next_pc_aligned {p : BitVec 64} (h : jumpMisaligned p = false) : jumpMisaligned (p + 4#64) = false := by
  rw [jumpMisaligned_eq_false_iff] at h ⊢
  rw [BitVec.toNat_add, show (4#64).toNat = 4 from rfl]; omega

/-- **An instruction that accesses `mie` or `mip`**: fetch, decode and `exec`, three cycles. `mip` shows the lines of the first
    cycle. -/
theorem irq_access_step (h : SyncIrq s m) (lines : Nat → BitVec 3) (hh : m.base.halted = false)
    (ht : m.taken (lines 0) = none) {a : CsrAccess} (ha : irqAccess m.base = some a) :
    SyncIrq (run 3 lines s) (m.access (lines 0) a) ∧ sent 3 lines s = [] := by
  obtain ⟨w, hw, cw, hp, hc⟩ := irqAccess_word ha
  obtain ⟨p1, r2, t0, t1⟩ := ready_direct h.core hh hp hw
  have p0 : (inner s).reg .phase = Core64.Phase.fetch := by rw [h.core.phase, hh]; rfl
  obtain ⟨b0, e0, _⟩ := Core64.phase_fetch p0
  obtain ⟨b1, e1, _⟩ := Core64.phase_decode p1
  obtain ⟨b2, e2, _⟩ := Core64.phase_exec r2.phase
  have begin0 {s : State R M} (hx : Core64.val s .inFetch = 0#1) : Core64.val s .begins = 0#1 := by
    rw [Core64.begins_eq, hx, BitVec.zero_and]
  have hb0 : Core64.val (inner s) .begins = 1#1 := by rw [Core64.begins_eq, b0, h.core.phys hh]; rfl
  -- fetch
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = coreIrq.step (drive (lines 0) s) := ⟨_, rfl⟩
  have a0 : val (drive (lines 0) s) .access = 0#1 := access_zero e0
  have i1 : inner s1 = Core64.core.step (inner s) := by
    rw [hs1]; exact inner_step (take_none h ht) (wake_zero (by
      change (inner s).reg .phase ≠ _; rw [p0]; decide)) a0
  have k1 := step_kept a0
  rw [← hs1] at k1
  have l1 : s1.reg .held = lines 0 := by rw [hs1, step_held]; exact ite_eq_left hb0
  -- decode
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = coreIrq.step (drive (lines 1) s1) := ⟨_, rfl⟩
  rw [← i1] at p1 b1 e1 r2 b2 e2 t1
  have a1 : val (drive (lines 1) s1) .access = 0#1 := access_zero e1
  have i2 : inner s2 = Core64.core.step (inner s1) := by
    rw [hs2]; exact inner_step (take_zero (begin0 b1)) (wake_zero (by
      change (inner s1).reg .phase ≠ _; rw [p1]; decide)) a1
  have k2 := step_kept a1
  rw [← hs2] at k2
  have l2 : s2.reg .held = lines 0 := by
    rw [hs2, step_held]; exact (ite_eq_right (by rw [inner_drive, begin0 b1]; decide)).trans l1
  -- exec
  obtain ⟨x, hx⟩ : ∃ x, x = drive (lines 2) s2 := ⟨_, rfl⟩
  have ix : inner x = inner s2 := by rw [hx]; rfl
  rw [← i2, ← ix] at r2 b2 e2
  have k3 : x.reg .mie = m.mie ∧ x.reg .soft = m.soft ∧ x.reg .held = lines 0 := by
    rw [hx]; exact ⟨k2.1.trans (k1.1.trans h.mie), k2.2.trans (k1.2.trans h.soft), l2⟩
  have cw' : CsrWord (Core64.counted m.base) w a := ⟨cw.op, cw.f3, cw.rd, cw.csr, cw.writes, cw.new⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, ga, gb, gc⟩ := core_access r2 cw' hp hc
  have ax : val x .access = 1#1 := by
    rw [access_val, e2, g1, g2]; rcases hc with e | e <;> rw [e] <;> decide
  have ox : val x .old = m.read (lines 0) a := by rw [old_val, g2, k3.1, k3.2.1, k3.2.2]; rfl
  have nx : val x .new = a.new (m.read (lines 0) a) := by
    rw [new_val, ox, csrSrc_eq r2, show Core64.val (inner x) .f3 = _ from Core64.f3_val, r2.ir]
    exact (cw'.new _).symm
  have wx : val x .we = BitVec.ofBool a.writes := by rw [we_val, ax, g3]; cases a.writes <;> rfl
  have tx0 : val x .take = 0#1 := take_zero (begin0 b2)
  have wk0 : val x .wake = 0#1 := wake_zero (by change (inner x).reg .phase ≠ _; rw [r2.phase]; decide)
  have hrun : run 3 lines s = coreIrq.step x := by rw [hx, hs2, hs1]; rfl
  have hsent : sent 3 lines s = [] := by
    change Core64.tx (inner s) ++ (Core64.tx (inner (coreIrq.step (drive (lines 0) s))) ++
      (Core64.tx (inner (coreIrq.step (drive (lines 1) (coreIrq.step (drive (lines 0) s))))) ++ [])) = _
    rw [← hs1, ← hs2, ← ix, t0, t1, g6]; rfl
  refine ⟨?_, hsent⟩
  rw [hrun]
  have hreg {w : Nat} (r : R w) : (inner (coreIrq.step x)).reg r = (Core64.core.step (inner x)).reg r := step_reg tx0 wk0 r
  have hbase : (m.access (lines 0) a).base.halted = false := (Core64.halted_writeReg _ _ _).trans hh
  refine ⟨⟨⟨?_, fun r hr0 => ?_, fun y hy => ?_, fun c => ?_, ?_⟩, ?_, fun _ => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hreg, g9]; rfl
  · refine (step_regfile r).trans ?_
    rw [g4, g5, ax, ox]
    change _ = (writeReg3 (Core64.counted m.base) a.rd (m.read (lines 0) a)).regs r
    rw [Core64.writeReg3_regs, show x.mem .regs r = _ from r2.rel.regs r hr0]
    cases hz : a.rd == 0#5
    · simp [beq_eq_false_iff_ne.mp hz]
    · simp [beq_iff_eq.mp hz]
  · refine ((step_bank _ _).trans (gc y hy)).trans ?_
    exact (congrFun (Core64.writeReg3_mem _ _ _) y).symm
  · rw [hreg, gb]; exact (congrFun (Core64.csrOf_writeReg (Core64.counted m.base) _ _) c).symm
  · rw [hreg, ga]; exact (Core64.priv_writeReg (Core64.counted m.base) _ _).symm
  · rw [hreg, g7, hbase]; rfl
  · rw [hreg, g8]
  · change CsrLegal { writeReg3 (Core64.counted m.base) a.rd _ with pc := _ }
    unfold writeReg3; split <;> exact h.core.legal
  · exact next_pc_aligned h.core.pc
  · rw [step_mie, wx, g2, nx, k3.1, BitVec.ofBool_and_ofBool, Core64.ofBool_ite]; rfl
  · rw [step_soft, wx, g2, nx, k3.2.1, BitVec.ofBool_and_ofBool, Core64.ofBool_ite]; rfl

end PhysProofSoC.Core64Irq
