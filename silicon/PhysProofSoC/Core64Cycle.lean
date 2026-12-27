import PhysProofSoC.Core64Mem

/-!
# PhysProofSoC.Core64Cycle — what one clock cycle of the processor does

`Rel` says that the processor and the ISA model `Stage3State` have the same program counter, registers, memory, control
registers and mode. The theorems here follow one instruction of each group (`Kind`) through the phases `exec`, `mem` and
`trap`, in terms of the decoder signals (`Flags`). `Core64Arith` and `Core64Exec` show that the decoder sets these signals as
the decoder of the model says.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

/-! ### Values of wires -/

section
variable (s : State R M)

/-- The value of a wire in state `s`. -/
abbrev val {w : Nat} (x : W w) : BitVec w := core.settle s x

theorem val_eq {w : Nat} (x : W w) : val s x = (wire x).eval s (core.settle s) := core.settle_eq core_acyclic s x

theorem ofBool_eq_one (b : Bool) : (BitVec.ofBool b = 1#1) = (b = true) := by cases b <;> decide

theorem one_or (x : BitVec 1) : 1#1 ||| x = 1#1 := by revert x; decide

theorem fin8_eta {P : BitVec 3 → Prop} (h0 : P 0#3) (h1 : P 1#3) (h2 : P 2#3) (h3 : P 3#3) (h4 : P 4#3) (h5 : P 5#3)
    (h6 : P 6#3) (h7 : P 7#3) (v : BitVec 3) : P v := by
  match v with
  | ⟨⟨0, _⟩⟩ => exact h0 | ⟨⟨1, _⟩⟩ => exact h1 | ⟨⟨2, _⟩⟩ => exact h2 | ⟨⟨3, _⟩⟩ => exact h3
  | ⟨⟨4, _⟩⟩ => exact h4 | ⟨⟨5, _⟩⟩ => exact h5 | ⟨⟨6, _⟩⟩ => exact h6 | ⟨⟨7, _⟩⟩ => exact h7

theorem pick8 {α : Type} (g : Fin 8 → α) (v : BitVec 3) :
    (if v.extractLsb' 2 1 = 1#1 then
      (if v.extractLsb' 1 1 = 1#1 then (if v.extractLsb' 0 1 = 1#1 then g 7 else g 6)
        else (if v.extractLsb' 0 1 = 1#1 then g 5 else g 4))
      else (if v.extractLsb' 1 1 = 1#1 then (if v.extractLsb' 0 1 = 1#1 then g 3 else g 2)
        else (if v.extractLsb' 0 1 = 1#1 then g 1 else g 0))) = g v.toFin := by
  revert v; apply fin8_eta <;> rfl

theorem sel8_eval {w : Nat} (ws : Wires W) (x : Ref R W 3) (f : Fin 8 → E w) :
    (sel8 x f).eval s ws = (f (x.val s ws).toFin).eval s ws := by
  exact pick8 (fun k => (f k).eval s ws) (x.val s ws)

end

/-! ### One cycle -/

/-- The processor and the model have the same program counter, registers, memory, control registers and privilege
    mode. -/
structure Rel (s : State R M) (st : Stage3State) : Prop where
  pc   : s.reg .pc = st.pc
  regs : ∀ r, r ≠ 0#5 → s.mem .regs r = st.regs r
  ram  : ∀ a, inDram a = true → ramByte s a = st.mem a
  csr  : ∀ c, s.reg (.csr c) = csrOf st c
  priv : s.reg .priv = st.privMode

section
variable {s : State R M}

theorem phase_exec (h : s.reg .phase = Phase.exec) :
    val s .inFetch = 0#1 ∧ val s .inExec = 1#1 ∧ val s .inMem = 0#1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

theorem late_eq : val s .late =
    val s .inMem ||| (val s .inMulDiv &&& BitVec.ofBool (s.reg .cnt == 0#7)) := by
  rw [val_eq, show val s .inMulDiv &&& BitVec.ofBool (s.reg .cnt == 0#7) = val s .mdDone from (val_eq s .mdDone).symm]
  rfl

theorem exec_not_late (h : s.reg .phase = Phase.exec) : val s .inMulDiv = 0#1 ∧ val s .late = 0#1 := by
  have : val s .inMulDiv = 0#1 := by rw [val_eq]; simp only [wire, Expr.eval, Ref.val, h]; decide
  exact ⟨this, by rw [late_eq, this, (phase_exec h).2.2, BitVec.zero_and]; rfl⟩

theorem mdStart_eq (h : s.reg .phase = Phase.exec) : val s .mdStart = val s .isMulDiv := by
  rw [val_eq]; change val s .inExec &&& val s .isMulDiv = _; rw [(phase_exec h).2.1]
  generalize val s .isMulDiv = x; revert x; decide

/-- This cycle changes no control register and not the mode. -/
structure Quiet (s : State R M) : Prop where
  begins  : val s .begins = 0#1
  inTrap  : val s .inTrap = 0#1
  csrWe   : val s .csrWe = 0#1
  returns : val s .inExec &&& val s .returns = 0#1

theorem inTrap_eq : val s .inTrap = BitVec.ofBool (s.reg .phase == Phase.trap) := val_eq s _
theorem begins_eq : val s .begins = val s .inFetch &&& ~~~s.reg .physical := val_eq s _
theorem csrWe_eq : val s .csrWe = val s .inExec &&& val s .isCsr &&& val s .csrWrites := val_eq s _
theorem returns_eq : val s .returns = val s .isMret ||| val s .isSret := val_eq s _

theorem quiet_exec (h : s.reg .phase = Phase.exec) (hc : val s .isCsr = 0#1) (hm : val s .isMret = 0#1)
    (hs : val s .isSret = 0#1) : Quiet s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [begins_eq, (phase_exec h).1, BitVec.zero_and]
  · rw [inTrap_eq, h]; rfl
  · rw [csrWe_eq, hc, BitVec.and_zero, BitVec.zero_and]
  · rw [returns_eq, hm, hs, BitVec.or_zero, BitVec.and_zero]

theorem Quiet.csr (q : Quiet s) (c : Csr) : (core.step s).reg (.csr c) = s.reg (.csr c) := by
  change (if val s .begins = 1#1 then _ else if val s .inTrap = 1#1 then _ else if val s .csrWe = 1#1 then _ else
    if val s .inExec &&& val s .returns = 1#1 then _ else s.reg (.csr c)) = _
  rw [q.begins, q.inTrap, q.csrWe, q.returns]; rfl

theorem Quiet.priv (q : Quiet s) : (core.step s).reg .priv = s.reg .priv := by
  have h := q.returns
  change (if val s .inTrap = 1#1 then _ else if val s .inExec &&& val s .isMret = 1#1 then _ else
    if val s .inExec &&& val s .isSret = 1#1 then _ else s.reg .priv) = _
  rw [returns_eq] at h
  have h2 : val s .inExec &&& val s .isMret = 0#1 ∧ val s .inExec &&& val s .isSret = 0#1 := by
    revert h
    generalize val s .inExec = x; generalize val s .isMret = y; generalize val s .isSret = z
    revert x y z; decide
  rw [q.inTrap, h2.1, h2.2]; rfl

theorem not_walking (h1 : s.reg .phase ≠ Phase.walk) (h2 : s.reg .phase ≠ Phase.entry) :
    val s .inWalk = 0#1 ∧ val s .inEntry = 0#1 := by
  constructor <;> rw [val_eq]
  · change BitVec.ofBool (s.reg .phase == Phase.walk) = _; rw [beq_eq_false_iff_ne.mpr h1]; rfl
  · change BitVec.ofBool (s.reg .phase == Phase.entry) = _; rw [beq_eq_false_iff_ne.mpr h2]; rfl

theorem exec_phase (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) :
    (core.step s).reg .phase =
      if val s .trap = 1#1 then Phase.trap else
      if val s .isWfi = 1#1 then Phase.halted else if val s .startLoad = 1#1 then Phase.mem else
      if val s .mdStart = 1#1 then Phase.mulDiv else Phase.fetch := by
  obtain ⟨h0, h1, _⟩ := phase_exec h
  obtain ⟨h2, h3⟩ := not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)
  change (next .phase).eval s (core.settle s) = _
  simp only [next, Expr.eval, Ref.val, h, h0, h1, h2, h3, hx, ↓reduceIte, show ¬ (0#1 = 1#1) from by decide,
    show BitVec.ofBool (Phase.exec == Phase.decode) = 0#1 from rfl]
  rfl

theorem exec_pc (h : s.reg .phase = Phase.exec) (ht : val s .trap = 0#1)
    (hl : val s .startLoad = 0#1) (hm : val s .mdStart = 0#1) : (core.step s).reg .pc = val s .npc := by
  obtain ⟨_, h1, _⟩ := phase_exec h
  have h2 := (exec_not_late h).2
  have h3 : val s .inTrap = 0#1 := by rw [inTrap_eq, h]; rfl
  change (next .pc).eval s (core.settle s) = _
  simp only [next, Expr.eval, Ref.val, h1, h2, h3, ht, hl, hm]; rfl

theorem exec_pc_stay (h : s.reg .phase = Phase.exec)
    (hs : val s .trap = 1#1 ∨ val s .startLoad = 1#1 ∨ val s .mdStart = 1#1) :
    (core.step s).reg .pc = s.reg .pc := by
  obtain ⟨_, h1, _⟩ := phase_exec h
  have h2 := (exec_not_late h).2
  have h3 : val s .inTrap = 0#1 := by rw [inTrap_eq, h]; rfl
  change (next .pc).eval s (core.settle s) = _
  have : val s .trap ||| val s .startLoad ||| val s .mdStart = 1#1 := by
    revert hs
    generalize val s .trap = y
    generalize val s .startLoad = z
    generalize val s .mdStart = u
    revert y z u; decide
  simp only [next, Expr.eval, Ref.val, h1, h2, h3, this]; rfl

theorem step_regs (r : BitVec 5) :
    (core.step s).mem .regs r = if val s .writeRd = 1#1 ∧ r = val s .rd then val s .result else s.mem .regs r := rfl

theorem writeReg3_regs (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) (r : BitVec 5) :
    (writeReg3 st rd v).regs r = if rd ≠ 0#5 ∧ r = rd then v else st.regs r := by
  unfold writeReg3
  by_cases h : rd = 0#5
  · simp [h]
  · simp [h]

theorem writeReg3_mem (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) : (writeReg3 st rd v).mem = st.mem := by
  unfold writeReg3; split <;> rfl

theorem step_ram_same (hs : val s .store = 0#1) (a : BitVec 64) : ramByte (core.step s) a = ramByte s a := by
  change (if ((write (.bank _)).en.eval s (core.settle s) = 1#1 ∧ _) then _ else _) = _
  have : (write (.bank (a.extractLsb' 0 3).toFin)).en.eval s (core.settle s) = 0#1 := by
    simp only [write, Expr.eval, Ref.val, hs, BitVec.zero_and]
  exact ite_eq_right (fun h => absurd (this.symm.trans h.1) (by decide))

theorem step_ram_store (hs : val s .store = 1#1) {st : Stage3State} (hr : Rel s st) {n : BitVec 3}
    (hsize : val s .size = n) (h0 : inDram (val s .addr) = true)
    (h1 : inDram (val s .addr + n.zeroExtend 64) = true) (a : BitVec 64) (ha : inDram a = true) :
    ramByte (core.step s) a = writeBytes st.mem (val s .addr) (s.reg .b) n.toNat a := by
  have hlane : val s (.lane (a.extractLsb' 0 3).toFin) = (a - val s .addr).extractLsb' 0 3 := by
    rw [val_eq, ← lane_eq]; rfl
  have hen : (write (.bank (a.extractLsb' 0 3).toFin)).en.eval s (core.settle s) =
      BitVec.ofBool (!BitVec.ult n (a.extractLsb' 0 3 - (val s .addr).extractLsb' 0 3)) := by
    simp only [write, Expr.eval, Ref.val, hs, hsize, hlane, lane_eq]
    cases BitVec.ult n ((a - val s .addr).extractLsb' 0 3) <;> rfl
  have hrow : (write (.bank (a.extractLsb' 0 3).toFin)).addr.eval s (core.settle s) =
      rowOf (val s .addr) (a.extractLsb' 0 3).toFin := by
    change (val s (.row _)).extractLsb' 3 13 = _
    rw [val_eq]; rfl
  have hdata : (write (.bank (a.extractLsb' 0 3).toFin)).data.eval s (core.settle s) =
      byteOf (s.reg .b) ((a - val s .addr).extractLsb' 0 3).toNat := by
    simp only [write, sel8_eval, Ref.val, hlane, wi]; rfl
  change (if ((write (.bank _)).en.eval s (core.settle s) = 1#1 ∧
    a.extractLsb' 3 13 = (write (.bank _)).addr.eval s (core.settle s)) then
      (write (.bank _)).data.eval s (core.settle s) else ramByte s a) = _
  simp only [hen, hrow, hdata, ofBool_eq_one, Bool.not_eq_true', lane_iff h0 h1 ha, writeBytes, hr.ram a ha]
  split
  · rename_i hle
    have : ((a - val s .addr).extractLsb' 0 3).toNat = (a - val s .addr).toNat := by
      rw [toNat_part]; have := n.isLt; omega
    rw [this]
  · rfl

/-- An instruction that writes a register (or `x0`) and goes to `p`. -/
theorem exec_write (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st)
    (q : Quiet s) (ht : val s .trap = 0#1) (hw : val s .isWfi = 0#1)
    (hl : val s .startLoad = 0#1) (hm : val s .mdStart = 0#1) (hs : val s .store = 0#1)
    (hen : val s .writeRd = BitVec.ofBool (!(val s .rd == 0#5))) {rd : BitVec 5} (hrd : val s .rd = rd)
    {v p : BitVec 64} (hv : val s .result = v) (hp : val s .npc = p) :
    (core.step s).reg .phase = Phase.fetch ∧ Rel (core.step s) { writeReg3 st rd v with pc := p } := by
  subst hrd hv hp
  refine ⟨?_, exec_pc h ht hl hm, fun r hr0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩
  · rw [exec_phase h hx, ht, hw, hl, hm]; rfl
  · simp only [step_regs, hen, ofBool_eq_one, hr.regs r hr0]
    change _ = (writeReg3 st _ _).regs r
    rw [writeReg3_regs]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  · rw [step_ram_same hs, hr.ram a ha]
    change _ = (writeReg3 st _ _).mem a
    rw [writeReg3_mem]
  · rw [q.csr, hr.csr]
    change _ = csrOf (writeReg3 st _ _) c
    rw [csrOf_writeReg]
  · rw [q.priv, hr.priv]
    change _ = (writeReg3 st _ _).privMode
    rw [priv_writeReg]

/-- An instruction that writes no register and goes to `p`. -/
theorem exec_go (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st)
    (q : Quiet s) (ht : val s .trap = 0#1) (hw : val s .isWfi = 0#1)
    (hl : val s .startLoad = 0#1) (hm : val s .mdStart = 0#1) (hs : val s .store = 0#1) (hen : val s .writeRd = 0#1)
    {p : BitVec 64} (hp : val s .npc = p) :
    (core.step s).reg .phase = Phase.fetch ∧ Rel (core.step s) { st with pc := p } := by
  subst hp
  refine ⟨?_, exec_pc h ht hl hm, fun r hr0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩
  · rw [exec_phase h hx, ht, hw, hl, hm]; rfl
  · simp only [step_regs, hen, hr.regs r hr0]; rfl
  · rw [step_ram_same hs, hr.ram a ha]
  · rw [q.csr, hr.csr]; rfl
  · rw [q.priv, hr.priv]

/-- A store of `n + 1` bytes. -/
theorem exec_store (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st)
    (q : Quiet s) (ht : val s .trap = 0#1) (hw : val s .isWfi = 0#1)
    (hl : val s .startLoad = 0#1) (hm : val s .mdStart = 0#1) (hs : val s .store = 1#1) (hen : val s .writeRd = 0#1) {n : BitVec 3}
    (hsize : val s .size = n) (h0 : inDram (val s .addr) = true)
    (h1 : inDram (val s .addr + n.zeroExtend 64) = true) {p : BitVec 64} (hp : val s .npc = p) :
    (core.step s).reg .phase = Phase.fetch ∧
      Rel (core.step s) { st with mem := writeBytes st.mem (val s .addr) (s.reg .b) n.toNat, pc := p } := by
  subst hp
  refine ⟨?_, exec_pc h ht hl hm, fun r hr0 => ?_, fun a ha => step_ram_store hs hr hsize h0 h1 a ha,
    fun c => ?_, by rw [q.priv, hr.priv]⟩
  · rw [exec_phase h hx, ht, hw, hl, hm]; rfl
  · simp only [step_regs, hen, hr.regs r hr0]; rfl
  · rw [q.csr, hr.csr]; rfl

/-- Registers, memory, control registers and mode are those of the model, but not the program counter. -/
structure RelData (s : State R M) (st : Stage3State) : Prop where
  regs : ∀ r, r ≠ 0#5 → s.mem .regs r = st.regs r
  ram  : ∀ a, inDram a = true → ramByte s a = st.mem a
  csr  : ∀ c, s.reg (.csr c) = csrOf st c
  priv : s.reg .priv = st.privMode

theorem Rel.data {st : Stage3State} (hr : Rel s st) : RelData s st := ⟨hr.regs, hr.ram, hr.csr, hr.priv⟩

theorem RelData.rel {st : Stage3State} (hr : RelData s st) (h : s.reg .pc = st.pc) : Rel s st :=
  ⟨h, hr.regs, hr.ram, hr.csr, hr.priv⟩

theorem data_same {st : Stage3State} (hr : RelData s st) (q : Quiet s) (hs : val s .store = 0#1)
    (hen : val s .writeRd = 0#1) : RelData (core.step s) st :=
  ⟨fun r hr0 => by simp only [step_regs, hen, hr.regs r hr0]; rfl,
   fun a ha => by rw [step_ram_same hs, hr.ram a ha], fun c => by rw [q.csr, hr.csr], by rw [q.priv, hr.priv]⟩

theorem exec_trap (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st) (q : Quiet s)
    (ht : val s .trap = 1#1) (hs : val s .store = 0#1) (hen : val s .writeRd = 0#1) :
    (core.step s).reg .phase = Phase.trap ∧ RelData (core.step s) st ∧ (core.step s).reg .pc = st.pc :=
  ⟨by rw [exec_phase h hx, ht]; rfl, data_same hr.data q hs hen, (exec_pc_stay h (.inl ht)).trans hr.pc⟩

theorem exec_cause (h : s.reg .phase = Phase.exec) :
    (core.step s).reg .cause = (if val s .isEcall = 1#1 then
        (if BitVec.ofBool (s.reg .priv == PRIV_U) = 1#1 then 8#4 else if BitVec.ofBool (s.reg .priv == PRIV_S) = 1#1 then 9#4
          else 11#4) else if val s .isEbreak = 1#1 then 3#4 else
      if val s .illegal = 1#1 then 2#4 else if val s .jump = 1#1 then 0#4 else
      val s .accCause) := by
  obtain ⟨h0, h1, _⟩ := phase_exec h
  change (next .cause).eval s (core.settle s) = _
  simp only [next, Expr.eval, Ref.val, h1]; rfl

theorem exec_tval (h : s.reg .phase = Phase.exec) :
    (core.step s).reg .tval = (if val s .isEcall ||| val s .isEbreak = 1#1 then 0#64 else
      if val s .illegal = 1#1 then (s.reg .ir).zeroExtend 64 else if val s .jump = 1#1 then val s .target else
      val s .faultVa) := by
  obtain ⟨_, h1, _⟩ := phase_exec h
  change (next .tval).eval s (core.settle s) = _
  simp only [next, Expr.eval, Ref.val, h1]; rfl

/-! ### Which instruction -/

/-- The groups of instructions that the processor tells apart. -/
inductive Kind where
  | lui | auipc | jal | jalr | branch | load | store | imm | reg | immW | regW | fence | ecall | ebreak | wfi | mulDiv
  | csr | mret | sret | illegal
  deriving DecidableEq

/-- The decoder signals for a word of the group `k`. -/
structure Flags (s : State R M) (k : Kind) : Prop where
  lui    : val s .isLui    = if k = .lui then 1#1 else 0#1
  auipc  : val s .isAuipc  = if k = .auipc then 1#1 else 0#1
  jal    : val s .isJal    = if k = .jal then 1#1 else 0#1
  jalr   : val s .isJalr   = if k = .jalr then 1#1 else 0#1
  branch : val s .isBranch = if k = .branch then 1#1 else 0#1
  load   : val s .isLoad   = if k = .load then 1#1 else 0#1
  store  : val s .isStore  = if k = .store then 1#1 else 0#1
  imm    : val s .isImm    = if k = .imm then 1#1 else 0#1
  reg    : val s .isReg    = if k = .reg then 1#1 else 0#1
  immW   : val s .isImmW   = if k = .immW then 1#1 else 0#1
  regW   : val s .isRegW   = if k = .regW then 1#1 else 0#1
  fence  : val s .isFence  = if k = .fence then 1#1 else 0#1
  ecall  : val s .isEcall  = if k = .ecall then 1#1 else 0#1
  ebreak : val s .isEbreak = if k = .ebreak then 1#1 else 0#1
  wfi    : val s .isWfi    = if k = .wfi then 1#1 else 0#1
  mulDiv : val s .isMulDiv = if k = .mulDiv then 1#1 else 0#1
  csr    : val s .isCsr    = if k = .csr then 1#1 else 0#1
  mret   : val s .isMret   = if k = .mret then 1#1 else 0#1
  sret   : val s .isSret   = if k = .sret then 1#1 else 0#1

theorem Flags.illegal {k : Kind} (f : Flags s k) : val s .illegal = if k = .illegal then 1#1 else 0#1 := by
  rw [val_eq]
  simp only [wire, Expr.eval, Ref.val, f.lui, f.auipc, f.jal, f.jalr, f.branch, f.load, f.store, f.imm, f.reg, f.immW,
    f.regW, f.fence, f.ecall, f.ebreak, f.wfi, f.mulDiv, f.csr, f.mret, f.sret]
  cases k <;> decide

/-- Only the three groups for control registers change them in the phase `exec`. -/
theorem Flags.quiet {k : Kind} (f : Flags s k) (h : s.reg .phase = Phase.exec) (hk : k ≠ .csr ∧ k ≠ .mret ∧ k ≠ .sret) :
    Quiet s :=
  quiet_exec h (by rw [f.csr, ite_eq_right hk.1]) (by rw [f.mret, ite_eq_right hk.2.1])
    (by rw [f.sret, ite_eq_right hk.2.2])

theorem needWalk_eq : val s .needWalk = (val s .inFetch ||| (val s .inExec &&& (val s .isLoad ||| val s .isStore))) &&&
    ~~~s.reg .physical &&& (s.reg (.csr .satp)).extractLsb' 63 1 &&& ~~~BitVec.ofBool (val s .accPriv == PRIV_M) := val_eq s _

theorem startWalk_zero (h : val s .needWalk = 0#1) : val s .startWalk = 0#1 := by
  rw [val_eq]; change val s .needWalk &&& _ = _; rw [h, BitVec.zero_and]

/-- Only loads and stores have an address to translate in the phase `exec`. -/
theorem Flags.stays {k : Kind} (f : Flags s k) (h : s.reg .phase = Phase.exec) (hk : k ≠ .load ∧ k ≠ .store) :
    val s .startWalk = 0#1 := by
  apply startWalk_zero
  rw [needWalk_eq, (phase_exec h).1, f.load, f.store, ite_eq_right hk.1, ite_eq_right hk.2]
  simp

theorem start0 (h : s.reg .phase = Phase.exec) {k : Kind} (f : Flags s k) (hk : k ≠ .mulDiv) : val s .mdStart = 0#1 := by
  rw [mdStart_eq h, f.mulDiv, ite_eq_right hk]

theorem trap_eq : val s .trap =
    val s .illegal ||| val s .isEcall ||| val s .isEbreak ||| val s .misaligned ||| val s .memFault := val_eq s _
theorem jump_eq : val s .jump = val s .isJal ||| val s .isJalr ||| (val s .isBranch &&& val s .taken) := val_eq s _
theorem misaligned_eq :
    val s .misaligned = val s .jump &&& ~~~BitVec.ofBool ((val s .target).extractLsb' 0 2 == 0#2) := val_eq s _
theorem memFault_eq : val s .memFault =
    (val s .isLoad ||| val s .isStore) &&&
      ~~~(val s .permitted &&& (val s .inRam ||| (val s .isByte &&& val s .isUart))) := val_eq s _
theorem npc_eq {k : Kind} (f : Flags s k) (hk : k ≠ .csr ∧ k ≠ .mret ∧ k ≠ .sret) :
    val s .npc = if val s .jump = 1#1 then val s .target else s.reg .pc + 4#64 := by
  rw [val_eq, show s.reg .pc + 4#64 = val s .pc4 from (val_eq s .pc4).symm]
  change (if val s .returns = 1#1 then _ else _) = _
  rw [returns_eq, f.mret, f.sret, ite_eq_right hk.2.1, ite_eq_right hk.2.2]; rfl
theorem startLoad_eq (h : s.reg .phase = Phase.exec) : val s .startLoad =
    val s .isLoad &&& (val s .permitted &&& val s .inRam) := by
  rw [val_eq]; change val s .inExec &&& _ &&& _ = _; rw [(phase_exec h).2.1]
  change 1#1 &&& val s .isLoad &&& (val s .permitted &&& val s .inRam) = _
  generalize val s .isLoad = x; generalize val s .permitted &&& val s .inRam = y; revert x y; decide
theorem store_eq (h : s.reg .phase = Phase.exec) : val s .store =
    val s .isStore &&& (val s .permitted &&& val s .inRam) := by
  rw [val_eq]; change val s .inExec &&& _ &&& _ = _; rw [(phase_exec h).2.1]
  change 1#1 &&& val s .isStore &&& (val s .permitted &&& val s .inRam) = _
  generalize val s .isStore = x; generalize val s .permitted &&& val s .inRam = y; revert x y; decide
theorem loadUart_eq : val s .loadUart = val s .isLoad &&& val s .isByte &&& val s .isUart := val_eq s _
theorem storeUart_eq : val s .storeUart =
    val s .isStore &&& val s .isByte &&& (val s .permitted &&& val s .isUart) := val_eq s _
theorem uartValid_eq (h : s.reg .phase = Phase.exec) : val s .uartValid =
    val s .storeUart &&& BitVec.ofBool ((val s .addr).extractLsb' 0 3 == 0#3) := by
  rw [val_eq]; change val s .inExec &&& val s .storeUart &&& _ = _; rw [(phase_exec h).2.1]
  change 1#1 &&& val s .storeUart &&& BitVec.ofBool ((val s .addr).extractLsb' 0 3 == 0#3) = _
  generalize val s .storeUart = x; generalize BitVec.ofBool _ = y; revert x y; decide
private theorem and_true4 (x : BitVec 1) : 0#1 ||| (1#1 &&& ~~~0#1 &&& x) = x := by revert x; decide
theorem writeRd_eq (h : s.reg .phase = Phase.exec) {k : Kind} (f : Flags s k) (ht : val s .trap = 0#1) :
    val s .writeRd = ~~~BitVec.ofBool (val s .rd == 0#5) &&&
      (val s .isLui ||| val s .isAuipc ||| val s .isJal ||| val s .isJalr ||| val s .isImm ||| val s .isReg |||
        val s .isImmW ||| val s .isRegW ||| val s .loadUart ||| if k = .csr then 1#1 else 0#1) := by
  rw [val_eq, ← f.csr]
  change _ &&& (val s .late ||| (val s .inExec &&& ~~~val s .trap &&& _)) = _
  rw [(phase_exec h).2.1, (exec_not_late h).2, ht]
  change _ &&& (0#1 ||| (1#1 &&& ~~~0#1 &&& (val s .isLui ||| val s .isAuipc ||| val s .isJal |||
    val s .isJalr ||| val s .isImm ||| val s .isReg ||| val s .isImmW ||| val s .isRegW ||| val s .loadUart ||| val s .isCsr))) = _
  exact congrArg _ (and_true4 _)
theorem result_eq (h : s.reg .phase = Phase.exec) {k : Kind} (f : Flags s k) (hk : k ≠ .csr) : val s .result =
    if val s .isLui = 1#1 then val s .immUx else if val s .isAuipc = 1#1 then s.reg .pc + val s .immUx else
    if val s .isJal ||| val s .isJalr = 1#1 then s.reg .pc + 4#64 else
    if val s .isImmW ||| val s .isRegW = 1#1 then val s .aluwx else
    if val s .isLoad = 1#1 then (if BitVec.ofBool ((val s .addr).extractLsb' 0 3 == 5#3) = 1#1 then 0x60#64 else 0#64)
    else val s .alu := by
  rw [val_eq]
  change (if val s .inMem = 1#1 then _ else if val s .inMulDiv = 1#1 then _ else if val s .isCsr = 1#1 then _ else _) = _
  rw [(phase_exec h).2.2, (exec_not_late h).1, f.csr, ite_eq_right hk, show s.reg .pc + 4#64 = val s .pc4 from (val_eq s .pc4).symm]; rfl

/-! ### Groups that only compute -/

/-- What this cycle sends to the UART. -/
def tx (s : State R M) : List (BitVec 8) := if val s .uartValid = 1#1 then [val s .uartByte] else []

/-- The processor is in one of the two phases of a walk. -/
def Walks (s : State R M) : Prop := s.reg .phase = Phase.walk ∨ s.reg .phase = Phase.entry

/-- The processor has executed one instruction and is ready for the next one. `out` was sent. -/
structure Went (s s' : State R M) (st st' : Stage3State) : Prop where
  exec  : s.reg .phase = Phase.exec
  phase : s'.reg .phase = Phase.fetch
  rel   : Rel s' st'
  sent  : st'.uartTx = st.uartTx ++ tx s

theorem writeReg3_uart (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) : (writeReg3 st rd v).uartTx = st.uartTx := by
  unfold writeReg3; split <;> rfl

theorem tx_nil (h : s.reg .phase = Phase.exec) {k : Kind} (f : Flags s k) (hk : k ≠ .store) : tx s = [] := by
  have : val s .uartValid = 0#1 := by
    rw [uartValid_eq h, storeUart_eq, f.store, ite_eq_right hk]
    simp only [BitVec.zero_and]
  rw [tx, this]; rfl

/-- Instructions without memory access, jump or exception that write `rd`. -/
theorem went_compute (h : s.reg .phase = Phase.exec) {st : Stage3State} (hr : Rel s st) {k : Kind} (f : Flags s k)
    (hk : k = .lui ∨ k = .auipc ∨ k = .imm ∨ k = .reg ∨ k = .immW ∨ k = .regW) {rd : BitVec 5} {v : BitVec 64}
    (hrd : val s .rd = rd) (hv : val s .result = v) :
    Went s (core.step s) st { writeReg3 st rd v with pc := st.pc + 4#64 } := by
  have hj : val s .jump = 0#1 := by
    rw [jump_eq, f.jal, f.jalr, f.branch]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hl : val s .isLoad = 0#1 := by rw [f.load]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hs : val s .isStore = 0#1 := by rw [f.store]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have ht : val s .trap = 0#1 := by
    rw [trap_eq, f.illegal, f.ecall, f.ebreak, misaligned_eq, memFault_eq, hj, hl, hs]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := exec_write h (f.stays h (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hr (f.quiet h (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) ht
    (by rw [f.wfi]; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by rw [startLoad_eq h, hl, BitVec.zero_and])
    (start0 h f (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (by rw [store_eq h, hs, BitVec.zero_and])
    (by
      rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> cases val s .rd == 0#5 <;> simp)
    hrd hv (p := st.pc + 4#64) (by rw [npc_eq f (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hj, hr.pc]; rfl)
  refine ⟨h, h1, h2, ?_⟩
  rw [tx_nil h f (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), List.append_nil]
  exact writeReg3_uart _ _ _

/-! ### Jumps, branches and exceptions -/

theorem trap3_uart (st : Stage3State) (cause tval : BitVec 64) : (trap3 st cause tval).uartTx = st.uartTx := by
  unfold trap3; dsimp only; split <;> rfl

theorem trap3_halted (st : Stage3State) (cause tval : BitVec 64) : (trap3 st cause tval).halted = st.halted := by
  unfold trap3; dsimp only; split <;> rfl

/-- The address of the next instruction is not translated yet. -/
theorem phys_fetch (h1 : s.reg .phase ≠ Phase.walk) (h2 : s.reg .phase ≠ Phase.entry)
    (h : (core.step s).reg .phase = Phase.fetch) : (core.step s).reg .physical = 0#1 := by
  obtain ⟨w1, w2⟩ := not_walking h1 h2
  change val s .startWalk ||| val s .inWalk ||| val s .inEntry = _
  rw [w1, w2]
  have two (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
  rcases two (val s .startWalk) with hx | hx
  · rw [hx]; rfl
  · change (if val s .startWalk = 1#1 then Phase.walk else _) = _ at h
    rw [hx, ite_eq_left rfl] at h
    exact absurd h (by decide)

/-- The processor is at an exception in `st`, with the cause and value that lead the model to `st'`. -/
structure Trapped (s' : State R M) (st st' : Stage3State) : Prop where
  phase : s'.reg .phase = Phase.trap
  rel   : Rel s' st
  out   : st' = trap3 st ((s'.reg .cause).zeroExtend 64) (s'.reg .tval)

theorem trapped_of (h : s.reg .phase = Phase.exec) {st : Stage3State} (hr : Rel s st) {k : Kind}
    (f : Flags s k) (hk : k ≠ .csr ∧ k ≠ .mret ∧ k ≠ .sret) (ht : val s .trap = 1#1) (hs : val s .store = 0#1)
    {cause tval : BitVec 64} (hx : val s .startWalk = 0#1)
    (hc : (core.step s).reg .cause = cause.extractLsb' 0 4) (hc' : (cause.extractLsb' 0 4).zeroExtend 64 = cause)
    (hv : (core.step s).reg .tval = tval) : Trapped (core.step s) st (trap3 st cause tval) := by
  have hen : val s .writeRd = 0#1 := by
    rw [val_eq]
    change _ &&& (val s .late ||| (val s .inExec &&& ~~~val s .trap &&& _)) = _
    rw [(phase_exec h).2.1, (exec_not_late h).2, ht]
    change _ &&& (0#1 ||| (1#1 &&& ~~~1#1 &&& _)) = _
    generalize (_ : BitVec 1) = x
    simp
  obtain ⟨h1, h2, h3⟩ := exec_trap h hx hr (f.quiet h hk) ht hs hen
  exact ⟨h1, h2.rel h3, by rw [hc, hc', hv]⟩

theorem misaligned_iff (t : BitVec 64) : jumpMisaligned t = !(t.extractLsb' 0 2 == 0#2) := by
  have : t.toNat % 4 = 0 ↔ t.extractLsb' 0 2 = 0#2 := by
    rw [← BitVec.toNat_inj, toNat_part, BitVec.toNat_ofNat]; omega
  cases h : jumpMisaligned t
  · rw [jumpMisaligned_eq_false_iff, this] at h; rw [h]; rfl
  · have h' : ¬ jumpMisaligned t = false := by rw [h]; decide
    rw [jumpMisaligned_eq_false_iff, this] at h'
    rw [beq_eq_false_iff_ne.mpr h']; rfl

/-- `jal` and `jalr`. -/
theorem went_jump (h : s.reg .phase = Phase.exec) {st : Stage3State} (hr : Rel s st) {k : Kind} (f : Flags s k)
    (hk : k = .jal ∨ k = .jalr) {rd : BitVec 5} (hrd : val s .rd = rd) {t : BitVec 64} (htgt : val s .target = t)
    (hm : jumpMisaligned t = false) :
    Went s (core.step s) st { writeReg3 st rd (st.pc + 4#64) with pc := t } := by
  have hj : val s .jump = 1#1 := by
    rw [jump_eq, f.jal, f.jalr, f.branch]; rcases hk with rfl | rfl <;> simp
  have hl : val s .isLoad = 0#1 := by rw [f.load]; rcases hk with rfl | rfl <;> rfl
  have hs : val s .isStore = 0#1 := by rw [f.store]; rcases hk with rfl | rfl <;> rfl
  have hm' : ((val s .target).extractLsb' 0 2 == 0#2) = true := by
    rw [htgt]; rw [misaligned_iff] at hm; simpa using hm
  have ht : val s .trap = 0#1 := by
    rw [trap_eq, f.illegal, f.ecall, f.ebreak, misaligned_eq, memFault_eq, hj, hl, hs, hm']
    rcases hk with rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := exec_write h (f.stays h (by rcases hk with rfl | rfl <;> decide)) hr (f.quiet h (by rcases hk with rfl | rfl <;> decide)) ht
    (by rw [f.wfi]; rcases hk with rfl | rfl <;> rfl)
    (by rw [startLoad_eq h, hl, BitVec.zero_and])
    (start0 h f (by rcases hk with rfl | rfl <;> decide))
    (by rw [store_eq h, hs, BitVec.zero_and])
    (by
      rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]
      rcases hk with rfl | rfl <;> cases val s .rd == 0#5 <;> simp)
    hrd (v := st.pc + 4#64) (by
      rw [result_eq h f (by rcases hk with rfl | rfl <;> decide), f.lui, f.auipc, f.jal, f.jalr, hr.pc]; rcases hk with rfl | rfl <;> rfl)
    (p := t) (by rw [npc_eq f (by rcases hk with rfl | rfl <;> decide), hj, htgt]; rfl)
  refine ⟨h, h1, h2, ?_⟩
  rw [tx_nil h f (by rcases hk with rfl | rfl <;> decide), List.append_nil]
  exact writeReg3_uart _ _ _

theorem jump_trapped (h : s.reg .phase = Phase.exec) {st : Stage3State} (hr : Rel s st) {k : Kind}
    (f : Flags s k) (hk : k = .jal ∨ k = .jalr ∨ k = .branch ∧ val s .taken = 1#1) {t : BitVec 64}
    (htgt : val s .target = t) (hm : jumpMisaligned t = true) :
    Trapped (core.step s) st (trap3 st CAUSE_FETCH_MISALIGNED t) := by
  have hj : val s .jump = 1#1 := by
    rw [jump_eq, f.jal, f.jalr, f.branch]; rcases hk with rfl | rfl | ⟨rfl, h⟩ <;> simp [*]
  have hs : val s .isStore = 0#1 := by rw [f.store]; rcases hk with rfl | rfl | ⟨rfl, _⟩ <;> rfl
  have hm' : ((val s .target).extractLsb' 0 2 == 0#2) = false := by
    rw [htgt]; rw [misaligned_iff] at hm; simpa using hm
  refine trapped_of h hr f (by rcases hk with rfl | rfl | ⟨rfl, _⟩ <;> decide) (by
      rw [trap_eq, misaligned_eq, hj, hm']
      generalize val s .illegal = a; generalize val s .isEcall = b; generalize val s .isEbreak = c
      generalize val s .memFault = d
      revert a b c d; decide)
    (by rw [store_eq h, hs, BitVec.zero_and]) (f.stays h (by rcases hk with rfl | rfl | ⟨rfl, _⟩ <;> decide)) ?_ rfl ?_
  · rw [exec_cause h, f.ecall, f.ebreak, f.illegal, hj]; rcases hk with rfl | rfl | ⟨rfl, _⟩ <;> rfl
  · rw [exec_tval h, f.ecall, f.ebreak, f.illegal, hj, htgt]; rcases hk with rfl | rfl | ⟨rfl, _⟩ <;> rfl

/-- A branch, taken or not. -/
theorem went_branch (h : s.reg .phase = Phase.exec) {st : Stage3State} (hr : Rel s st) (f : Flags s .branch)
    {t : BitVec 64} (htgt : val s .target = t) {take : Bool} (htk : val s .taken = BitVec.ofBool take)
    (hm : (take && jumpMisaligned t) = false) :
    Went s (core.step s) st { st with pc := if take then t else st.pc + 4#64 } := by
  have hj : val s .jump = BitVec.ofBool take := by
    rw [jump_eq, f.jal, f.jalr, f.branch, htk]; cases take <;> decide
  have hl : val s .isLoad = 0#1 := f.load
  have hs : val s .isStore = 0#1 := f.store
  have hm' : val s .misaligned = 0#1 := by
    rw [misaligned_eq, hj, htgt]
    rw [misaligned_iff] at hm
    cases take
    · simp
    · simp only [Bool.true_and, Bool.not_eq_false'] at hm; rw [hm]; decide
  have ht : val s .trap = 0#1 := by
    rw [trap_eq, f.illegal, f.ecall, f.ebreak, memFault_eq, hl, hs, hm']; simp
  obtain ⟨h1, h2⟩ := exec_go h (f.stays h (by decide)) hr (f.quiet h (by decide)) ht f.wfi
    (by rw [startLoad_eq h, hl, BitVec.zero_and]) (start0 h f (by decide)) (by rw [store_eq h, hs, BitVec.zero_and])
    (by rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]; simp)
    (p := if take then t else st.pc + 4#64) (by rw [npc_eq f (by decide), hj, htgt, hr.pc]; cases take <;> rfl)
  exact ⟨h, h1, h2, by rw [tx_nil h f (by decide), List.append_nil]⟩

theorem went_fence (h : s.reg .phase = Phase.exec) {st : Stage3State} (hr : Rel s st) (f : Flags s .fence) :
    Went s (core.step s) st { st with pc := st.pc + 4#64 } := by
  have hj : val s .jump = 0#1 := by rw [jump_eq, f.jal, f.jalr, f.branch]; simp
  have hl : val s .isLoad = 0#1 := f.load
  have hs : val s .isStore = 0#1 := f.store
  have ht : val s .trap = 0#1 := by
    rw [trap_eq, f.illegal, f.ecall, f.ebreak, memFault_eq, hl, hs, misaligned_eq, hj]; simp
  obtain ⟨h1, h2⟩ := exec_go h (f.stays h (by decide)) hr (f.quiet h (by decide)) ht f.wfi
    (by rw [startLoad_eq h, hl, BitVec.zero_and]) (start0 h f (by decide)) (by rw [store_eq h, hs, BitVec.zero_and])
    (by rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]; simp)
    (p := st.pc + 4#64) (by rw [npc_eq f (by decide), hj, hr.pc]; rfl)
  exact ⟨h, h1, h2, by rw [tx_nil h f (by decide), List.append_nil]⟩

/-- `wfi` stops both. -/
theorem halted_wfi (h : s.reg .phase = Phase.exec) {st : Stage3State} (hr : Rel s st) (f : Flags s .wfi) :
    (core.step s).reg .phase = Phase.halted ∧ Rel (core.step s) { st with halted := true, pc := st.pc + 4#64 } := by
  have hj : val s .jump = 0#1 := by rw [jump_eq, f.jal, f.jalr, f.branch]; simp
  have hl : val s .isLoad = 0#1 := f.load
  have hs : val s .isStore = 0#1 := f.store
  have ht : val s .trap = 0#1 := by
    rw [trap_eq, f.illegal, f.ecall, f.ebreak, memFault_eq, hl, hs, misaligned_eq, hj]; simp
  have hsl : val s .startLoad = 0#1 := by rw [startLoad_eq h, hl, BitVec.zero_and]
  have hd := data_same hr.data (f.quiet h (by decide)) (by rw [store_eq h, hs, BitVec.zero_and])
    (by rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]; simp)
  refine ⟨by rw [exec_phase h (f.stays h (by decide)), ht, f.wfi]; rfl, ?_, hd.regs, hd.ram, hd.csr, hd.priv⟩
  rw [exec_pc h ht hsl (start0 h f (by decide)), npc_eq f (by decide), hj, hr.pc]; rfl

/-- The cause of an `ecall` in the mode `p`. -/
def ecallCause (p : BitVec 2) : BitVec 64 :=
  if p == PRIV_U then CAUSE_ECALL_U else if p == PRIV_S then CAUSE_ECALL_S else CAUSE_ECALL_M

theorem ecallCause_eq (p : BitVec 2) :
    (if BitVec.ofBool (p == PRIV_U) = 1#1 then 8#4 else if BitVec.ofBool (p == PRIV_S) = 1#1 then 9#4 else 11#4) =
      (ecallCause p).extractLsb' 0 4 ∧ ((ecallCause p).extractLsb' 0 4).zeroExtend 64 = ecallCause p := by
  revert p; decide

/-- `ecall`, `ebreak` and words that are no instruction. -/
theorem trapped_system (h : s.reg .phase = Phase.exec) {st : Stage3State} (hr : Rel s st) {k : Kind}
    (f : Flags s k) {cause tval : BitVec 64}
    (hk : k = .ecall ∧ cause = ecallCause st.privMode ∧ tval = 0#64 ∨ k = .ebreak ∧ cause = CAUSE_BREAKPOINT ∧ tval = 0#64 ∨
      k = .illegal ∧ cause = CAUSE_ILLEGAL_INSN ∧ tval = (s.reg .ir).zeroExtend 64) :
    Trapped (core.step s) st (trap3 st cause tval) := by
  have hs : val s .store = 0#1 := by
    rw [store_eq h, f.store]; rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have ht : val s .trap = 1#1 := by
    rw [trap_eq, f.illegal, f.ecall, f.ebreak]
    generalize val s .misaligned = a; generalize val s .memFault = b
    rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> revert a b <;> decide
  refine trapped_of h hr f (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) ht hs
    (f.stays h (by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)) ?_ ?_ ?_
  · rw [exec_cause h, f.ecall, f.ebreak, f.illegal]
    rcases hk with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [hr.priv]; exact (ecallCause_eq _).1
    · rfl
    · rfl
  · rcases hk with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact (ecallCause_eq _).2
    · rfl
    · rfl
  · rw [exec_tval h, f.ecall, f.ebreak, f.illegal]; rcases hk with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> rfl

/-! ### Loads and stores -/

theorem dataSide_exec (h : s.reg .phase = Phase.exec) : val s .dataSide = 1#1 := by
  rw [val_eq]; change val s .inExec ||| _ = _; rw [(phase_exec h).2.1]; exact one_or _

theorem vaddr_eq (h : val s .dataSide = 1#1) : val s .vaddr =
    s.reg .a + (if val s .isStore = 1#1 then val s .immSx else val s .immIx) := by
  rw [val_eq]
  change (if val s .dataSide = 1#1 then _ else _) = _
  rw [h]; rfl

/-- Number of bytes minus 1, from the lowest two bits of `funct3`. -/
def sizeOf (f3 : BitVec 3) : BitVec 3 :=
  ((f3.extractLsb' 0 1 &&& f3.extractLsb' 1 1) ++ f3.extractLsb' 1 1) ++ (f3.extractLsb' 0 1 ||| f3.extractLsb' 1 1)

theorem size_eq (h : s.reg .phase = Phase.exec) : val s .size = sizeOf (val s .f3) := by
  rw [val_eq]
  change (if val s .inWalk = 1#1 then _ else if val s .inExec = 1#1 then _ else _) = _
  rw [(phase_exec h).2.1, (not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)).1]; rfl

theorem inRam_eq : val s .inRam =
    BitVec.ofBool (inDram (val s .addr) && inDram (val s .addr + (val s .size).zeroExtend 64)) := by
  rw [inDram_part, inDram_part, show val s .addr + (val s .size).zeroExtend 64 = val s .last from (val_eq s .last).symm,
    val_eq]
  change BitVec.ofBool _ &&& BitVec.ofBool _ = _
  rw [BitVec.ofBool_and_ofBool]; rfl

/-- The eight addresses of the UART. -/
def inUart (a : BitVec 64) : Bool := UART0_BASE ≤ a && a < UART0_BASE + 8#64

theorem inUart_iff (a : BitVec 64) : inUart a = true ↔ 0x10000000 ≤ a.toNat ∧ a.toNat < 0x10000008 := by
  simp only [inUart, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def]
  exact Iff.rfl

theorem isUart_eq : val s .isUart = BitVec.ofBool (inUart (val s .addr)) := by
  rw [val_eq]
  change BitVec.ofBool ((val s .addr).extractLsb' 3 61 == 0x2000000#61) = _
  congr 1
  rw [Bool.eq_iff_iff, inUart_iff, beq_iff_eq, ← BitVec.toNat_inj, toNat_part, BitVec.toNat_ofNat]
  have := (val s .addr).isLt
  omega

theorem not_both {a : BitVec 64} (h : inDram a = true) : inUart a = false := by
  rw [Bool.eq_false_iff]; intro h'
  rw [inUart_iff] at h'; rw [inDram_iff] at h; omega

theorem uart_offset {a k : BitVec 64} (h : inUart a = true) (hk : k.toNat < 8) :
    (a == UART0_BASE + k) = (a.extractLsb' 0 3 == k.extractLsb' 0 3) := by
  rw [inUart_iff] at h
  have hU : UART0_BASE.toNat = 0x10000000 := rfl
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, toNat_part, toNat_part,
    BitVec.toNat_add, hU]
  omega

/-- There is something at the address of the access: the memory, or a register of the UART for one byte. -/
def allowed (a : BitVec 64) (n : Nat) : Bool := inDramRange a (n + 1) || (n == 0 && inUart a)

theorem size_cases (f3 : BitVec 3) :
    (sizeOf f3).toNat = 0 ∨ (sizeOf f3).toNat = 1 ∨ (sizeOf f3).toNat = 3 ∨ (sizeOf f3).toNat = 7 := by
  revert f3; decide

theorem ofNat_size (n : BitVec 3) : BitVec.ofNat 64 n.toNat = n.zeroExtend 64 := by revert n; decide

theorem inRam_range (h : s.reg .phase = Phase.exec) :
    val s .inRam = BitVec.ofBool (inDramRange (val s .addr) ((sizeOf (val s .f3)).toNat + 1)) := by
  rw [inRam_eq, inDramRange_eq (size_cases _), size_eq h, ofNat_size]

theorem isByte_eq : val s .isByte = BitVec.ofBool ((sizeOf (val s .f3)).toNat == 0) := by
  rw [val_eq]
  change BitVec.ofBool ((val s .f3).extractLsb' 0 2 == 0#2) = _
  generalize val s .f3 = x; revert x; decide

theorem memFault_allowed (h : s.reg .phase = Phase.exec) (hk : val s .isLoad ||| val s .isStore = 1#1) {p : Bool}
    (hp : val s .permitted = BitVec.ofBool p) :
    val s .memFault = BitVec.ofBool (!(p && allowed (val s .addr) (sizeOf (val s .f3)).toNat)) := by
  rw [memFault_eq, hk, hp, inRam_range h, isByte_eq, isUart_eq, allowed]
  generalize inDramRange _ _ = a; generalize ((sizeOf _).toNat == 0) = b; generalize inUart _ = c
  clear hp; revert p a b c; decide

/-- An access that is refused, or that has nothing at its address, is an exception. -/
theorem access_trapped (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st)
    {k : Kind} (f : Flags s k) (hk : k = .load ∨ k = .store)
    {n : Nat} (hn : (sizeOf (val s .f3)).toNat = n) {p : Bool} (hp : val s .permitted = BitVec.ofBool p)
    (ha : (p && allowed (val s .addr) n) = false) {cause : BitVec 64} (hc : (val s .accCause).zeroExtend 64 = cause) :
    Trapped (core.step s) st (trap3 st cause (val s .faultVa)) := by
  subst hn hc
  have hr0 : val s .permitted &&& val s .inRam = 0#1 := by
    rw [inRam_range h, hp]
    cases p
    · exact BitVec.zero_and
    · rw [Bool.true_and, allowed, Bool.or_eq_false_iff] at ha; rw [ha.1]; rfl
  have hj : val s .jump = 0#1 := by
    rw [jump_eq, f.jal, f.jalr, f.branch]; rcases hk with rfl | rfl <;> simp
  have hf : val s .memFault = 1#1 := by
    rw [memFault_allowed h (by rw [f.load, f.store]; rcases hk with rfl | rfl <;> rfl) hp, ha]; rfl
  refine trapped_of h hr f (by rcases hk with rfl | rfl <;> decide) (by
      rw [trap_eq, hf]
      generalize val s .illegal = a; generalize val s .isEcall = b; generalize val s .isEbreak = c
      generalize val s .misaligned = d
      revert a b c d; decide)
    (by rw [store_eq h, hr0, BitVec.and_zero]) hx ?_ ?_ ?_
  · rw [exec_cause h, f.ecall, f.ebreak, f.illegal, hj]
    have hz : ∀ x : BitVec 4, (x.zeroExtend 64).extractLsb' 0 4 = x := by decide
    rw [hz]
    rcases hk with rfl | rfl <;> rfl
  · generalize val s .accCause = x; revert x; decide
  · rw [exec_tval h, f.ecall, f.ebreak, f.illegal, hj]; rcases hk with rfl | rfl <;> rfl

theorem no_trap (h : s.reg .phase = Phase.exec) {k : Kind} (f : Flags s k) (hk : k = .load ∨ k = .store)
    (hp : val s .permitted = 1#1) (ha : allowed (val s .addr) (sizeOf (val s .f3)).toNat = true) : val s .jump = 0#1 ∧ val s .trap = 0#1 := by
  have hj : val s .jump = 0#1 := by
    rw [jump_eq, f.jal, f.jalr, f.branch]; rcases hk with rfl | rfl <;> simp
  refine ⟨hj, ?_⟩
  rw [trap_eq, memFault_allowed h (by rw [f.load, f.store]; rcases hk with rfl | rfl <;> rfl) (p := true) hp, ha, misaligned_eq, hj,
    f.illegal, f.ecall, f.ebreak]
  rcases hk with rfl | rfl <;> simp

/-- A store to the memory. -/
theorem went_store (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st) (f : Flags s .store)
    {n : Nat} (hn : (sizeOf (val s .f3)).toNat = n) (hp : val s .permitted = 1#1)
    (ha : inDramRange (val s .addr) (n + 1) = true) :
    Went s (core.step s) st { st with mem := writeBytes st.mem (val s .addr) (s.reg .b) n, pc := st.pc + 4#64 } := by
  subst hn
  obtain ⟨hj, ht⟩ := no_trap h f (.inr rfl) hp (by rw [allowed, ha]; rfl)
  have hl : val s .isLoad = 0#1 := f.load
  have hram := ha
  rw [inDramRange_eq (size_cases _), Bool.and_eq_true] at ha
  obtain ⟨h1, h2⟩ := exec_store h hx hr (f.quiet h (by decide)) ht f.wfi (by rw [startLoad_eq h, hl, BitVec.zero_and]) (start0 h f (by decide))
    (by rw [store_eq h, f.store, hp, inRam_range h, hram]; rfl)
    (by rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]; simp)
    (size_eq h) ha.1 (by rw [← ofNat_size]; exact ha.2) (p := st.pc + 4#64) (by rw [npc_eq f (by decide), hj, hr.pc]; rfl)
  refine ⟨h, h1, h2, ?_⟩
  have hu : val s .uartValid = 0#1 := by
    rw [uartValid_eq h, storeUart_eq, isUart_eq, not_both ha.1]; simp
  rw [tx, hu]; exact (List.append_nil _).symm

/-- A store to the UART. Only offset 0 sends the byte. -/
theorem went_store_uart (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st) (f : Flags s .store)
    (hn : (sizeOf (val s .f3)).toNat = 0) (hp : val s .permitted = 1#1) (ha : inUart (val s .addr) = true) :
    Went s (core.step s) st { st with
      uartTx := if val s .addr == UART0_BASE then st.uartTx ++ [(s.reg .b).extractLsb' 0 8] else st.uartTx
      pc := st.pc + 4#64 } := by
  obtain ⟨hj, ht⟩ := no_trap h f (.inr rfl) hp (by rw [allowed, ha, hn]; simp)
  have hl : val s .isLoad = 0#1 := f.load
  have hr0 : val s .inRam = 0#1 := by
    rw [inRam_eq]
    cases hd : inDram (val s .addr)
    · rfl
    · rw [not_both hd] at ha; cases ha
  obtain ⟨h1, h2⟩ := exec_go h hx hr (f.quiet h (by decide)) ht f.wfi (by rw [startLoad_eq h, hl, BitVec.zero_and]) (start0 h f (by decide))
    (by rw [store_eq h, hr0, BitVec.and_zero, BitVec.and_zero])
    (by rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]; simp)
    (p := st.pc + 4#64) (by rw [npc_eq f (by decide), hj, hr.pc]; rfl)
  refine ⟨h, h1, ⟨h2.pc, h2.regs, h2.ram, h2.csr, h2.priv⟩, ?_⟩
  have hoff := uart_offset ha (k := 0#64) (by decide)
  rw [BitVec.add_zero] at hoff
  have hu : val s .uartValid = BitVec.ofBool (val s .addr == UART0_BASE) := by
    rw [uartValid_eq h, storeUart_eq, hp, isUart_eq, ha, isByte_eq, hn, f.store, hoff]
    generalize (val s .addr).extractLsb' 0 3 = x; revert x; decide
  rw [tx, hu, show val s .uartByte = (s.reg .b).extractLsb' 0 8 from val_eq s _]
  cases val s .addr == UART0_BASE <;> simp

/-- A load from the UART: offset 5 says that it is ready to send, and all others give 0. -/
theorem went_load_uart (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st) (f : Flags s .load)
    (hn : (sizeOf (val s .f3)).toNat = 0) (hp : val s .permitted = 1#1) (ha : inUart (val s .addr) = true) {rd : BitVec 5} (hrd : val s .rd = rd) :
    Went s (core.step s) st { writeReg3 st rd
      (if val s .addr == UART0_BASE + 5#64 then 0x60#64 else 0#64) with pc := st.pc + 4#64 } := by
  obtain ⟨hj, ht⟩ := no_trap h f (.inl rfl) hp (by rw [allowed, ha, hn]; simp)
  have hr0 : val s .inRam = 0#1 := by
    rw [inRam_eq]
    cases hd : inDram (val s .addr)
    · rfl
    · rw [not_both hd] at ha; cases ha
  obtain ⟨h1, h2⟩ := exec_write h hx hr (f.quiet h (by decide)) ht f.wfi (by rw [startLoad_eq h, hr0, BitVec.and_zero, BitVec.and_zero]) (start0 h f (by decide))
    (by rw [store_eq h, hr0, BitVec.and_zero, BitVec.and_zero])
    (by
      rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, f.load, isByte_eq,
        hn, isUart_eq, ha]
      cases val s .rd == 0#5 <;> simp)
    hrd (v := if val s .addr == UART0_BASE + 5#64 then 0x60#64 else 0#64)
    (by
      rw [result_eq h f (by decide), f.lui, f.auipc, f.jal, f.jalr, f.immW, f.regW, f.load, uart_offset ha (by decide)]
      change (if BitVec.ofBool ((val s .addr).extractLsb' 0 3 == 5#3) = 1#1 then 0x60#64 else 0#64) = _
      generalize (val s .addr).extractLsb' 0 3 = x; revert x; decide)
    (p := st.pc + 4#64) (by rw [npc_eq f (by decide), hj, hr.pc]; rfl)
  exact ⟨h, h1, h2, by rw [tx_nil h f (by decide), List.append_nil]; exact writeReg3_uart _ _ _⟩

/-! ### Several cycles -/

theorem trap3_view (st : Stage3State) (cause tval : BitVec 64) : ∃ t : Bool, trap3 st cause tval =
    { st with
        mepc := st.pc, mcause := cause, mtval := tval, trapped := t
        aux := { st.aux with instretOff := st.aux.instretOff - 1#64 }
        privMode := PRIV_M, mstatus := mstatusTrap st.mstatus st.privMode, pc := st.mtvec &&& ~~~3#64 } := by
  unfold trap3; dsimp only; split
  · exact ⟨st.trapped, rfl⟩
  · exact ⟨true, rfl⟩

/-- A cycle that is not part of the execution. -/
theorem idle (h1 : val s .inExec = 0#1) (h2 : val s .late = 0#1) (h3 : val s .inTrap = 0#1) :
    val s .store = 0#1 ∧ val s .writeRd = 0#1 ∧ tx s = [] ∧ (core.step s).reg .pc = s.reg .pc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [val_eq]; change val s .inExec &&& val s .isStore &&& (val s .permitted &&& val s .inRam) = _; rw [h1]; simp
  · rw [val_eq]
    change _ &&& (val s .late ||| (val s .inExec &&& ~~~val s .trap &&& _)) = _
    rw [h1, h2]
    generalize (_ : BitVec 1) = x
    simp
  · have : val s .uartValid = 0#1 := by
      rw [val_eq]; change val s .inExec &&& val s .storeUart &&& _ = _; rw [h1]; simp
    rw [tx, this]; rfl
  · change (if val s .late = 1#1 then _ else if val s .inTrap = 1#1 then _ else if val s .inExec &&& _ = 1#1 then _ else
      s.reg .pc) = _
    rw [h1, h2, h3, BitVec.zero_and]; rfl

theorem idle_stays (h0 : val s .inFetch = 0#1) (h1 : val s .inExec = 0#1) : val s .needWalk = 0#1 ∧ val s .startWalk = 0#1 := by
  have : val s .needWalk = 0#1 := by rw [needWalk_eq, h0, h1]; simp
  exact ⟨this, startWalk_zero this⟩

/-- The next phase if no access is made. -/
theorem idle_phase (h0 : val s .inFetch = 0#1) (h1 : val s .inExec = 0#1)
    (hw : s.reg .phase ≠ Phase.walk ∧ s.reg .phase ≠ Phase.entry) : (core.step s).reg .phase =
      if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then Phase.exec else
      if val s .late ||| val s .inTrap = 1#1 then Phase.fetch else s.reg .phase := by
  obtain ⟨w1, w2⟩ := not_walking hw.1 hw.2
  change (next .phase).eval s (core.settle s) = _
  simp only [next, Expr.eval, Ref.val, h0, h1, (idle_stays h0 h1).2, w1, w2]; rfl

/-- The phases `fetch`, `exec` and `trap` are the only ones that change control registers. -/
theorem quiet_idle (h0 : val s .inFetch = 0#1) (h1 : val s .inExec = 0#1) (h3 : val s .inTrap = 0#1) : Quiet s := by
  refine ⟨?_, h3, ?_, ?_⟩
  · rw [begins_eq, h0, BitVec.zero_and]
  · rw [csrWe_eq, h1, BitVec.zero_and, BitVec.zero_and]
  · rw [h1, BitVec.zero_and]

/-- The bytes that `n` cycles from `s` on send to the UART. -/
def sent : Nat → State R M → List (BitVec 8)
  | 0,     _ => []
  | n + 1, s => tx s ++ sent n (core.step s)

theorem run_add (a b : Nat) (s : State R M) : core.run (a + b) s = core.run b (core.run a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih _

theorem sent_add (a b : Nat) (s : State R M) : sent (a + b) s = sent a s ++ sent b (core.run a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, sent, sent, ih, List.append_assoc]; rfl

/-- **The phase `trap`**: the exception goes to its handler as in the model. -/
theorem trap_cycle {st st' : Stage3State} (t : Trapped s st st') :
    (core.step s).reg .phase = Phase.fetch ∧ Rel (core.step s) st' ∧ tx s = [] := by
  obtain ⟨h, hr, rfl⟩ := t
  have p0 : val s .inFetch = 0#1 := by rw [val_eq]; simp only [wire, Expr.eval, Ref.val, h]; decide
  have p1 : val s .inExec = 0#1 := by rw [val_eq]; simp only [wire, Expr.eval, Ref.val, h]; decide
  have p2 : val s .inMem = 0#1 := by rw [val_eq]; simp only [wire, Expr.eval, Ref.val, h]; decide
  have p3 : val s .inMulDiv = 0#1 := by rw [val_eq]; simp only [wire, Expr.eval, Ref.val, h]; decide
  have pt : val s .inTrap = 1#1 := by rw [inTrap_eq, h]; rfl
  have pl : val s .late = 0#1 := by rw [late_eq, p2, p3, BitVec.zero_and]; rfl
  have pb : val s .begins = 0#1 := by rw [begins_eq, p0, BitVec.zero_and]
  have hs : val s .store = 0#1 := by
    rw [val_eq]; change val s .inExec &&& val s .isStore &&& (val s .permitted &&& val s .inRam) = _; rw [p1]; simp
  have hw : val s .writeRd = 0#1 := by
    rw [val_eq]
    change _ &&& (val s .late ||| (val s .inExec &&& ~~~val s .trap &&& _)) = _
    rw [p1, pl]
    generalize (_ : BitVec 1) = x
    simp
  have hu : val s .uartValid = 0#1 := by
    rw [val_eq]; change val s .inExec &&& val s .storeUart &&& _ = _; rw [p1]; simp
  obtain ⟨t, ht⟩ := trap3_view st ((s.reg .cause).zeroExtend 64) (s.reg .tval)
  rw [ht]
  refine ⟨?_, ⟨?_, fun r hr0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩, by rw [tx, hu]; rfl⟩
  · obtain ⟨w1, w2⟩ := not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)
    change (next .phase).eval s (core.settle s) = _
    simp only [next, Expr.eval, Ref.val, p0, h, p1, pl, pt, (idle_stays p0 p1).2, w1, w2]; rfl
  · change (if val s .late = 1#1 then _ else if val s .inTrap = 1#1 then s.reg (.csr .mtvec) &&& ~~~3#64 else _) = _
    rw [pl, pt, hr.csr]; rfl
  · simp only [step_regs, hw, hr.regs r hr0]; rfl
  · rw [step_ram_same hs, hr.ram a ha]
  · change (if val s .begins = 1#1 then _ else if val s .inTrap = 1#1 then (next.trapped c).eval s (core.settle s) else _) = _
    rw [pb, pt]
    change (next.trapped c).eval s (core.settle s) = _
    have hm := hr.csr .mstatus
    have hi := hr.csr .instret
    cases c
    case mstatus =>
      change (s.reg (.csr .mstatus) &&& ~~~0x1888#64) ||| ((s.reg .priv).zeroExtend 64 <<< 11) |||
        ((s.reg (.csr .mstatus) &&& 8#64) <<< 4) = _
      rw [hm, hr.priv]; rfl
    case mepc => exact hr.pc
    case mcause => rfl
    case mtval => rfl
    case instret =>
      change s.reg (.csr .instret) - 1#64 = _
      rw [hi]
      change _ + _ - 1#64 = _ + (_ - 1#64)
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    case pmpaddr i => revert i; apply fin8 <;> exact hr.csr _
    all_goals exact hr.csr _
  · change (if val s .inTrap = 1#1 then PRIV_M else _) = _
    rw [pt]; rfl

/-! ### The second cycle of a load -/

theorem rbyte_eq {off : BitVec 3} (ho : s.reg .loadOff = off) (k : Fin 8) :
    val s (.rbyte k) = s.reg (.q (off.toFin + k)) := by
  rw [val_eq]
  change (sel8 (re .loadOff) fun o => .ref (re (.q (o + k)))).eval s (core.settle s) = _
  rw [sel8_eval]
  change s.reg (.q ((s.reg .loadOff).toFin + k)) = _
  rw [ho]

/-- One cycle after the banks read for the address `a`, the wires `rbyte` have the bytes from `a` on. -/
theorem banks_read {s' : State R M} {a : BitVec 64} (hq : ∀ i, s'.reg (.q i) = s.mem (.bank i) (rowOf a i))
    (ho : s'.reg .loadOff = a.extractLsb' 0 3) (k : Fin 8) :
    val s' (.rbyte k) = ramByte s (a + BitVec.ofNat 64 k.val) := by
  rw [rbyte_eq ho, hq, ramByte_add]

theorem step_q (i : Fin 8) : (core.step s).reg (.q i) = s.mem (.bank i) (rowOf (val s .addr) i) := by
  change s.mem (.bank i) ((val s (.row i)).extractLsb' 3 13) = _
  rw [val_eq]; rfl

theorem phase_mem (h : s.reg .phase = Phase.mem) :
    val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 1#1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

private theorem not_and_one (b : Bool) (x : BitVec 1) : ~~~BitVec.ofBool b &&& (1#1 ||| x) = BitVec.ofBool (!b) := by
  revert b x; decide

/-- The last cycle of an instruction that takes longer than `exec`: `rd` gets its value, and the program counter moves
    on. -/
theorem last_cycle {st : Stage3State} (h0 : val s .inFetch = 0#1) (h1 : val s .inExec = 0#1) (h2 : val s .late = 1#1)
    (h3 : val s .inTrap = 0#1)
    (hph : s.reg .phase ≠ Phase.decode) (hw : s.reg .phase ≠ Phase.walk ∧ s.reg .phase ≠ Phase.entry) (hd : RelData s st) (hpc : s.reg .pc = st.pc) {rd : BitVec 5} {v : BitVec 64}
    (hrd : val s .rd = rd) (hres : val s .result = v) :
    (core.step s).reg .phase = Phase.fetch ∧ Rel (core.step s) { writeReg3 st rd v with pc := st.pc + 4#64 } ∧
      tx s = [] := by
  have hst : val s .store = 0#1 := by
    rw [val_eq]; change val s .inExec &&& _ &&& _ = _; rw [h1]
    change 0#1 &&& val s .isStore &&& (val s .permitted &&& val s .inRam) = _
    simp
  have hu : val s .uartValid = 0#1 := by
    rw [val_eq]; change val s .inExec &&& val s .storeUart &&& _ = _; rw [h1]; simp
  have hen : val s .writeRd = BitVec.ofBool (!(val s .rd == 0#5)) := by
    rw [val_eq]; change ~~~BitVec.ofBool (val s .rd == 0#5) &&& (val s .late ||| _) = _; rw [h2]
    exact not_and_one _ _
  have hdec : BitVec.ofBool (s.reg .phase == Phase.decode) = 0#1 := by rw [beq_eq_false_iff_ne.mpr hph]; rfl
  have q := quiet_idle h0 h1 h3
  refine ⟨?_, ⟨?_, fun r hr0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩, by rw [tx, hu]; rfl⟩
  · change (next .phase).eval s (core.settle s) = _
    simp only [next, Expr.eval, Ref.val, h0, hdec, h1, h2, one_or, (idle_stays h0 h1).2, (not_walking hw.1 hw.2).1,
      (not_walking hw.1 hw.2).2]; rfl
  · change (if val s .late = 1#1 then val s .pc4 else _) = _
    rw [h2, val_eq]
    change s.reg .pc + 4#64 = _
    rw [hpc]
  · simp only [step_regs, hen, ofBool_eq_one, hrd, hres, hd.regs r hr0]
    change _ = (writeReg3 st _ _).regs r
    rw [writeReg3_regs]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  · rw [step_ram_same hst, hd.ram a ha]
    change _ = (writeReg3 st _ _).mem a
    rw [writeReg3_mem]
  · rw [q.csr, hd.csr]
    change _ = csrOf (writeReg3 st _ _) c
    rw [csrOf_writeReg]
  · rw [q.priv, hd.priv]
    change _ = (writeReg3 st _ _).privMode
    rw [priv_writeReg]

/-- The two cycles of a load from the memory. -/
theorem went_load (h : s.reg .phase = Phase.exec) (hx : val s .startWalk = 0#1) {st : Stage3State} (hr : Rel s st) (f : Flags s .load)
    {n : Nat} (hn : (sizeOf (val s .f3)).toNat = n) (hp : val s .permitted = 1#1)
    (ha : inDramRange (val s .addr) (n + 1) = true)
    {rd : BitVec 5} (hrd : val s .rd = rd) {v : BitVec 64}
    (hv : ∀ s' : State R M, val s' .f3 = val s .f3 →
      (∀ k : Fin 8, k.val ≤ n → val s' (.rbyte k) = st.mem (val s .addr + BitVec.ofNat 64 k.val)) → val s' .loaded = v) :
    (core.step s).reg .phase = Phase.mem ∧ tx s = [] ∧ tx (core.step s) = [] ∧
      (core.step (core.step s)).reg .phase = Phase.fetch ∧
      Rel (core.step (core.step s)) { writeReg3 st rd v with pc := st.pc + 4#64 } := by
  subst hn
  obtain ⟨hj, ht⟩ := no_trap h f (.inl rfl) hp (by rw [allowed, ha]; rfl)
  have hram := ha
  rw [inDramRange_eq (size_cases _), Bool.and_eq_true] at ha
  have hsl : val s .startLoad = 1#1 := by rw [startLoad_eq h, f.load, hp, inRam_range h, hram]; rfl
  have hst : val s .store = 0#1 := by rw [store_eq h, f.store]; simp
  have hen : val s .writeRd = 0#1 := by
    rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, isUart_eq,
      not_both ha.1]
    simp
  have hph : (core.step s).reg .phase = Phase.mem := by rw [exec_phase h hx, ht, f.wfi, hsl]; rfl
  have hd := data_same hr.data (f.quiet h (by decide)) hst hen
  have hpc : (core.step s).reg .pc = st.pc := (exec_pc_stay h (.inr (.inl hsl))).trans hr.pc
  have hir : (core.step s).reg .ir = s.reg .ir := by
    change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else s.reg .ir) = _
    rw [h]; rfl
  have hbytes := banks_read (s := s) (s' := core.step s) (a := val s .addr) (fun i => step_q i) rfl
  have hval := hv (core.step s)
    (by
      rw [val_eq, val_eq]
      change ((core.step s).reg .ir).extractLsb' 12 3 = (s.reg .ir).extractLsb' 12 3
      rw [hir])
    (fun k hk => by
      rw [hbytes k]
      exact hr.ram _ (inDram_between (sizeOf (val s .f3)).isLt hk ha.1 ha.2))
  have hrd' : val (core.step s) .rd = rd := by
    rw [← hrd, val_eq, val_eq]
    change ((core.step s).reg .ir).extractLsb' 7 5 = (s.reg .ir).extractLsb' 7 5
    rw [hir]
  generalize hs1 : core.step s = s1 at hph hd hpc hval hrd' ⊢
  obtain ⟨p1, p2, p3⟩ := phase_mem hph
  have hres : val s1 .result = v := by
    rw [val_eq]; change (if val s1 .inMem = 1#1 then val s1 .loaded else _) = _; rw [p3, hval]; rfl
  obtain ⟨e1, e2, e3⟩ := last_cycle p1 p2 (by rw [late_eq, p3]; exact one_or _)
    (by rw [inTrap_eq, hph]; rfl) (by rw [hph]; decide) (by rw [hph]; decide) hd hpc hrd' hres
  exact ⟨hph, tx_nil h f (by decide), e3, e1, e2⟩

/-! ### Cycles that leave the memory alone -/

/-- For `k` cycles from `s` on the RAM keeps its contents. -/
def Calm (k : Nat) (s : State R M) : Prop := ∀ i, i ≤ k → ∀ a, ramByte (core.run i s) a = ramByte s a

/-- Only the phase `exec` writes to the RAM. -/
theorem no_store (h : s.reg .phase ≠ Phase.exec) : val s .store = 0#1 := by
  have : val s .inExec = 0#1 := by
    rw [val_eq]; change BitVec.ofBool (s.reg .phase == Phase.exec) = _; rw [beq_eq_false_iff_ne.mpr h]; rfl
  rw [val_eq]; change val s .inExec &&& val s .isStore &&& (val s .permitted &&& val s .inRam) = _; rw [this]; simp

theorem Calm.zero : Calm 0 s := fun i hi a => by obtain rfl := Nat.le_zero.mp hi; rfl

theorem Calm.one (h : val s .store = 0#1) : Calm 1 s := by
  intro i hi a
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · exact step_ram_same h a

theorem Calm.add {j k : Nat} (h : Calm j s) (h' : Calm k (core.run j s)) : Calm (j + k) s := by
  intro i hi a
  by_cases x : i ≤ j
  · exact h i x a
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    rw [run_add, h' d (by omega) a, h j (Nat.le_refl _) a]

theorem Calm.mono {j k : Nat} (h : Calm k s) (hj : j ≤ k) : Calm j s := fun i hi => h i (by omega)

theorem Calm.two (h : s.reg .phase ≠ Phase.exec) (h' : (core.step s).reg .phase ≠ Phase.exec) : Calm 2 s :=
  Calm.add (j := 1) (.one (no_store h)) (.one (no_store h'))

/-- The RAM changes at most once in `c` cycles: up to a cycle `j` it is as in `s`, and after it as at the end. -/
def Once (c : Nat) (s : State R M) : Prop :=
  ∃ j, j ≤ c ∧ Calm j s ∧ ∀ i, j < i → i ≤ c → ∀ a, ramByte (core.run i s) a = ramByte (core.run c s) a

theorem Calm.last {j : Nat} (h : Calm j s) : Once (j + 1) s :=
  ⟨j, by omega, h, fun i h1 h2 a => by obtain rfl : i = j + 1 := by omega
                                       rfl⟩

/-- … if the last cycle does not write, one earlier. -/
theorem Calm.last2 {j : Nat} (h : Calm j s) (h' : (core.run (j + 1) s).reg .phase ≠ Phase.exec) : Once (j + 2) s := by
  refine ⟨j, by omega, h, fun i h1 h2 a => ?_⟩
  obtain rfl | rfl : i = j + 1 ∨ i = j + 2 := by omega
  · rw [show j + 2 = (j + 1) + 1 from rfl, run_add (j + 1) 1]; exact (step_ram_same (no_store h') a).symm
  · rfl

end

end PhysProofSoC.Core64
