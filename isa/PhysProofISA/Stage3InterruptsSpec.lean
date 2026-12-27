import PhysProofISA.Stage3Interrupts
import PhysProofISA.ExecView

/-!
# PhysProofISA.Stage3InterruptsSpec — properties of the machine with interrupts

What `Stage3Irq.stepIrq` does, in theorems that are easier to compare with the privileged specification than its definition:

* which interrupt is taken, and when (`taken_iff`, `taken_below_mmode`, `taken_mmode_off`, `firstIrq_order`);
* what taking one changes (`enterIrq_sets`, `enterIrq_keeps`, `enterIrq_masks`), and that `mret` undoes it (`mret_enterIrq`);
* `wfi` (`stepIrq_wfi_waits`, `stepIrq_wfi_ends`);
* `mie` and `mip` are the only difference to `stepStage3` while no interrupt is taken (`access_base`,
  `runIrq_eq_runStage3`);
* the values of the control registers stay legal (`runIrq_legal`).
-/

namespace PhysProofISA.Stage3Irq

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {m : IrqState} {st : Stage3State} {lines : BitVec 3}

/-! ### Which interrupt is taken -/

theorem irqOn_iff : irqOn st = true ↔ st.privMode ≠ PRIV_M ∨ st.mstatus.getLsbD 3 = true := by
  unfold irqOn; rw [Bool.or_eq_true, bne_iff_ne]

/-- An interrupt is taken exactly if the mode and `MIE` allow interrupts and one is pending and enabled in `mie`. -/
theorem taken_iff (code : BitVec 4) : m.taken lines = some code ↔
    (m.base.privMode ≠ PRIV_M ∨ m.base.mstatus.getLsbD 3 = true) ∧ m.mip lines &&& m.mie ≠ 0#64 ∧
      code = firstIrq (m.mip lines &&& m.mie) := by
  rw [← irqOn_iff]
  change (if irqOn m.base && (m.mip lines &&& m.mie) != 0#64 then some (firstIrq (m.mip lines &&& m.mie)) else none) = _ ↔ _
  generalize m.mip lines &&& m.mie = p
  cases irqOn m.base
  · exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  · rw [Bool.true_and]
    split
    · next h => exact ⟨fun e => ⟨rfl, bne_iff_ne.mp h, (Option.some.inj e).symm⟩, fun e => congrArg some e.2.2.symm⟩
    · next h => exact ⟨fun e => (by cases e), fun e => absurd (bne_iff_ne.mpr e.2.1) h⟩

theorem taken_none_iff : m.taken lines = none ↔
    m.base.privMode = PRIV_M ∧ m.base.mstatus.getLsbD 3 = false ∨ m.mip lines &&& m.mie = 0#64 := by
  have h := taken_iff (m := m) (lines := lines)
  by_cases hp : m.mip lines &&& m.mie = 0#64
  · refine ⟨fun _ => .inr hp, fun _ => ?_⟩
    cases ht : m.taken lines with
    | none => rfl
    | some c => exact absurd hp ((h c).mp ht).2.1
  · by_cases hq : m.base.privMode ≠ PRIV_M ∨ m.base.mstatus.getLsbD 3 = true
    · rw [(h _).mpr ⟨hq, hp, rfl⟩]
      refine ⟨fun e => (by cases e), fun e => ?_⟩
      rcases e with ⟨e1, e2⟩ | e
      · rcases hq with q | q
        · exact absurd e1 q
        · rw [e2] at q; cases q
      · exact absurd e hp
    · rw [not_or, Classical.not_not, Bool.not_eq_true] at hq
      refine ⟨fun _ => .inl hq, fun _ => ?_⟩
      cases ht : m.taken lines with
      | none => rfl
      | some c =>
        rcases ((h c).mp ht).1 with q | q
        · exact absurd hq.1 q
        · rw [hq.2] at q; cases q

/-- In U-mode and S-mode the bit `MIE` of `mstatus` has no influence. -/
theorem taken_below_mmode (h : m.base.privMode ≠ PRIV_M) :
    m.taken lines = if m.pending lines = 0#64 then none else some (firstIrq (m.pending lines)) := by
  unfold IrqState.taken irqOn
  by_cases h2 : m.pending lines = 0#64 <;> simp [h, h2]

/-- In M-mode with `MIE = 0` no interrupt is taken. -/
theorem taken_mmode_off (h : m.base.privMode = PRIV_M) (h' : m.base.mstatus.getLsbD 3 = false) : m.taken lines = none :=
  taken_none_iff.mpr (.inl ⟨h, h'⟩)

/-- A set bit of `p`, if `p` has only bits that `mie` can have. -/
theorem firstIrq_set {p : BitVec 64} (h : p &&& ~~~MIE_FIELDS = 0#64) (hp : p ≠ 0#64) :
    p.getLsbD (firstIrq p).toNat = true := by
  unfold firstIrq
  repeat' split
  all_goals try assumption
  rename_i h11 h3 h7 h9 h1
  -- Bit 5 is the only one left.
  apply Classical.byContradiction
  intro h5
  apply hp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hb ⊢
  by_cases e : i = 11 ∨ i = 3 ∨ i = 7 ∨ i = 9 ∨ i = 1 ∨ i = 5
  · rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · have : MIE_FIELDS.getLsbD i = false :=
      (by decide : ∀ i : Fin 64, ¬(i.val = 11 ∨ i.val = 3 ∨ i.val = 7 ∨ i.val = 9 ∨ i.val = 1 ∨ i.val = 5) →
        MIE_FIELDS.getLsbD i.val = false) ⟨i, hi⟩ e
    simpa [this] using hb

/-- **Priority**: MEI, MSI, MTI, SEI, SSI, STI. Each comes first exactly if it is there and none before it. -/
theorem firstIrq_order (p : BitVec 64) :
    (p.getLsbD 11 = true → firstIrq p = 11#4) ∧
    (p.getLsbD 11 = false → p.getLsbD 3 = true → firstIrq p = 3#4) ∧
    (p.getLsbD 11 = false → p.getLsbD 3 = false → p.getLsbD 7 = true → firstIrq p = 7#4) ∧
    (p.getLsbD 11 = false → p.getLsbD 3 = false → p.getLsbD 7 = false → p.getLsbD 9 = true → firstIrq p = 9#4) ∧
    (p.getLsbD 11 = false → p.getLsbD 3 = false → p.getLsbD 7 = false → p.getLsbD 9 = false → p.getLsbD 1 = true →
      firstIrq p = 1#4) ∧
    (p.getLsbD 11 = false → p.getLsbD 3 = false → p.getLsbD 7 = false → p.getLsbD 9 = false → p.getLsbD 1 = false →
      firstIrq p = 5#4) := by
  unfold firstIrq
  generalize p.getLsbD 11 = a, p.getLsbD 3 = b, p.getLsbD 7 = c, p.getLsbD 9 = d, p.getLsbD 1 = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp

/-- The lines are the bits `MSIP`, `MTIP` and `MEIP` of `mip`, and nothing else. -/
theorem lineBits_bit (i : Nat) : (lineBits lines).getLsbD i =
    (i == 3 && lines.getLsbD 0 || i == 7 && lines.getLsbD 1 || i == 11 && lines.getLsbD 2) := by
  by_cases hi : i < 64
  · exact (by decide : ∀ (l : BitVec 3) (i : Fin 64), (lineBits l).getLsbD i.val =
      (i.val == 3 && l.getLsbD 0 || i.val == 7 && l.getLsbD 1 || i.val == 11 && l.getLsbD 2)) lines ⟨i, hi⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [show i ≠ 3 by omega, show i ≠ 7 by omega, show i ≠ 11 by omega]

/-! ### Taking an interrupt -/

/-- The step in which an interrupt is taken. -/
theorem stepIrq_taken {code : BitVec 4} (hh : m.base.halted = false) (h : m.taken lines = some code) :
    stepIrq lines m = { m with base := enterIrq m.base code } := by
  unfold stepIrq; simp only [hh, h, Bool.false_eq_true, ↓reduceIte]

/-- Registers, memory, output and counters stay. -/
theorem enterIrq_keeps (code : BitVec 4) :
    (enterIrq st code).regs = st.regs ∧ (enterIrq st code).mem = st.mem ∧ (enterIrq st code).uartTx = st.uartTx ∧
    (enterIrq st code).satp = st.satp ∧ (enterIrq st code).mtvec = st.mtvec ∧ (enterIrq st code).mcycle = st.mcycle ∧
    (enterIrq st code).aux = st.aux ∧ (enterIrq st code).halted = st.halted ∧ (enterIrq st code).pmpcfg0 = st.pmpcfg0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The fields that `mstatus` gets: `MIE = 0`, `MPIE` is the old `MIE`, `MPP` the old mode, and all others stay. -/
theorem mstatusTrap_bits (ms : BitVec 64) (priv : BitVec 2) (i : Nat) : (mstatusTrap ms priv).getLsbD i =
    if i = 3 then false else if i = 7 then ms.getLsbD 3 else if i = 11 then priv.getLsbD 0 else
    if i = 12 then priv.getLsbD 1 else ms.getLsbD i := by
  by_cases hi : i < 64
  · unfold mstatusTrap
    have k : ∀ i : Fin 64, (~~~0x1888#64).getLsbD i.val = !(i.val == 3 || i.val == 7 || i.val == 11 || i.val == 12) := by
      decide
    have e : ∀ i : Fin 64, (8#64).getLsbD i.val = (i.val == 3) := by decide
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, k ⟨i, hi⟩, hi, decide_true, Bool.true_and,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases h3 : i = 3; · subst h3; simp
    by_cases h7 : i = 7; · subst h7; simp
    by_cases h11 : i = 11; · subst h11; simp
    by_cases h12 : i = 12; · subst h12; simp
    have h2 : i < 11 ∨ 2 ≤ i - 11 := by omega
    have hp : (!decide (i < 11) && (decide (i - 11 < 64) && priv.getLsbD (i - 11))) = false := by
      rcases h2 with h | h
      · simp [h]
      · rw [BitVec.getLsbD_of_ge priv _ h]; simp
    have h8 : (!decide (i < 4) && (ms.getLsbD (i - 4) && (8#64).getLsbD (i - 4))) = false := by
      by_cases h : i < 4
      · simp [h]
      · rw [e ⟨i - 4, by omega⟩]; simp [show i - 4 ≠ 3 by omega]
    simp [h3, h7, h11, h12, hp, h8]
  · have hge (x : BitVec 64) : x.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hge, show i ≠ 3 by omega, show i ≠ 7 by omega, show i ≠ 11 by omega, show i ≠ 12 by omega]

theorem mstatusTrap_mpp (ms : BitVec 64) (priv : BitVec 2) : (mstatusTrap ms priv).extractLsb' 11 2 = priv := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', mstatusTrap_bits]
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

/-- What the handler finds: the address of the instruction that did not run, the cause with bit 63, the mode M, `MIE = 0`, and
    in `MPIE` and `MPP` what `MIE` and the mode were. -/
theorem enterIrq_sets (code : BitVec 4) :
    (enterIrq st code).mepc = st.pc ∧ (enterIrq st code).mcause.getLsbD 63 = true ∧
    (enterIrq st code).mcause.extractLsb' 0 63 = code.zeroExtend 63 ∧ (enterIrq st code).mtval = 0#64 ∧
    (enterIrq st code).privMode = PRIV_M ∧ (enterIrq st code).mstatus.getLsbD 3 = false ∧
    (enterIrq st code).mstatus.getLsbD 7 = st.mstatus.getLsbD 3 ∧
    (enterIrq st code).mstatus.extractLsb' 11 2 = st.privMode ∧ (enterIrq st code).pc = irqHandler st.mtvec code := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, mstatusTrap_bits _ _ 3, mstatusTrap_bits _ _ 7, mstatusTrap_mpp _ _, rfl⟩
  · change (1#1 ++ 0#59 ++ code : BitVec 64).getLsbD 63 = true; revert code; decide
  · change (1#1 ++ 0#59 ++ code : BitVec 64).extractLsb' 0 63 = _; revert code; decide

/-- The handler starts in M-mode with interrupts off, so that no other one is taken before it allows that. -/
theorem enterIrq_masks (code : BitVec 4) (h : m.base = enterIrq st code) : m.taken lines = none := by
  apply taken_mmode_off <;> rw [h]
  · rfl
  · exact (mstatusTrap_bits _ _ 3).trans rfl

/-! ### The way back -/

/-- What `mret` does in M-mode, without the count of the instruction (`stepStage3_mret`). -/
def mretState (st : Stage3State) : Stage3State :=
  { st with privMode := st.mstatus.extractLsb' 11 2, mstatus := mstatusMret st.mstatus, pc := legalEpc st.mepc }

theorem bumpWalk_mmode (h : st.privMode = PRIV_M) : bumpWalk st = st := by
  unfold bumpWalk; rw [h]; rfl

/-- In M-mode a step whose word `w` can be fetched is the execution of `w`. -/
theorem stepStage3_fetched {w : BitVec 32} (hh : st.halted = false) (hp : st.privMode = PRIV_M) (h : fetchWord st = some w) :
    stepStage3 st = s3ExecBody st { st with mcycle := st.mcycle + 1 } w (decodeStage3 w) := by
  have hb : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := bumpWalk_mmode hp
  unfold fetchWord at h
  rw [hb] at h
  split at h
  · next pa ht =>
    split at h
    · next hd => exact stepStage3_eq_execBody st _ pa w hh hb ht hd (Option.some.inj h)
    · cases h
  · cases h

theorem stepStage3_mret (hh : st.halted = false) (hp : st.privMode = PRIV_M) (hw : fetchWord st = some encMret) :
    stepStage3 st = mretState { st with mcycle := st.mcycle + 1 } := by
  rw [stepStage3_fetched hh hp hw, show decodeStage3 encMret = .base .mret by decide]
  change (if (st.privMode != PRIV_M) = true then _ else _) = _
  rw [hp]; rfl

theorem mstatusMret_bits (ms : BitVec 64) (i : Nat) (hi : i ≠ 7 ∧ i ≠ 11 ∧ i ≠ 12) :
    (mstatusMret ms).getLsbD i = if i = 3 then ms.getLsbD 7 else
      if i = 17 ∧ ms.extractLsb' 11 2 ≠ 3#2 then false else ms.getLsbD i := by
  obtain ⟨h7, h11, h12⟩ := hi
  by_cases hi : i < 64
  · have k : ∀ i : Fin 64, (~~~0x1888#64).getLsbD i.val = !(i.val == 3 || i.val == 7 || i.val == 11 || i.val == 12) := by
      decide
    have k17 : ∀ i : Fin 64, (~~~0x20000#64).getLsbD i.val = !(i.val == 17) := by decide
    have e : ∀ i : Fin 64, (0x80#64).getLsbD i.val = (i.val == 7) := by decide
    have r : ((ms &&& ~~~0x1888#64) ||| 0x80#64 ||| ((ms &&& 0x80#64) >>> 4)).getLsbD i =
        if i = 3 then ms.getLsbD 7 else ms.getLsbD i := by
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, k ⟨i, hi⟩, e ⟨i, hi⟩]
      by_cases h3 : i = 3; · subst h3; simp
      have h8 : (ms.getLsbD (4 + i) && (0x80#64).getLsbD (4 + i)) = false := by
        by_cases h : 4 + i < 64
        · rw [e ⟨4 + i, h⟩]; simp [show 4 + i ≠ 7 by omega]
        · rw [BitVec.getLsbD_of_ge ms _ (by omega)]; rfl
      have b {n : Nat} (h : i ≠ n) : (i == n) = false := beq_eq_false_iff_ne.mpr h
      simp only [h8, b h3, b h7, b h11, b h12, h3, ↓reduceIte, Bool.or_false, Bool.not_false, Bool.and_true]
    unfold mstatusMret
    dsimp only
    by_cases hp : ms.extractLsb' 11 2 = 3#2
    · simp only [hp, beq_self_eq_true, ↓reduceIte, r]; simp
    · rw [ite_eq_right (by simpa using hp), BitVec.getLsbD_and, r, k17 ⟨i, hi⟩]
      by_cases h17 : i = 17
      · subst h17; simp [hp]
      · simp [h17]
  · have hge (x : BitVec 64) : x.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hge, show i ≠ 3 by omega]

theorem legalEpc_aligned {pc : BitVec 64} (h : jumpMisaligned pc = false) : legalEpc pc = pc := by
  have h3 : pc &&& 3#64 = 0#64 := by unfold jumpMisaligned at h; simpa using h
  have e : (pc &&& ~~~3#64) ||| (pc &&& 3#64) = pc := by
    rw [← BitVec.and_or_distrib_left, show ~~~3#64 ||| 3#64 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  rwa [h3, BitVec.or_zero] at e

/-- **The interrupted program goes on where it was.** `mret` from the state that an interrupt leaves leads back to the
    address and the mode, and `mstatus` is as before, `MIE` included, except for `MPIE` and `MPP`, which hold the state for one
    level only. `MPRV` is cleared if the program ran below M-mode, where it has no effect. -/
theorem mret_enterIrq (code : BitVec 4) (hpc : jumpMisaligned st.pc = false) :
    (mretState (enterIrq st code)).pc = st.pc ∧ (mretState (enterIrq st code)).privMode = st.privMode ∧
    (mretState (enterIrq st code)).mstatus.getLsbD 3 = st.mstatus.getLsbD 3 ∧
    ∀ i, i ≠ 7 → i ≠ 11 → i ≠ 12 → (i ≠ 17 ∨ st.privMode = PRIV_M ∨ st.mstatus.getLsbD 17 = false) →
      (mretState (enterIrq st code)).mstatus.getLsbD i = st.mstatus.getLsbD i := by
  have all : ∀ i, i ≠ 7 → i ≠ 11 → i ≠ 12 → (i ≠ 17 ∨ st.privMode = PRIV_M ∨ st.mstatus.getLsbD 17 = false) →
      (mretState (enterIrq st code)).mstatus.getLsbD i = st.mstatus.getLsbD i := by
    intro i h7 h11 h12 h17
    change (mstatusMret (mstatusTrap st.mstatus st.privMode)).getLsbD i = _
    rw [mstatusMret_bits _ _ ⟨h7, h11, h12⟩, mstatusTrap_mpp, mstatusTrap_bits, mstatusTrap_bits]
    by_cases h3 : i = 3; · subst h3; simp
    by_cases h : i = 17
    · subst h
      rcases h17 with h17 | h17 | h17
      · exact absurd rfl h17
      · simp [h17, PRIV_M]
      · rw [h17]; simp
    · simp [h3, h7, h11, h12, h]
  refine ⟨?_, mstatusTrap_mpp _ _, all 3 (by decide) (by decide) (by decide) (.inl (by decide)), all⟩
  exact legalEpc_aligned hpc

/-! ### `wfi` -/

/-- The machine goes on after `wfi` exactly if an enabled interrupt is pending, whether interrupts are on or not. -/
theorem stepIrq_wfi_waits (hh : m.base.halted = true) (h : m.pending lines = 0#64) : stepIrq lines m = m := by
  unfold stepIrq; simp [hh, h]

theorem stepIrq_wfi_ends (hh : m.base.halted = true) (h : m.pending lines ≠ 0#64) :
    stepIrq lines m = { m with base := { m.base with halted := false } } := by
  unfold stepIrq; simp [hh, h]

/-! ### `mie` and `mip` -/

/-- In `stepStage3` an access to `mie` or `mip` in M-mode reads 0 and writes nothing. -/
theorem exec_access {st stf : Stage3State} {w : BitVec 32} {i : Stage3Instr} {a : CsrAccess} (hp : stf.privMode = PRIV_M)
    (hc : csrAccessOf stf i = some a) (hn : a.csr = CSR_MIE ∨ a.csr = CSR_MIP) :
    s3ExecBody st stf w i = { writeReg3 stf a.rd 0#64 with pc := st.pc + 4#64 } := by
  have w0 (x : Stage3State) (v : BitVec 64) : writeCsr3 x CSR_MIE v = x ∧ writeCsr3 x CSR_MIP v = x := ⟨rfl, rfl⟩
  have r0 : readCsr3 stf CSR_MIE = 0#64 ∧ readCsr3 stf CSR_MIP = 0#64 := ⟨rfl, rfl⟩
  have ok (b : Bool) : (decide (stf.privMode < csrPriv stf.mstatus CSR_MIE) || (b && csrReadOnly CSR_MIE) || !csrExists CSR_MIE) = false ∧
      (decide (stf.privMode < csrPriv stf.mstatus CSR_MIP) || (b && csrReadOnly CSR_MIP) || !csrExists CSR_MIP) = false := by
    rw [hp]; cases b <;> exact ⟨rfl, rfl⟩
  have ok1 := ok true
  rw [Bool.true_and, Bool.true_and] at ok1
  unfold csrAccessOf at hc
  split at hc <;> cases hc <;> dsimp only at hn ⊢ <;> rcases hn with rfl | rfl <;>
    simp only [s3ExecBody, ok, ok1, w0, r0, Bool.false_eq_true, ↓reduceIte, ite_self]

/-- **The only difference to `stepStage3`.** An instruction that accesses `mie` or `mip` does what it does there, where both read
    0, except that `rd` gets the value of the register. -/
theorem access_base {a : CsrAccess} (hh : m.base.halted = false) (ha : irqAccess m.base = some a) :
    (m.access lines a).base = writeReg3 (stepStage3 m.base) a.rd (m.read lines a) ∧
    stepStage3 m.base =
      { writeReg3 { m.base with mcycle := m.base.mcycle + 1 } a.rd 0#64 with pc := m.base.pc + 4#64 } := by
  have hs : stepStage3 m.base =
      { writeReg3 { m.base with mcycle := m.base.mcycle + 1 } a.rd 0#64 with pc := m.base.pc + 4#64 } := by
    unfold irqAccess at ha
    split at ha
    · cases ha
    next w hw =>
    split at ha
    · cases ha
    next a' hc =>
    split at ha
    · next hp =>
      cases ha
      rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hp
      obtain ⟨hp, hn⟩ := hp
      rw [stepStage3_fetched hh hp hw]
      exact exec_access hp hc hn
    · cases ha
  refine ⟨?_, hs⟩
  rw [hs]
  unfold IrqState.access writeReg3
  cases h : a.rd == 0#5
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext k
    cases k == a.rd <;> rfl
  · simp only [↓reduceIte]

/-! ### Without interrupts -/

/-- The machine `m` does in this step what `stepStage3` does: after `wfi` no enabled interrupt is pending, and otherwise none
    is taken and the instruction does not access `mie` or `mip`. -/
def Undisturbed (lines : BitVec 3) (m : IrqState) : Prop :=
  if m.base.halted then m.pending lines = 0#64 else m.taken lines = none ∧ irqAccess m.base = none

theorem stepIrq_undisturbed (h : Undisturbed lines m) : stepIrq lines m = { m with base := stepStage3 m.base } := by
  unfold Undisturbed at h
  cases hh : m.base.halted
  · rw [hh] at h
    obtain ⟨h1, h2⟩ := h
    unfold stepIrq
    simp only [hh, h1, h2, Bool.false_eq_true, ↓reduceIte]
  · rw [hh] at h
    rw [stepIrq_wfi_waits hh h]
    have : stepStage3 m.base = m.base := by
      unfold stepStage3 Stage3State.stopped; rw [ite_eq_left hh]
    rw [this]

/-- While nothing disturbs the machine, it runs as `runStage3`. -/
theorem runIrq_undisturbed (n : Nat) (lines : Nat → BitVec 3) (m : IrqState)
    (h : ∀ i, i < n → Undisturbed (lines i) { m with base := runStage3 i m.base }) :
    runIrq n lines m = { m with base := runStage3 n m.base } := by
  induction n generalizing lines m with
  | zero => rfl
  | succ n ih =>
    have h0 : Undisturbed (lines 0) m := h 0 (Nat.succ_pos _)
    rw [runIrq, stepIrq_undisturbed h0, ih]
    · rfl
    · exact fun i hi => h (i + 1) (Nat.succ_lt_succ hi)

/-- **Without interrupts nothing changes.** As long as `mie` is 0 and the program does not access `mie` or `mip`, the machine
    goes through the states of `stepStage3`, whatever happens on the lines. -/
theorem runIrq_eq_runStage3 (n : Nat) (lines : Nat → BitVec 3) (st : Stage3State) (soft : BitVec 64)
    (h : ∀ i, i < n → (runStage3 i st).halted = false → irqAccess (runStage3 i st) = none) :
    runIrq n lines { base := st, mie := 0#64, soft := soft } =
      { base := runStage3 n st, mie := 0#64, soft := soft } := by
  refine runIrq_undisturbed n lines _ fun i hi => ?_
  unfold Undisturbed
  have hp (l : BitVec 3) (b : Stage3State) : IrqState.pending { base := b, mie := 0#64, soft := soft } l = 0#64 := BitVec.and_zero
  split
  · exact hp _ _
  · next hh => exact ⟨taken_none_iff.mpr (.inr (hp _ _)), h i hi (by simpa using hh)⟩

/-- **Interrupts that are off do not disturb.** A program that stays in M-mode with `MIE = 0`, does not access `mie` or `mip`
    and has not reached `wfi` runs as on `stepStage3`, whatever `mie` enables and whatever happens on the lines. -/
theorem runIrq_masked (n : Nat) (lines : Nat → BitVec 3) (m : IrqState)
    (h : ∀ i, i < n → (runStage3 i m.base).halted = false ∧ (runStage3 i m.base).privMode = PRIV_M ∧
      (runStage3 i m.base).mstatus.getLsbD 3 = false ∧ irqAccess (runStage3 i m.base) = none) :
    runIrq n lines m = { m with base := runStage3 n m.base } := by
  refine runIrq_undisturbed n lines m fun i hi => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  unfold Undisturbed
  rw [ite_eq_right (by simpa using h1)]
  exact ⟨taken_mmode_off h2 h3, h4⟩

/-! ### Legal values -/

/-- The control registers have legal values, those for interrupts included, and the program counter is a multiple of 4. -/
structure Legal (m : IrqState) : Prop where
  csr  : CsrLegal m.base
  pc   : jumpMisaligned m.base.pc = false
  /-- `mie` and the bits of `mip` that software writes have only bits that exist. -/
  mie  : m.mie &&& ~~~MIE_FIELDS = 0#64
  soft : m.soft &&& ~~~MIP_FIELDS = 0#64

theorem irqHandler_aligned (mtvec : BitVec 64) (code : BitVec 4) : jumpMisaligned (irqHandler mtvec code) = false := by
  have h1 := (jumpMisaligned_eq_false_iff _).mp (jumpMisaligned_mask mtvec)
  have h2 : (code.zeroExtend 64 <<< 2).toNat % 4 = 0 := by revert code; decide
  rw [jumpMisaligned_eq_false_iff]
  unfold irqHandler
  rw [BitVec.toNat_add]
  split
  · omega
  · rw [show (0#64).toNat = 0 from rfl]; omega

theorem mstatusTrap_fixed (ms : BitVec 64) (priv : BitVec 2) :
    mstatusTrap ms priv &&& ~~~MSTATUS_FIELDS = ms &&& ~~~MSTATUS_FIELDS := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, mstatusTrap_bits]
  by_cases h : i = 3 ∨ i = 7 ∨ i = 11 ∨ i = 12
  · have : (~~~MSTATUS_FIELDS).getLsbD i = false := by rcases h with rfl | rfl | rfl | rfl <;> decide
    rw [this, Bool.and_false, Bool.and_false]
  · rw [not_or, not_or, not_or] at h
    rw [ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_right h.2.2.2]

theorem enterIrq_legal (code : BitVec 4) (h : CsrLegal st) (hpc : jumpMisaligned st.pc = false) :
    CsrLegal (enterIrq st code) :=
  ⟨(by decide : PRIV_M ≠ 2#2), (mstatusTrap_mpp _ _).symm ▸ h.priv, (mstatusTrap_fixed _ _).trans h.mstatus, h.mtvec, hpc,
    h.satp, h.pmpcfg, h.pmpaddr, h.aux⟩

theorem masked (v k : BitVec 64) : v &&& k &&& ~~~k = 0#64 := by
  rw [BitVec.and_assoc, BitVec.and_not_self]; exact BitVec.and_zero

/-- One step keeps all values legal. -/
theorem stepIrq_legal (lines : BitVec 3) (h : Legal m) : Legal (stepIrq lines m) := by
  unfold stepIrq
  split
  · split
    · exact h
    · exact ⟨h.csr, h.pc, h.mie, h.soft⟩
  split
  · exact ⟨enterIrq_legal _ h.csr h.pc, irqHandler_aligned _ _, h.mie, h.soft⟩
  split
  · refine ⟨?_, jumpMisaligned_next h.pc, ?_, ?_⟩
    · unfold IrqState.access writeReg3; dsimp only; split <;> exact h.csr
    · change (if _ then _ else m.mie) &&& _ = _
      split
      · exact masked _ _
      · exact h.mie
    · change (if _ then _ else m.soft) &&& _ = _
      split
      · exact masked _ _
      · exact h.soft
  · exact ⟨stepStage3_csrLegal _ h.csr h.pc, stepStage3_pc_aligned _ h.pc, h.mie, h.soft⟩

theorem pending_fields (h : Legal m) (lines : BitVec 3) : m.pending lines &&& ~~~MIE_FIELDS = 0#64 := by
  unfold IrqState.pending; rw [BitVec.and_assoc, h.mie]; exact BitVec.and_zero

/-- The interrupt that is taken is pending in `mip` and enabled in `mie`. -/
theorem taken_pending (h : Legal m) {code : BitVec 4} (ht : m.taken lines = some code) :
    (m.mip lines).getLsbD code.toNat = true ∧ m.mie.getLsbD code.toNat = true := by
  obtain ⟨_, hp, rfl⟩ := (taken_iff code).mp ht
  have := firstIrq_set (pending_fields h lines) hp
  rwa [IrqState.pending, BitVec.getLsbD_and, Bool.and_eq_true] at this

/-- **All values stay legal** for every program, every number of steps and every behaviour of the lines. -/
theorem runIrq_legal (n : Nat) (lines : Nat → BitVec 3) (h : Legal m) : Legal (runIrq n lines m) := by
  induction n generalizing lines m with
  | zero => exact h
  | succ n ih => exact ih _ (stepIrq_legal _ h)

/-- The machine starts with legal values. -/
theorem legal_reset (mRom domACode domBCode : List (BitVec 32)) : Legal { base := mkStage3State mRom domACode domBCode } :=
  ⟨csrLegal_reset _ _ _, (by decide : jumpMisaligned RESET_PC = false), BitVec.zero_and, BitVec.zero_and⟩

end PhysProofISA.Stage3Irq
