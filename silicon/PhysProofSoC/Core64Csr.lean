import PhysProofSoC.Core64Arith

/-!
# PhysProofSoC.Core64Csr — control registers, `mret` and `sret`

The decoder of the circuit refuses an access to a CSR in the same cases as the ISA model, and one cycle reads and writes
the CSR as `readCsr3` and `writeCsr3` do.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {s : State R M} {st : Stage3State}

theorem bit_eq {w : Nat} (x : BitVec w) (i : Nat) : x.extractLsb' i 1 = BitVec.ofBool (x.getLsbD i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain rfl : j = 0 := by omega
  simp

theorem not_bool (b : Bool) : ~~~BitVec.ofBool b = BitVec.ofBool (!b) := by cases b <;> rfl

theorem csrNo_val : val s .csrNo = (s.reg .ir).extractLsb' 20 12 := val_eq s _
theorem rs1_val : val s .rs1 = (s.reg .ir).extractLsb' 15 5 := val_eq s _

/-! ### Reading -/

theorem csrRd_eq (hr : ∀ c, s.reg (.csr c) = csrOf st c) {csr : BitVec 12} (hn : val s .csrNo = csr) : val s .csrRd = readCsr3 st csr := by
  subst hn
  rw [val_eq]
  simp only [wire, wire.csr, Expr.eval, Ref.val, hr, ofBool_ite]
  rfl

/-! ### What is allowed -/

/-- The mode `p` may use an instruction that the bit `k` of `mstatus` takes away from S-mode. -/
theorem allowedWith_eq (hr : Rel s st) (k : Nat) : (wire.allowedWith k).eval s (core.settle s) =
    BitVec.ofBool (!(st.privMode == PRIV_U || (st.privMode == PRIV_S && st.mstatus.getLsbD k))) := by
  simp only [wire.allowedWith, Expr.eval, Ref.val, hr.csr, hr.priv, bit_eq, BitVec.ofBool_and_ofBool,
    BitVec.ofBool_or_ofBool, not_bool, csrOf]

theorem between_eq (lo hi : BitVec 12) : (wire.between lo hi).eval s (core.settle s) =
    BitVec.ofBool (decide (lo ≤ val s .csrNo) && decide (val s .csrNo ≤ hi)) := by
  have h (a b : BitVec 12) : (!BitVec.ult b a) = decide (a ≤ b) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.ult, BitVec.le_def]
  simp only [wire.between, Expr.eval, Ref.val, not_bool, h, BitVec.ofBool_and_ofBool]

theorem csrExists_eq {csr : BitVec 12} (hn : val s .csrNo = csr) : val s .csrExists = BitVec.ofBool (csrExists csr) := by
  subst hn
  rw [val_eq]
  simp only [wire, Expr.eval, Ref.val, between_eq, BitVec.ofBool_or_ofBool]
  rfl

/-- The access is an illegal instruction: the mode is too low, a read-only CSR would be written, or there is no such
    CSR. -/
def csrRefused (st : Stage3State) (csr : BitVec 12) (writes : Bool) : Bool :=
  decide (st.privMode < csrPriv st.mstatus csr) || (writes && csrReadOnly csr) || !csrExists csr

theorem csrOk_eq (hr : Rel s st) {csr : BitVec 12} (hn : val s .csrNo = csr) {writes : Bool}
    (hw : val s .csrWrites = BitVec.ofBool writes) : val s .csrOk = BitVec.ofBool (!csrRefused st csr writes) := by
  have hx := csrExists_eq hn
  subst hn
  rw [val_eq]
  simp only [wire, Expr.eval, Ref.val, hr.csr, hr.priv, hw, hx, bit_eq, BitVec.ofBool_and_ofBool, not_bool, ofBool_ite,
    csrOf]
  congr 1
  simp only [csrRefused, csrPriv, csrReadOnly, csrMinPriv, Bool.not_or, Bool.not_not]
  rfl

/-! ### Writing -/

theorem pmpLocked_eq (hr : ∀ c, s.reg (.csr c) = csrOf st c) (i : Fin 8) :
    val s (.pmpLocked i) = BitVec.ofBool (pmpAddrLocked8 st.pmpcfg0 i) := by
  have hc := hr .pmpcfg0
  have h0 : pmpTorLocked (st.pmpcfg0.extractLsb' 64 8) = false := by
    have : st.pmpcfg0.extractLsb' 64 8 = 0#8 := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_part, BitVec.toNat_ofNat]; have := st.pmpcfg0.isLt; omega
    rw [this]; rfl
  rw [val_eq]
  revert i
  apply fin8
  case h7 =>
    change ~~~BitVec.ofBool ((s.reg (.csr .pmpcfg0)).extractLsb' 56 8 &&& PMP_L == 0#8) = _
    rw [hc, not_bool, pmpAddrLocked8]
    change _ = BitVec.ofBool (_ || pmpTorLocked (st.pmpcfg0.extractLsb' 64 8))
    rw [h0, Bool.or_false]; rfl
  all_goals
    change ~~~BitVec.ofBool ((s.reg (.csr .pmpcfg0)).extractLsb' _ 8 &&& PMP_L == 0#8) |||
      BitVec.ofBool ((s.reg (.csr .pmpcfg0)).extractLsb' _ 8 &&& 0x98#8 == 0x88#8) = _
    rw [hc, not_bool, BitVec.ofBool_or_ofBool]; rfl

theorem mstatusNew_eq (hr : ∀ c, s.reg (.csr c) = csrOf st c) {csr : BitVec 12} (hn : val s .csrNo = csr) {v : BitVec 64}
    (hv : val s .csrNew = v) (h : csr = CSR_MSTATUS ∨ csr = CSR_SSTATUS) :
    (if (val s .mstatusNew).extractLsb' 11 2 = 2#2 then val s .mstatusNew &&& ~~~0x1800#64 else val s .mstatusNew) =
      (writeCsr3 st csr v).mstatus := by
  have hm := hr .mstatus
  have h1 : val s .mstatusNew = (st.mstatus &&& ~~~MSTATUS_FIELDS) |||
      ((if csr == CSR_MSTATUS then v else (st.mstatus &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK)) &&&
        MSTATUS_FIELDS) := by
    rw [val_eq]
    change (s.reg (.csr .mstatus) &&& ~~~MSTATUS_FIELDS) ||| (val s .mstatusIn &&& MSTATUS_FIELDS) = _
    rw [val_eq s .mstatusIn, hm]
    change _ ||| ((if BitVec.ofBool (val s .csrNo == CSR_MSTATUS) = 1#1 then val s .csrNew else
      (s.reg (.csr .mstatus) &&& ~~~SSTATUS_MASK) ||| (val s .csrNew &&& SSTATUS_MASK)) &&& MSTATUS_FIELDS) = _
    rw [hm, hn, hv, ofBool_ite]; rfl
  rw [h1]
  rcases h with rfl | rfl
  · change _ = legalMstatus _ _
    unfold legalMstatus
    simp only [beq_iff_eq]; rfl
  · change _ = legalMstatus _ _
    unfold legalMstatus
    simp only [beq_iff_eq]; rfl

/-- The number of a CSR. -/
def numberOf : Csr → BitVec 12
  | .mstatus => CSR_MSTATUS | .mtvec => CSR_MTVEC | .mepc => CSR_MEPC | .mcause => CSR_MCAUSE | .mtval => CSR_MTVAL
  | .pmpcfg0 => CSR_PMPCFG0 | .pmpaddr i => CSR_PMPADDR0 + BitVec.ofNat 12 i.val | .satp => CSR_SATP
  | .mscratch => CSR_MSCRATCH | .menvcfg => CSR_MENVCFG | .senvcfg => CSR_SENVCFG | .stvec => CSR_STVEC
  | .sscratch => CSR_SSCRATCH | .sepc => CSR_SEPC | .scause => CSR_SCAUSE | .stval => CSR_STVAL
  | .cycle => CSR_MCYCLE | .instret => CSR_MINSTRET

def setPmpaddr (st : Stage3State) (v : BitVec 64) : Fin 8 → Stage3State
  | 0 => { st with pmpaddr0 := v }
  | 1 => { st with pmpaddr1 := v }
  | 2 => { st with pmpaddr2 := v }
  | 3 => { st with pmpaddr3 := v }
  | 4 => { st with pmpaddr4 := v }
  | 5 => { st with pmpaddr5 := v }
  | 6 => { st with pmpaddr6 := v }
  | 7 => { st with pmpaddr7 := v }

/-- The state of the model after a write of `v` to `c`. -/
def writeTo (st : Stage3State) (v : BitVec 64) : Csr → Stage3State
  | .mstatus => { st with mstatus := legalMstatus st.mstatus v }
  | .mtvec => { st with mtvec := legalTvec st.mtvec v }
  | .mepc => { st with mepc := legalEpc v }
  | .mcause => { st with mcause := v }
  | .mtval => { st with mtval := v }
  | .pmpcfg0 => { st with pmpcfg0 := writePmpCfg0Locked st.pmpcfg0 v }
  | .pmpaddr i => if pmpAddrLocked8 st.pmpcfg0 i then st else setPmpaddr st (v &&& 0x003FFFFFFFFFFFFF#64) i
  | .satp => { st with satp := legalSatp st.satp v }
  | .mscratch => { st with aux := { st.aux with mscratch := v } }
  | .menvcfg => { st with aux := { st.aux with menvcfg := v &&& ENVCFG_MASK } }
  | .senvcfg => { st with aux := { st.aux with senvcfg := v &&& ENVCFG_MASK } }
  | .stvec => { st with aux := { st.aux with stvec := legalTvec st.aux.stvec v } }
  | .sscratch => { st with aux := { st.aux with sscratch := v } }
  | .sepc => { st with aux := { st.aux with sepc := legalEpc v } }
  | .scause => { st with aux := { st.aux with scause := v } }
  | .stval => { st with aux := { st.aux with stval := v } }
  | .cycle => { st with aux := { st.aux with cycleOff := v - BitVec.ofNat 64 st.mcycle } }
  | .instret => { st with aux := { st.aux with instretOff := v - BitVec.ofNat 64 st.mcycle - 1#64 } }

set_option maxRecDepth 1000 in
theorem writeCsr3_at (c : Csr) (v : BitVec 64) : writeCsr3 st (numberOf c) v = writeTo st v c := by
  cases c
  case pmpaddr i => revert i; apply fin8 <;> rfl
  all_goals rfl

/-- A write changes one register. -/
theorem writeTo_other {c c' : Csr} (h : c ≠ c') (v : BitVec 64) : csrOf (writeTo st v c') c = csrOf st c := by
  cases c'
  case pmpaddr j =>
    change csrOf (if pmpAddrLocked8 st.pmpcfg0 j then st else setPmpaddr st _ j) c = _
    split
    · rfl
    · cases c
      case pmpaddr i => rename_i hl; clear hl; revert h; revert i; revert j; apply fin8 <;> apply fin8 <;> intro h <;> first | exact absurd rfl h | rfl
      all_goals revert j; apply fin8 <;> intros <;> rfl
  all_goals
    cases c
    case pmpaddr i => clear h; revert i; apply fin8 <;> rfl
    all_goals first | exact absurd rfl h | rfl

/-- A write to a number without a register has no effect. -/
theorem writeCsr3_none {csr : BitVec 12} (h : ∀ c, csr ≠ numberOf c) (h' : csr ≠ CSR_SSTATUS) (v : BitVec 64) :
    csrOf (writeCsr3 st csr v) = csrOf st := by
  have n (c : Csr) : (csr == numberOf c) = false := beq_eq_false_iff_ne.mpr (h c)
  have a := beq_eq_false_iff_ne.mpr h'
  have p (i : Fin 8) := n (.pmpaddr i)
  have p0 := p 0; have p1 := p 1; have p2 := p 2; have p3 := p 3
  have p4 := p 4; have p5 := p 5; have p6 := p 6; have p7 := p 7
  have m1 := n .mstatus; have m2 := n .mtvec; have m3 := n .mepc; have m4 := n .mcause; have m5 := n .mtval
  have m6 := n .pmpcfg0; have m7 := n .satp; have m8 := n .mscratch; have m9 := n .menvcfg; have ma := n .senvcfg
  have mb := n .stvec; have mc := n .sscratch; have md := n .sepc; have me := n .scause; have mf := n .stval
  have mg := n .cycle; have mh := n .instret
  dsimp only [numberOf] at m1 m2 m3 m4 m5 m6 m7 m8 m9 ma mb mc md me mf mg mh
  change (csr == CSR_PMPADDR0) = false at p0; change (csr == CSR_PMPADDR1) = false at p1
  change (csr == CSR_PMPADDR2) = false at p2; change (csr == CSR_PMPADDR3) = false at p3
  change (csr == CSR_PMPADDR4) = false at p4; change (csr == CSR_PMPADDR5) = false at p5
  change (csr == CSR_PMPADDR6) = false at p6; change (csr == CSR_PMPADDR7) = false at p7
  simp only [writeCsr3, writeAux, p0, p1, p2, p3, p4, p5, p6, p7, a, m1, m2, m3, m4, m5, m6, m7, m8, m9, ma, mb, mc, md,
    me, mf, mg, mh, Bool.false_eq_true, ↓reduceIte]

/-- A write to another number leaves a CSR as it is. Only `mstatus` has two numbers. -/
theorem csr_kept {c : Csr} {csr : BitVec 12} (v : BitVec 64) (h : csr ≠ numberOf c)
    (h' : csr = CSR_SSTATUS → c ≠ .mstatus) : csrOf (writeCsr3 st csr v) c = csrOf st c := by
  by_cases hs : csr = CSR_SSTATUS
  · subst hs
    have := h' rfl
    cases c
    case pmpaddr i => clear h this h'; revert i; apply fin8 <;> rfl
    all_goals first | exact absurd rfl this | rfl
  by_cases hn : ∃ c', csr = numberOf c'
  · obtain ⟨c', rfl⟩ := hn
    rw [writeCsr3_at, writeTo_other]
    rintro rfl; exact h rfl
  · rw [writeCsr3_none (fun c' e => hn ⟨c', e⟩) hs]

theorem tvec_eq (old : E 64) {v o : BitVec 64} (hv : val s .csrNew = v) (ho : old.eval s (core.settle s) = o) :
    (next.tvec old).eval s (core.settle s) = legalTvec o v := by
  subst hv ho
  change (if (val s .csrNew).extractLsb' 1 1 = 1#1 then (val s .csrNew &&& ~~~3#64) ||| (old.eval s (core.settle s) &&& 3#64)
    else val s .csrNew) = _
  rw [bit_eq, ofBool_ite]; rfl

theorem cfgByte_eq {v o : BitVec 64} (hv : val s .csrNew = v) (ho : s.reg (.csr .pmpcfg0) = o) (i : Fin 8) :
    (next.cfgByte i).eval s (core.settle s) =
      mergePmpCfgByte (o.extractLsb' (8 * i.val) 8) (v.extractLsb' (8 * i.val) 8) := by
  subst hv ho
  change (if ~~~BitVec.ofBool (_ &&& PMP_L == 0#8) = 1#1 then _ else if BitVec.ofBool (_ &&& 3#8 == 2#8) = 1#1 then _ else
    _) = _
  rw [not_bool, ofBool_ite, ofBool_ite]; rfl

theorem satp_mode (x : BitVec 4) : BitVec.ofBool (x == 0#4) ||| BitVec.ofBool (x == 8#4) =
    BitVec.ofBool (x == 0#4 || x == 8#4) := BitVec.ofBool_or_ofBool ..

/-- **Writes.** One cycle gives every register the value that `writeCsr3` gives it. -/
theorem written_eq (hr : ∀ c, s.reg (.csr c) = csrOf st c) {csr : BitVec 12} (hn : val s .csrNo = csr) {v : BitVec 64} (hv : val s .csrNew = v)
    (c : Csr) : (next.written c).eval s (core.settle s) = csrOf (writeCsr3 st csr v) c := by
  by_cases hm : c = .mstatus
  · subst hm
    change (if BitVec.ofBool (val s .csrNo == CSR_MSTATUS) ||| BitVec.ofBool (val s .csrNo == CSR_SSTATUS) = 1#1 then
      (if BitVec.ofBool ((val s .mstatusNew).extractLsb' 11 2 == 2#2) = 1#1 then val s .mstatusNew &&& ~~~0x1800#64 else
        val s .mstatusNew) else s.reg (.csr .mstatus)) = _
    rw [hn, BitVec.ofBool_or_ofBool, ofBool_ite, ofBool_ite, hr]
    by_cases h : csr = CSR_MSTATUS ∨ csr = CSR_SSTATUS
    · have := mstatusNew_eq hr hn hv h
      simp only [beq_iff_eq]
      rw [this, ite_eq_left (by rcases h with rfl | rfl <;> rfl)]; rfl
    · have h1 : csr ≠ CSR_MSTATUS := fun e => h (.inl e)
      have h2 : csr ≠ CSR_SSTATUS := fun e => h (.inr e)
      rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, csr_kept v h1 (fun e => absurd e h2)]; rfl
  have sel (n : BitVec 12) (x y : E 64) : (next.sel n x y).eval s (core.settle s) =
      if csr = n then x.eval s (core.settle s) else y.eval s (core.settle s) := by
    change (if BitVec.ofBool (val s .csrNo == n) = 1#1 then _ else _) = _
    rw [hn, ofBool_ite]; simp only [beq_iff_eq]
  by_cases h : csr = numberOf c
  · subst h
    rw [writeCsr3_at]
    cases c
    case mstatus => exact absurd rfl hm
    case pmpaddr i =>
      change (if BitVec.ofBool (val s .csrNo == CSR_PMPADDR0 + BitVec.ofNat 12 i.val) &&& ~~~val s (.pmpLocked i) = 1#1 then
        val s .csrNew &&& _ else s.reg (.csr (.pmpaddr i))) = csrOf (if _ then _ else _) _
      rw [hn, hv, pmpLocked_eq hr, hr, not_bool, BitVec.ofBool_and_ofBool, ofBool_ite, numberOf, beq_self_eq_true,
        Bool.true_and]
      cases pmpAddrLocked8 st.pmpcfg0 i
      · revert i; apply fin8 <;> intros <;> rfl
      · rfl
    case satp =>
      change (if BitVec.ofBool (val s .csrNo == CSR_SATP) &&& (BitVec.ofBool ((val s .csrNew).extractLsb' 60 4 == 0#4) |||
        BitVec.ofBool ((val s .csrNew).extractLsb' 60 4 == 8#4)) = 1#1 then val s .csrNew else s.reg (.csr .satp)) = _
      rw [hn, hv, hr, satp_mode, BitVec.ofBool_and_ofBool, ofBool_ite, numberOf, beq_self_eq_true, Bool.true_and]
      rfl
    case mtvec => exact (sel _ _ _).trans ((ite_eq_left rfl).trans (tvec_eq _ hv (hr .mtvec)))
    case stvec => exact (sel _ _ _).trans ((ite_eq_left rfl).trans (tvec_eq _ hv (hr .stvec)))
    case pmpcfg0 =>
      refine (sel _ _ _).trans ((ite_eq_left rfl).trans ?_)
      simp only [dword, Expr.eval, cfgByte_eq hv (hr .pmpcfg0)]; rfl
    case cycle =>
      refine (sel _ _ _).trans ((ite_eq_left rfl).trans ?_)
      change val s .csrNew = BitVec.ofNat 64 st.mcycle + (v - BitVec.ofNat 64 st.mcycle)
      rw [hv, BitVec.add_comm, BitVec.sub_add_cancel]
    case instret =>
      refine (sel _ _ _).trans ((ite_eq_left rfl).trans ?_)
      change val s .csrNew - 1#64 = BitVec.ofNat 64 st.mcycle + (v - BitVec.ofNat 64 st.mcycle - 1#64)
      rw [hv, BitVec.sub_eq_add_neg (v - _), ← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 st.mcycle),
        BitVec.sub_add_cancel, BitVec.sub_eq_add_neg]
    all_goals
      refine (sel _ _ _).trans ((ite_eq_left rfl).trans ?_)
      simp only [Expr.eval, Ref.val, hv]; rfl
  · rw [csr_kept v h (fun _ => hm), ← hr]
    cases c
    case mstatus => exact absurd rfl hm
    case pmpaddr i =>
      change (if BitVec.ofBool (val s .csrNo == numberOf (.pmpaddr i)) &&& _ = 1#1 then _ else _) = _
      rw [hn, beq_eq_false_iff_ne.mpr h]
      change (if 0#1 &&& _ = 1#1 then _ else _) = _
      rw [BitVec.zero_and]; rfl
    case satp =>
      change (if BitVec.ofBool (val s .csrNo == numberOf .satp) &&& _ = 1#1 then _ else _) = _
      rw [hn, beq_eq_false_iff_ne.mpr h]
      change (if 0#1 &&& _ = 1#1 then _ else _) = _
      rw [BitVec.zero_and]; rfl
    all_goals exact (sel _ _ _).trans (ite_eq_right h)

/-! ### The cycle -/

theorem ite_ind {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (h1 : P a) (h2 : P b) :
    P (if c then a else b) := by split <;> assumption

/-- A write to a CSR leaves the rest as it is. -/
theorem writeCsr3_rest (csr : BitVec 12) (v : BitVec 64) :
    (writeCsr3 st csr v).regs = st.regs ∧ (writeCsr3 st csr v).mem = st.mem ∧
    (writeCsr3 st csr v).privMode = st.privMode ∧ (writeCsr3 st csr v).uartTx = st.uartTx ∧
    (writeCsr3 st csr v).halted = st.halted := by
  unfold writeCsr3; dsimp only
  repeat' apply ite_ind (P := fun x : Stage3State => x.regs = st.regs ∧ x.mem = st.mem ∧ x.privMode = st.privMode ∧
    x.uartTx = st.uartTx ∧ x.halted = st.halted)
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem npc_all : val s .npc = if val s .returns = 1#1 then
      (if val s .isMret = 1#1 then s.reg (.csr .mepc) else s.reg (.csr .sepc)) &&& ~~~3#64
    else if val s .jump = 1#1 then val s .target else s.reg .pc + 4#64 := by
  rw [val_eq, show s.reg .pc + 4#64 = val s .pc4 from (val_eq s .pc4).symm]; rfl

/-- What the three groups for control registers have in common. -/
theorem control_cycle (h : s.reg .phase = Phase.exec) {k : Kind} (f : Flags s k) (hk : k = .csr ∨ k = .mret ∨ k = .sret) :
    (core.step s).reg .phase = Phase.fetch ∧ (core.step s).reg .pc = val s .npc ∧ val s .jump = 0#1 ∧
    val s .store = 0#1 ∧ tx s = [] ∧
    val s .writeRd = ~~~BitVec.ofBool (val s .rd == 0#5) &&& (if k = .csr then 1#1 else 0#1) := by
  have hj : val s .jump = 0#1 := by rw [jump_eq, f.jal, f.jalr, f.branch]; rcases hk with rfl | rfl | rfl <;> simp
  have hl : val s .isLoad = 0#1 := by rw [f.load]; rcases hk with rfl | rfl | rfl <;> rfl
  have hs : val s .isStore = 0#1 := by rw [f.store]; rcases hk with rfl | rfl | rfl <;> rfl
  have ht : val s .trap = 0#1 := by
    rw [trap_eq, f.illegal, f.ecall, f.ebreak, misaligned_eq, memFault_eq, hj, hl, hs]
    rcases hk with rfl | rfl | rfl <;> simp
  have hsl : val s .startLoad = 0#1 := by rw [startLoad_eq h, hl, BitVec.zero_and]
  have hm := start0 h f (by rcases hk with rfl | rfl | rfl <;> decide)
  refine ⟨?_, exec_pc h ht hsl hm, hj, by rw [store_eq h, hs, BitVec.zero_and],
    tx_nil h f (by rcases hk with rfl | rfl | rfl <;> decide), ?_⟩
  · rw [exec_phase h (f.stays h (by rcases hk with rfl | rfl | rfl <;> decide)), ht, hsl, hm, f.wfi]; rcases hk with rfl | rfl | rfl <;> rfl
  · rw [writeRd_eq h f ht, f.lui, f.auipc, f.jal, f.jalr, f.imm, f.reg, f.immW, f.regW, loadUart_eq, hl]
    rcases hk with rfl | rfl | rfl <;> simp

theorem next_csr (h : s.reg .phase = Phase.exec) (c : Csr) : (core.step s).reg (.csr c) =
    if val s .csrWe = 1#1 then (next.written c).eval s (core.settle s) else
      if val s .returns = 1#1 then (next.returned c).eval s (core.settle s) else s.reg (.csr c) := by
  have hb : val s .begins = 0#1 := by rw [begins_eq, (phase_exec h).1, BitVec.zero_and]
  have ht : val s .inTrap = 0#1 := by rw [inTrap_eq, h]; rfl
  change (if val s .begins = 1#1 then _ else if val s .inTrap = 1#1 then _ else if val s .csrWe = 1#1 then _ else
    if val s .inExec &&& val s .returns = 1#1 then _ else _) = _
  rw [hb, ht, (phase_exec h).2.1, show ∀ x : BitVec 1, 1#1 &&& x = x from by decide]; rfl

/-- **An instruction that reads or writes a CSR**, in one cycle. -/
theorem went_csr (h : s.reg .phase = Phase.exec) (hr : Rel s st) (f : Flags s .csr) {csr : BitVec 12}
    (hn : val s .csrNo = csr) {writes : Bool} (hw : val s .csrWrites = BitVec.ofBool writes) {v : BitVec 64}
    (hv : val s .csrNew = v) {rd : BitVec 5} (hrd : val s .rd = rd) :
    Went s (core.step s) st { (if writes then writeCsr3 (writeReg3 st rd (readCsr3 st csr)) csr v
      else writeReg3 st rd (readCsr3 st csr)) with pc := st.pc + 4#64 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := control_cycle h f (.inl rfl)
  have hret : val s .returns = 0#1 := by rw [returns_eq, f.mret, f.sret]; rfl
  have hwe : val s .csrWe = BitVec.ofBool writes := by
    rw [csrWe_eq, (phase_exec h).2.1, f.csr, hw]; cases writes <;> rfl
  have hres : val s .result = readCsr3 st csr := by
    rw [val_eq]
    change (if val s .inMem = 1#1 then _ else if val s .inMulDiv = 1#1 then _ else if val s .isCsr = 1#1 then
      val s .csrRd else _) = _
    rw [(phase_exec h).2.2, (exec_not_late h).1, f.csr, csrRd_eq hr.csr hn]; rfl
  obtain ⟨w1, w2, w3, w4, _⟩ := writeCsr3_rest (st := writeReg3 st rd (readCsr3 st csr)) csr v
  refine ⟨h, h1, ⟨?_, fun r hr0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩, ?_⟩
  · rw [h2, npc_all, hret, h3, hr.pc]; rfl
  · have : (core.step s).mem .regs r = (writeReg3 st rd (readCsr3 st csr)).regs r := by
      rw [step_regs, h6, hrd, hres, writeReg3_regs, hr.regs r hr0]
      cases hz : rd == 0#5
      · simp [beq_eq_false_iff_ne.mp hz]
      · simp [beq_iff_eq.mp hz]
    rw [this]
    cases writes
    · rfl
    · exact (congrFun w1 r).symm
  · have : ramByte (core.step s) a = (writeReg3 st rd (readCsr3 st csr)).mem a := by
      rw [step_ram_same h4, hr.ram a ha, writeReg3_mem]
    rw [this]
    cases writes
    · rfl
    · exact (congrFun w2 a).symm
  · have hc : ∀ c, s.reg (.csr c) = csrOf (writeReg3 st rd (readCsr3 st csr)) c := by
      intro c; rw [csrOf_writeReg]; exact hr.csr c
    rw [next_csr h, hwe, hret]
    cases writes
    · exact hc c
    · exact written_eq hc hn hv c
  · have : (core.step s).reg .priv = (writeReg3 st rd (readCsr3 st csr)).privMode := by
      rw [priv_writeReg, ← hr.priv]
      change (if val s .inTrap = 1#1 then _ else if val s .inExec &&& val s .isMret = 1#1 then _ else
        if val s .inExec &&& val s .isSret = 1#1 then _ else s.reg .priv) = _
      rw [inTrap_eq, h, f.mret, f.sret, ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_right (by simp)]
    rw [this]
    cases writes
    · rfl
    · exact w3.symm
  · rw [h5, List.append_nil]
    cases writes
    · exact writeReg3_uart _ _ _
    · exact w4.trans (writeReg3_uart _ _ _)

/-- **`mret`** leads to the address in `mepc` and the mode in `MPP`. -/
theorem went_mret (h : s.reg .phase = Phase.exec) (hr : Rel s st) (f : Flags s .mret) :
    Went s (core.step s) st { st with
      privMode := st.mstatus.extractLsb' 11 2, mstatus := mstatusMret st.mstatus, pc := legalEpc st.mepc } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := control_cycle h f (.inr (.inl rfl))
  have hret : val s .returns = 1#1 := by rw [returns_eq, f.mret, f.sret]; rfl
  have hwe : val s .csrWe = 0#1 := by rw [csrWe_eq, f.csr]; simp
  have hm : val s .isMret = 1#1 := f.mret
  have ms := hr.csr .mstatus
  refine ⟨h, h1, ⟨?_, fun r hr0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩, ?_⟩
  · rw [h2, npc_all, hret, hm, hr.csr]; rfl
  · rw [step_regs, h6, hr.regs r hr0]; simp
  · rw [step_ram_same h4, hr.ram a ha]
  · rw [next_csr h, hwe, hret]
    change (next.returned c).eval s (core.settle s) = _
    cases c
    case mstatus =>
      change (if val s .isMret = 1#1 then (if BitVec.ofBool ((s.reg (.csr .mstatus)).extractLsb' 11 2 == 3#2) = 1#1 then
        ((s.reg (.csr .mstatus) &&& ~~~0x1888#64) ||| 0x80#64 ||| ((s.reg (.csr .mstatus) &&& 0x80#64) >>> 4)) else
        ((s.reg (.csr .mstatus) &&& ~~~0x1888#64) ||| 0x80#64 ||| ((s.reg (.csr .mstatus) &&& 0x80#64) >>> 4)) &&&
          ~~~0x20000#64) else _) = _
      rw [hm, ms, ofBool_ite]; rfl
    case pmpaddr i => revert i; apply fin8 <;> exact hr.csr _
    all_goals exact hr.csr _
  · change (if val s .inTrap = 1#1 then _ else if val s .inExec &&& val s .isMret = 1#1 then
      (s.reg (.csr .mstatus)).extractLsb' 11 2 else _) = _
    rw [inTrap_eq, h, (phase_exec h).2.1, hm, ms]; rfl
  · rw [h5, List.append_nil]

/-- **`sret`** leads to the address in `sepc` and the mode in `SPP`. -/
theorem went_sret (h : s.reg .phase = Phase.exec) (hr : Rel s st) (f : Flags s .sret) :
    Went s (core.step s) st { st with
      privMode := if st.mstatus.getLsbD 8 then PRIV_S else PRIV_U, mstatus := mstatusSret st.mstatus
      pc := legalEpc st.aux.sepc } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := control_cycle h f (.inr (.inr rfl))
  have hret : val s .returns = 1#1 := by rw [returns_eq, f.mret, f.sret]; rfl
  have hwe : val s .csrWe = 0#1 := by rw [csrWe_eq, f.csr]; simp
  have hm : val s .isMret = 0#1 := f.mret
  have hs : val s .isSret = 1#1 := f.sret
  have ms := hr.csr .mstatus
  refine ⟨h, h1, ⟨?_, fun r hr0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩, ?_⟩
  · rw [h2, npc_all, hret, hm, hr.csr .sepc]; rfl
  · rw [step_regs, h6, hr.regs r hr0]; simp
  · rw [step_ram_same h4, hr.ram a ha]
  · rw [next_csr h, hwe, hret]
    change (next.returned c).eval s (core.settle s) = _
    cases c
    case mstatus =>
      change (if val s .isMret = 1#1 then _ else
        ((s.reg (.csr .mstatus) &&& ~~~0x20122#64) ||| 0x20#64 ||| ((s.reg (.csr .mstatus) &&& 0x20#64) >>> 4))) = _
      rw [hm, ms]; rfl
    case pmpaddr i => revert i; apply fin8 <;> exact hr.csr _
    all_goals exact hr.csr _
  · change (if val s .inTrap = 1#1 then _ else if val s .inExec &&& val s .isMret = 1#1 then _ else
      if val s .inExec &&& val s .isSret = 1#1 then (if (s.reg (.csr .mstatus)).extractLsb' 8 1 = 1#1 then PRIV_S else PRIV_U)
        else _) = _
    rw [inTrap_eq, h, (phase_exec h).2.1, hm, hs, ms, bit_eq, ofBool_ite ((csrOf st .mstatus).getLsbD 8)]; rfl
  · rw [h5, List.append_nil]

/-! ### Instructions -/

theorem csrWrites_eq : val s .csrWrites =
    BitVec.ofBool (((s.reg .ir).extractLsb' 12 3).extractLsb' 0 2 == 1#2 || (s.reg .ir).extractLsb' 15 5 != 0#5) := by
  rw [val_eq]
  change BitVec.ofBool ((val s .f3).extractLsb' 0 2 == 1#2) ||| ~~~BitVec.ofBool (val s .rs1 == 0#5) = _
  rw [show val s .f3 = _ from f3_val, rs1_val, not_bool, BitVec.ofBool_or_ofBool]; rfl

theorem csrNew_eq (hr : Rel s st) : val s .csrNew =
    let old := readCsr3 st ((s.reg .ir).extractLsb' 20 12)
    let src := if ((s.reg .ir).extractLsb' 12 3).extractLsb' 2 1 = 1#1 then ((s.reg .ir).extractLsb' 15 5).zeroExtend 64
      else s.reg .a
    if ((s.reg .ir).extractLsb' 12 3).extractLsb' 1 1 = 1#1 then
      (if ((s.reg .ir).extractLsb' 12 3).extractLsb' 0 1 = 1#1 then old &&& ~~~src else old ||| src) else src := by
  have hs : val s .csrSrc = if (val s .f3).extractLsb' 2 1 = 1#1 then (val s .rs1).zeroExtend 64 else s.reg .a := val_eq s _
  rw [val_eq]
  change (if (val s .f3).extractLsb' 1 1 = 1#1 then (if (val s .f3).extractLsb' 0 1 = 1#1 then
    val s .csrRd &&& ~~~val s .csrSrc else val s .csrRd ||| val s .csrSrc) else val s .csrSrc) = _
  rw [hs, csrRd_eq hr.csr csrNo_val, show val s .f3 = _ from f3_val, rs1_val]

/-- The six instructions for CSRs, for `v` and `writes` as the instruction gives them. -/
theorem csr_result (h : s.reg .phase = Phase.exec) (hp : st.halted = false) (hr : Rel s st) {writes : Bool}
    (hw : val s .csrWrites = BitVec.ofBool writes) {v : BitVec 64} (hv : val s .csrNew = v)
    (fc : val s .csrOk = 1#1 → Flags s .csr) (fi : val s .csrOk = 0#1 → Flags s .illegal) :
    Result s st (if csrRefused st ((s.reg .ir).extractLsb' 20 12) writes then
        trap3 st CAUSE_ILLEGAL_INSN ((s.reg .ir).zeroExtend 64)
      else { (if writes then
          writeCsr3 (writeReg3 st ((s.reg .ir).extractLsb' 7 5) (readCsr3 st ((s.reg .ir).extractLsb' 20 12)))
            ((s.reg .ir).extractLsb' 20 12) v
        else writeReg3 st ((s.reg .ir).extractLsb' 7 5) (readCsr3 st ((s.reg .ir).extractLsb' 20 12)))
        with pc := st.pc + 4#64 }) .quick := by
  have ho := csrOk_eq hr csrNo_val hw
  cases hx : csrRefused st ((s.reg .ir).extractLsb' 20 12) writes
  · rw [hx] at ho
    refine .went (went_csr h hr (fc ho) csrNo_val hw hv rd_val) ?_
    cases writes
    · exact (halted_writeReg _ _ _).trans hp
    · exact (writeCsr3_rest _ _).2.2.2.2.trans ((halted_writeReg _ _ _).trans hp)
  · rw [hx] at ho
    have f := fi ho
    exact .trapped (trapped_system h hr f (.inr (.inr ⟨rfl, rfl, rfl⟩))) (tx_nil h f (by decide))

end PhysProofSoC.Core64
