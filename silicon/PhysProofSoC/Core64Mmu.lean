import PhysProofSoC.Core64Walk
import PhysProofSoC.Core64Pmp
import PhysProofSoC.Core64Arith

/-!
# PhysProofSoC.Core64Mmu — the processor translates addresses as the model does

A walk through the page tables takes two cycles for each level: the phase `walk` reads an entry, the phase `entry` checks it.
`walk_ends` follows the walk by induction over the levels. `fetch_translates` and `data_translates` add its start. At the end the processor is back
in the phase that asked, with the physical address of the model, or at the exception that the model has.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {s : State R M} {st : Stage3State}

/-! ### One entry of a page table -/

theorem masked (x : BitVec 64) (i : Nat) (hi : i < 64) : (x &&& BitVec.ofNat 64 (2 ^ i) != 0#64) = x.getLsbD i := by
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq]
  constructor
  · intro h
    refine Classical.byContradiction fun hx => h (BitVec.eq_of_getLsbD_eq fun j hj => ?_)
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow, BitVec.getLsbD_zero]
    by_cases e : i = j
    · subst e; rw [Bool.not_eq_true] at hx; rw [hx, Bool.false_and]
    · simp [e]
  · intro h e
    have := congrArg (·.getLsbD i) e
    rw [BitVec.getLsbD_and, h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow, decide_eq_true hi, decide_eq_true rfl] at this
    simp at this

theorem masked_dau (x : BitVec 64) : (x &&& 0xD0#64 != 0#64) = (x.getLsbD 4 || x.getLsbD 6 || x.getLsbD 7) := by
  have e : x &&& 0xD0#64 = (x &&& BitVec.ofNat 64 (2 ^ 4)) ||| (x &&& BitVec.ofNat 64 (2 ^ 6)) ||| (x &&& BitVec.ofNat 64 (2 ^ 7)) := by
    rw [← BitVec.and_or_distrib_left, ← BitVec.and_or_distrib_left]; rfl
  have z (a b : BitVec 64) : (a ||| b != 0#64) = (a != 0#64 || b != 0#64) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, bne_iff_ne, bne_iff_ne, bne_iff_ne, ne_eq, BitVec.or_eq_zero_iff]
    exact Decidable.not_and_iff_or_not
  rw [e, z, z, masked x 4 (by decide), masked x 6 (by decide), masked x 7 (by decide)]

theorem high_zero (x : BitVec 64) : (x >>> 54 != 0#64) = !(x.extractLsb' 54 10 == 0#10) := by
  rw [bne, Bool.not_inj_iff, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, toNat_part,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := x.isLt; omega

/-- The bits of an entry. -/
structure Bits (e : BitVec 64) (v r w x u a d : Bool) : Prop where
  v : e.getLsbD 0 = v
  r : e.getLsbD 1 = r
  w : e.getLsbD 2 = w
  x : e.getLsbD 3 = x
  u : e.getLsbD 4 = u
  a : e.getLsbD 6 = a
  d : e.getLsbD 7 = d

/-- The rights of an entry: `pteAllowsHw` for the mode `priv`, which is not M-mode. -/
def rights (user sum mxr : Bool) (acc : MemAccess) (r w x u a d : Bool) : Bool :=
  a && (match acc with | .read => r || (mxr && x) | .write => w && d | .exec => x) &&
    if user then u else !u || (sum && acc != .exec)

theorem entry_model {e : BitVec 64} {v r w x u a d : Bool} (b : Bits e v r w x u a d) {p : BitVec 2}
    (hp : p = PRIV_U ∨ p = PRIV_S) (m : BitVec 64) (acc : MemAccess) :
    pteValid e = v ∧ pteReserved e = (!r && w || !(e.extractLsb' 54 10 == 0#10) || (!r && !x && (u || a || d))) ∧
    pteIsLeaf e = ((r || x) && !(!r && w)) ∧
    (v = true → (!r && w) = false → (r || x) = true →
      pteAllowsHw p m e acc = rights (p == PRIV_U) (m.getLsbD 18) (m.getLsbD 19) acc r w x u a d) := by
  have hv : pteValid e = v := (masked e 0 (by decide)).trans b.v
  have hr : pteR e = r := (masked e 1 (by decide)).trans b.r
  have hw : pteW e = w := (masked e 2 (by decide)).trans b.w
  have hx : pteX e = x := (masked e 3 (by decide)).trans b.x
  have hu : pteU e = u := (masked e 4 (by decide)).trans b.u
  have ha : pteA e = a := (masked e 6 (by decide)).trans b.a
  have hd : pteD e = d := (masked e 7 (by decide)).trans b.d
  refine ⟨hv, ?_, ?_, fun h1 h2 h3 => ?_⟩
  · rw [pteReserved, pteReservedRW, hr, hw, hx, high_zero, masked_dau, b.u, b.a, b.d]
  · rw [pteIsLeaf, pteReservedRW, hr, hw, hx]
  · -- with `R` set the other bits stay
    have o (i : Nat) (hi : i < 64) : ((e ||| PTE_R) &&& BitVec.ofNat 64 (2 ^ i) != 0#64) = (e.getLsbD i || decide (i = 1)) := by
      rw [masked _ i hi, BitVec.getLsbD_or, show PTE_R = BitVec.ofNat 64 (2 ^ 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow]
      simp [hi, eq_comm]
    have ov : pteValid (e ||| PTE_R) = true := (o 0 (by decide)).trans (by rw [b.v, h1]; rfl)
    have or' : pteR (e ||| PTE_R) = true := (o 1 (by decide)).trans (by simp)
    have ou : pteU (e ||| PTE_R) = u := (o 4 (by decide)).trans (by rw [b.u]; simp)
    unfold pteAllowsHw pteMxrRead pteAllowsAccess pteReservedRW
    rw [hv, hr, hw, hx, hu, ha, hd, ov, or', ou, h1]
    generalize pteW (e ||| PTE_R) = w'; generalize pteX (e ||| PTE_R) = x'
    clear hv hr hw hx hu ha hd ov or' ou o b
    generalize m.getLsbD 18 = sum; generalize m.getLsbD 19 = mxr
    rcases hp with rfl | rfl <;> cases acc <;> revert r w x u a d sum mxr w' x' <;> decide

/-- The part of `s` that says which access the processor wants. `exec` stands for the fetch of an instruction. -/
structure Side (s : State R M) (acc : MemAccess) : Prop where
  data  : val s .dataSide = BitVec.ofBool (acc != .exec)
  store : acc ≠ .exec → val s .isStore = BitVec.ofBool (acc == .write)

/-- The machine as the access sees it. -/
def view (st : Stage3State) (acc : MemAccess) : Stage3State := if acc = .exec then st else st.dataView

theorem pteBit_eq (i : Nat) : (wire.pteBit i).eval s (core.settle s) = BitVec.ofBool ((val s .pte).getLsbD i) := bit_eq _ _

theorem pteAllows_eq (hr : Rel s st) {acc : MemAccess} (hs : Side s acc) {p : BitVec 2} (hp : val s .accPriv = p)
    {v r w x u a d : Bool} (b : Bits (val s .pte) v r w x u a d) :
    val s .pteAllows = BitVec.ofBool (rights (p == PRIV_U) (st.mstatus.getLsbD 18) (st.mstatus.getLsbD 19) acc r w x u a d) := by
  rw [val_eq]
  change (wire.pteBit 6).eval s (core.settle s) &&&
    (if val s .dataSide = 1#1 then
      (if val s .isStore = 1#1 then (wire.pteBit 2).eval s (core.settle s) &&& (wire.pteBit 7).eval s (core.settle s)
        else (wire.pteBit 1).eval s (core.settle s) ||| ((s.reg (.csr .mstatus)).extractLsb' 19 1 &&& (wire.pteBit 3).eval s (core.settle s)))
      else (wire.pteBit 3).eval s (core.settle s)) &&&
    (if BitVec.ofBool (val s .accPriv == PRIV_U) = 1#1 then (wire.pteBit 4).eval s (core.settle s)
      else ~~~(wire.pteBit 4).eval s (core.settle s) ||| (val s .dataSide &&& (s.reg (.csr .mstatus)).extractLsb' 18 1)) = _
  simp only [pteBit_eq, b.r, b.w, b.x, b.u, b.a, b.d, hs.data, hp, hr.csr, csrOf, bit_eq]
  have h := hs.store
  generalize st.mstatus.getLsbD 18 = sum; generalize st.mstatus.getLsbD 19 = mxr; generalize (p == PRIV_U) = user
  cases acc
  · rw [h (by decide)]; clear h b; revert r w x u a d sum mxr user; decide
  · rw [h (by decide)]; clear h b; revert r w x u a d sum mxr user; decide
  · clear h b; generalize val s .isStore = y; revert r w x u a d sum mxr user y; decide

/-- **The phase `entry` judges an entry as the model does.** -/
theorem pteFault_eq (hr : Rel s st) {acc : MemAccess} (hs : Side s acc) (hp : val s .accPriv = (view st acc).privMode)
    (hu : (view st acc).privMode = PRIV_U ∨ (view st acc).privMode = PRIV_S) {l : Nat} (hl : l ≤ 2)
    (hv : s.reg .level = BitVec.ofNat 2 l) {e : BitVec 64} (he : val s .pte = e) :
    val s .pteFault = BitVec.ofBool (entryFault (view st acc) acc l e) ∧
    (entryFault (view st acc) acc l e = false → val s .pteLeaf = BitVec.ofBool (pteIsLeaf e)) := by
  subst he
  have b : Bits (val s .pte) _ _ _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm : (view st acc).mstatus = st.mstatus := by unfold view; split <;> rfl
  obtain ⟨e1, e2, e3, e4⟩ := entry_model b hu st.mstatus acc
  have hal := pteAllows_eq hr hs hp b
  have hlf : val s .pteLeaf = BitVec.ofBool ((val s .pte).getLsbD 1 || (val s .pte).getLsbD 3) := by
    rw [val_eq]
    change (wire.pteBit 1).eval s (core.settle s) ||| (wire.pteBit 3).eval s (core.settle s) = _
    rw [pteBit_eq, pteBit_eq, BitVec.ofBool_or_ofBool]
  have hf : val s .pteFault = ~~~(wire.pteBit 0).eval s (core.settle s) |||
      (~~~(wire.pteBit 1).eval s (core.settle s) &&& (wire.pteBit 2).eval s (core.settle s)) |||
      ~~~BitVec.ofBool ((val s .pte).extractLsb' 54 10 == 0#10) |||
      (if val s .pteLeaf = 1#1 then
        ~~~val s .pteAllows ||| (~~~BitVec.ofBool (s.reg .level == 0#2) &&& ~~~BitVec.ofBool ((val s .pte).extractLsb' 10 9 == 0#9)) |||
          ((s.reg .level).extractLsb' 1 1 &&& ~~~BitVec.ofBool ((val s .pte).extractLsb' 19 9 == 0#9))
      else BitVec.ofBool (s.reg .level == 0#2) ||| (wire.pteBit 4).eval s (core.settle s) |||
        (wire.pteBit 6).eval s (core.settle s) ||| (wire.pteBit 7).eval s (core.settle s)) := val_eq s _
  rw [hf, hlf, hal, hv]
  unfold entryFault
  rw [hm, e1, e2, e3]
  simp only [pteBit_eq]
  replace e4 := e4
  revert e4
  generalize pteAllowsHw _ _ _ _ = ok
  generalize rights _ _ _ _ _ _ _ _ _ _ = ok'
  generalize (val s .pte).getLsbD 0 = v; generalize (val s .pte).getLsbD 1 = r; generalize (val s .pte).getLsbD 2 = w
  generalize (val s .pte).getLsbD 3 = x; generalize (val s .pte).getLsbD 4 = u; generalize (val s .pte).getLsbD 6 = a
  generalize (val s .pte).getLsbD 7 = d
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  unfold leafFits
  generalize ((val s .pte).extractLsb' 54 10 == 0#10) = hi; generalize ((val s .pte).extractLsb' 10 9 == 0#9) = n0
  generalize ((val s .pte).extractLsb' 19 9 == 0#9) = n1
  intro e4
  by_cases c : v = true ∧ (!r && w) = false ∧ (r || x) = true
  · rw [e4 c.1 c.2.1 c.2.2]
    clear e4 c
    rcases hl' with rfl | rfl | rfl <;> revert ok' v r w x u a d hi n0 n1 <;> decide
  · clear e4
    revert c
    rcases hl' with rfl | rfl | rfl <;> revert ok ok' v r w x u a d hi n0 n1 <;> decide

/-! ### What the access is -/

/-- The word, the operands and the program counter that belong to the access. -/
structure Asks (s : State R M) (acc : MemAccess) (va : BitVec 64) : Prop where
  store : acc ≠ .exec → val s .isStore = BitVec.ofBool (acc == .write)
  va    : (if acc = .exec then s.reg .pc else s.reg .a + if val s .isStore = 1#1 then val s .immSx else val s .immIx) = va

/-- The registers that hold an instruction are the same. -/
structure Holds (s s' : State R M) : Prop where
  ir : s'.reg .ir = s.reg .ir
  a  : s'.reg .a = s.reg .a
  b  : s'.reg .b = s.reg .b
  pc : s'.reg .pc = s.reg .pc

theorem Holds.refl (s : State R M) : Holds s s := ⟨rfl, rfl, rfl, rfl⟩
theorem Holds.trans {s1 s2 s3 : State R M} (h : Holds s1 s2) (h' : Holds s2 s3) : Holds s1 s3 :=
  ⟨h'.ir.trans h.ir, h'.a.trans h.a, h'.b.trans h.b, h'.pc.trans h.pc⟩

theorem Asks.next {s' : State R M} {acc : MemAccess} {va : BitVec 64} (h : Asks s acc va) (k : Holds s s') : Asks s' acc va := by
  have e1 : val s' .isStore = val s .isStore := by
    rw [val_eq, val_eq]; simp only [wire, oneOf, Expr.eval, Ref.val, op_val, f3_val, k.ir]
  have e2 : val s' .immSx = val s .immSx := by
    rw [val_eq, val_eq]; change (val s' .immS).signExtend 64 = (val s .immS).signExtend 64
    rw [val_eq s' .immS, val_eq s .immS]; simp only [wire, Expr.eval, Ref.val, k.ir]
  have e3 : val s' .immIx = val s .immIx := by
    rw [val_eq, val_eq]; change (val s' .immI).signExtend 64 = (val s .immI).signExtend 64
    rw [val_eq s' .immI, val_eq s .immI]; simp only [wire, Expr.eval, Ref.val, k.ir]
  exact ⟨fun hx => e1.trans (h.store hx), by rw [e1, e2, e3, k.a, k.pc]; exact h.va⟩

theorem Asks.vaddr {acc : MemAccess} {va : BitVec 64} (h : Asks s acc va) (hd : val s .dataSide = BitVec.ofBool (acc != .exec)) :
    val s .vaddr = va := by
  rw [← h.va, val_eq]
  change (if val s .dataSide = 1#1 then s.reg .a + (if val s .isStore = 1#1 then val s .immSx else val s .immIx) else s.reg .pc) = _
  rw [hd]; cases acc <;> rfl

theorem dataSide_eq : val s .dataSide = val s .inExec ||| ((val s .inWalk ||| val s .inEntry) &&& s.reg .data) := val_eq s _

/-- Outside the phase `walk` the rights are those of the mode of the access. -/
theorem accPriv_view (hr : Rel s st) {acc : MemAccess} (hd : val s .dataSide = BitVec.ofBool (acc != .exec))
    (hw : val s .inWalk = 0#1) : val s .accPriv = (view st acc).privMode := by
  rw [val_eq]
  change (if val s .inWalk = 1#1 then _ else if val s .dataSide = 1#1 then
    (if BitVec.ofBool (s.reg .priv == PRIV_M) &&& (s.reg (.csr .mstatus)).extractLsb' 17 1 = 1#1 then
      (s.reg (.csr .mstatus)).extractLsb' 11 2 else s.reg .priv) else s.reg .priv) = _
  rw [hw, hd, hr.priv, hr.csr, bit_eq, BitVec.ofBool_and_ofBool, ofBool_ite, ofBool_ite]
  cases acc <;> rfl

/-- The registers that hold the instruction change only in `decode`, `exec` and the phases of a multiplication. -/
theorem holds (h1 : BitVec.ofBool (s.reg .phase == Phase.decode) = 0#1) (h2 : val s .mdStart = 0#1)
    (h3 : val s .inMulDiv = 0#1) (h4 : (core.step s).reg .pc = s.reg .pc) : Holds s (core.step s) := by
  refine ⟨?_, ?_, ?_, h4⟩
  · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else s.reg .ir) = _
    rw [h1]; rfl
  · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else if val s .mdStart = 1#1 then _ else
      if val s .inMulDiv = 1#1 then _ else s.reg .a) = _
    rw [h1, h2, h3]; rfl
  · change (if BitVec.ofBool (s.reg .phase == Phase.decode) = 1#1 then _ else if val s .mdStart = 1#1 then _ else s.reg .b) = _
    rw [h1, h2]; rfl

/-! ### The two cycles of a level -/

/-- `mcause` if the address cannot be translated. -/
def pageCause : MemAccess → BitVec 64
  | .read => CAUSE_LOAD_PAGE_FAULT | .write => CAUSE_STORE_PAGE_FAULT | .exec => CAUSE_FETCH_PAGE_FAULT

/-- `mcause` if the entries for memory protection refuse the access, or if there is nothing at its address. -/
def accessCause : MemAccess → BitVec 64
  | .read => CAUSE_LOAD_FAULT | .write => CAUSE_STORE_FAULT | .exec => CAUSE_FETCH_FAULT

/-- The processor is in the phase `ph` of a walk for the access, at the page table of level `l`. -/
structure Walking (s : State R M) (st : Stage3State) (acc : MemAccess) (va : BitVec 64) (l : Nat) (ph : BitVec 4) : Prop where
  phase : s.reg .phase = ph
  rel   : Rel s st
  asks  : Asks s acc va
  level : s.reg .level = BitVec.ofNat 2 l
  data  : s.reg .data = BitVec.ofBool (acc != .exec)
  phys  : s.reg .physical = 1#1

theorem walk_flags {ph : BitVec 4} (h : s.reg .phase = ph) (hp : ph = Phase.walk ∨ ph = Phase.entry) :
    val s .inFetch = 0#1 ∧ val s .inExec = 0#1 ∧ val s .late = 0#1 ∧ val s .inTrap = 0#1 ∧
    val s .inWalk = BitVec.ofBool (ph == Phase.walk) ∧ val s .inEntry = BitVec.ofBool (ph == Phase.entry) ∧
    val s .inMulDiv = 0#1 ∧ val s .mdStart = 0#1 ∧ BitVec.ofBool (s.reg .phase == Phase.decode) = 0#1 := by
  subst h
  have a1 : val s .inFetch = 0#1 := by rw [val_eq]; rcases hp with h | h <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide
  have a2 : val s .inExec = 0#1 := by rw [val_eq]; rcases hp with h | h <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide
  have a3 : val s .inMem = 0#1 := by rw [val_eq]; rcases hp with h | h <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide
  have a4 : val s .inMulDiv = 0#1 := by rw [val_eq]; rcases hp with h | h <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide
  refine ⟨a1, a2, ?_, ?_, val_eq s _, val_eq s _, a4, ?_, ?_⟩
  · rw [late_eq, a3, a4, BitVec.zero_and]; rfl
  · rw [inTrap_eq]; rcases hp with h | h <;> rw [h] <;> decide
  · rw [val_eq]; change val s .inExec &&& _ = _; rw [a2, BitVec.zero_and]
  · rcases hp with h | h <;> rw [h] <;> decide

/-- What both phases have in common. -/
theorem Walking.stays {acc : MemAccess} {va : BitVec 64} {l : Nat} {ph : BitVec 4} (h : Walking s st acc va l ph)
    (hp : ph = Phase.walk ∨ ph = Phase.entry) :
    Rel (core.step s) st ∧ Holds s (core.step s) ∧ tx s = [] ∧ (core.step s).reg .data = BitVec.ofBool (acc != .exec) ∧
    (core.step s).reg .physical = 1#1 ∧ val s .dataSide = BitVec.ofBool (acc != .exec) ∧ val s .vaddr = va := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := walk_flags h.phase hp
  obtain ⟨i1, i2, i3, i4⟩ := idle p1 p2 p3
  have hw : val s .inWalk ||| val s .inEntry = 1#1 := by rw [p4, p5]; rcases hp with rfl | rfl <;> decide
  have hd : val s .dataSide = BitVec.ofBool (acc != .exec) := by
    rw [dataSide_eq, p1, hw, h.data]; generalize BitVec.ofBool _ = x; revert x; decide
  refine ⟨(data_same h.rel.data (quiet_idle p0 p1 p3) i1 i2).rel (i4.trans h.rel.pc), holds p8 p7 p6 i4, i3, hd, ?_, hd,
    h.asks.vaddr hd⟩
  change val s .startWalk ||| val s .inWalk ||| val s .inEntry = _
  rw [(idle_stays p0 p1).2, BitVec.zero_or, hw]

theorem accCause_view : val s .accCause = if val s .needWalk ||| val s .inEntry = 1#1 then
      (3#2 ++ (val s .dataSide &&& val s .isStore)) ++ val s .dataSide else
    if val s .crosses &&& val s (.pmpOk 0) = 1#1 then (1#2 ++ val s .isStore) ++ 0#1 else
    if val s .dataSide = 1#1 then (1#2 ++ val s .isStore) ++ 1#1 else 1#4 := val_eq s _

theorem page_cause {acc : MemAccess} (hd : val s .dataSide = BitVec.ofBool (acc != .exec))
    (hs : acc ≠ .exec → val s .isStore = BitVec.ofBool (acc == .write)) (h : val s .needWalk ||| val s .inEntry = 1#1) :
    (val s .accCause).zeroExtend 64 = pageCause acc := by
  rw [accCause_view, h, hd, ite_eq_left rfl]
  cases acc
  · rw [hs (by decide)]; decide
  · rw [hs (by decide)]; decide
  · generalize val s .isStore = x; revert x; decide

theorem access_cause {acc : MemAccess} (hd : val s .dataSide = BitVec.ofBool (acc != .exec))
    (hs : acc ≠ .exec → val s .isStore = BitVec.ofBool (acc == .write)) (h : val s .needWalk ||| val s .inEntry = 0#1)
    (hc : val s .crosses = 0#1) : (val s .accCause).zeroExtend 64 = accessCause acc := by
  rw [accCause_view, h, hd, hc, BitVec.zero_and]
  cases acc
  · rw [hs (by decide)]; decide
  · rw [hs (by decide)]; decide
  · rfl

/-- An exception during a walk. -/
theorem walk_trapped {cause va : BitVec 64} (h1 : val s .inExec = 0#1) (hr : Rel (core.step s) st)
    (hp : (core.step s).reg .phase = Phase.trap) (hc : (val s .accCause).zeroExtend 64 = cause) (hv : val s .vaddr = va) :
    Trapped (core.step s) st (trap3 st cause va) := by
  refine ⟨hp, hr, ?_⟩
  have c1 : (core.step s).reg .cause = val s .accCause := by
    change (if val s .inExec = 1#1 then _ else val s .accCause) = _; rw [h1]; rfl
  have c2 : (core.step s).reg .tval = val s .vaddr := by
    change (if val s .inExec = 1#1 then _ else val s .vaddr) = _; rw [h1]; rfl
  rw [c1, c2, hc, hv]

theorem crosses_eq : val s .crosses = s.reg .physical &&& ((val s .addr).extractLsb' 12 1 ^^^ (val s .addr + (val s .size).zeroExtend 64).extractLsb' 12 1) := by
  rw [show val s .addr + (val s .size).zeroExtend 64 = val s .last from (val_eq s .last).symm]; exact val_eq s _

/-- An aligned doubleword is inside one page. -/
theorem aligned_inside {a : BitVec 64} (h : a.extractLsb' 0 3 = 0#3) :
    a.extractLsb' 12 1 ^^^ (a + (7#3).zeroExtend 64).extractLsb' 12 1 = 0#1 := by
  have e : (a + (7#3).zeroExtend 64).extractLsb' 12 1 = a.extractLsb' 12 1 := by
    rw [← BitVec.toNat_inj, toNat_part, toNat_part, BitVec.toNat_add]
    have := congrArg BitVec.toNat h
    rw [toNat_part, show (0#3).toNat = 0 from rfl] at this
    rw [show ((7#3).zeroExtend 64).toNat = 7 from rfl]
    have := a.isLt; omega
  rw [e, BitVec.xor_self]

theorem pteAddr_low (table : BitVec 44) (v : BitVec 9) : (pteAddr table v).extractLsb' 0 3 = 0#3 := by
  rw [← BitVec.toNat_inj, toNat_part, pteAddr, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem toNat_cat {n m : Nat} (x : BitVec n) (y : BitVec m) : (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt y.isLt]

theorem pteAddr_cat (table : BitVec 44) (v : BitVec 9) :
    ((table ++ v ++ 0#3 : BitVec (44 + 9 + 3))).zeroExtend 64 = pteAddr table v := by
  have h1 := table.isLt; have h2 := v.isLt
  rw [← BitVec.toNat_inj, pteAddr, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, toNat_cat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem ppn_cat (e : BitVec 64) : (e.extractLsb' 28 26 ++ e.extractLsb' 19 9 ++ e.extractLsb' 10 9 : BitVec (26 + 9 + 9)) = ptePpn e := by
  have := e.isLt
  rw [← BitVec.toNat_inj, toNat_cat, toNat_cat, ptePpn, toNat_part, toNat_part, toNat_part, toNat_part]; omega

theorem next_cat (e : BitVec 64) (v : BitVec 9) :
    ((e.extractLsb' 28 26 ++ e.extractLsb' 19 9 ++ e.extractLsb' 10 9 ++ (v ++ 0#3 : BitVec 12) : BitVec 56)).zeroExtend 64 =
      pteAddr (ptePpn e) v := by
  rw [← pteAddr_cat, ← ppn_cat, ← BitVec.toNat_inj]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, toNat_cat, BitVec.toNat_ofNat]; omega

/-- **The phase `walk`** reads the entry at `a`. -/
theorem walk_cycle {acc : MemAccess} {va a : BitVec 64} {l : Nat} (h : Walking s st acc va l Phase.walk)
    (ha : (s.reg .pa).zeroExtend 64 = a) (h8 : a.extractLsb' 0 3 = 0#3) :
    tx s = [] ∧ Holds s (core.step s) ∧
    (entryReadable st a = true → Walking (core.step s) st acc va l Phase.entry ∧ val (core.step s) .pte = readU64 st.mem a) ∧
    (entryReadable st a = false → Trapped (core.step s) st (trap3 st (accessCause acc) va)) := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := walk_flags h.phase (.inl rfl)
  obtain ⟨hr, hh, ht, hd, hq, hds, hva⟩ := h.stays (.inl rfl)
  obtain ⟨n1, n2⟩ := idle_stays p0 p1
  have haddr : val s .addr = a := by
    rw [val_eq]; change (if s.reg .physical = 1#1 then (s.reg .pa).zeroExtend 64 else _) = _; rw [h.phys]; exact ha
  have hsize : val s .size = 7#3 := by
    rw [val_eq]; change (if val s .inWalk = 1#1 then 7#3 else _) = _; rw [p4]; rfl
  have hc : val s .crosses = 0#1 := by rw [crosses_eq, haddr, hsize, aligned_inside h8, BitVec.and_zero]
  have hw : Wants s PRIV_S PMP_R := by
    constructor
    · rw [val_eq]; change (if val s .inWalk = 1#1 then PRIV_S else _) = _; rw [p4]; rfl
    · intro c; rw [p0, p1, BitVec.zero_and]; revert c; decide
  have hok : val s .permitted &&& val s .inRam = BitVec.ofBool (entryReadable st a) := by
    rw [permitted_eq h.rel hc n1 hw haddr hsize (by decide), inRam_eq, haddr, hsize, BitVec.ofBool_and_ofBool, entryReadable,
      show (8 : Nat) = 7 + 1 from rfl, inDramRange_eq (n := 7) (by decide)]; rfl
  have hph : (core.step s).reg .phase = if entryReadable st a then Phase.entry else Phase.trap := by
    change (next .phase).eval s (core.settle s) = _
    simp only [next, Expr.eval, Ref.val, p0, n2, p4]
    change (if val s .permitted &&& val s .inRam = 1#1 then _ else _) = _
    rw [hok, ofBool_ite]
  refine ⟨ht, hh, fun hy => ⟨⟨by rw [hph, hy]; rfl, hr, h.asks.next hh, ?_, hd, hq⟩, ?_⟩, fun hy => ?_⟩
  · change (if val s .inEntry = 1#1 then _ else if val s .inWalk = 1#1 then s.reg .level else _) = _
    rw [p5, p4]; exact h.level
  · have hb := banks_read (s := s) (s' := core.step s) (a := a) (fun i => by rw [step_q, haddr]) (by
      change (val s .addr).extractLsb' 0 3 = _; rw [haddr])
    rw [entryReadable, Bool.and_eq_true] at hy
    have hm := hy.2
    rw [show (8 : Nat) = 7 + 1 from rfl, inDramRange_eq (n := 7) (by decide), Bool.and_eq_true] at hm
    have hk (k : Fin 8) : val (core.step s) (.rbyte k) = st.mem (a + BitVec.ofNat 64 k.val) := by
      rw [hb k]; exact h.rel.ram _ (inDram_between (by decide) (Nat.le_of_lt_succ k.isLt) hm.1 hm.2)
    rw [val_eq]
    change (val (core.step s) (.rbyte 7) ++ val (core.step s) (.rbyte 6) ++ val (core.step s) (.rbyte 5) ++
      val (core.step s) (.rbyte 4) ++ val (core.step s) (.rbyte 3) ++ val (core.step s) (.rbyte 2) ++
      val (core.step s) (.rbyte 1) ++ val (core.step s) (.rbyte 0) : BitVec (8 + 8 + 8 + 8 + 8 + 8 + 8 + 8)) = _
    rw [hk 0, hk 1, hk 2, hk 3, hk 4, hk 5, hk 6, hk 7, show a + BitVec.ofNat 64 (0 : Fin 8).val = a from BitVec.add_zero _]
    rfl
  · exact walk_trapped p1 hr (by rw [hph, hy]; rfl)
      (access_cause hds h.asks.store (by rw [n1, p5]; rfl) hc) hva

/-- **The phase `entry`** checks the entry `e`. -/
theorem entry_cycle {acc : MemAccess} {va e : BitVec 64} {l : Nat} (h : Walking s st acc va l Phase.entry)
    (hl : l ≤ 2) (hu : (view st acc).privMode = PRIV_U ∨ (view st acc).privMode = PRIV_S) (he : val s .pte = e) :
    tx s = [] ∧ Holds s (core.step s) ∧
    (entryFault (view st acc) acc l e = true → Trapped (core.step s) st (trap3 st (pageCause acc) va)) ∧
    (entryFault (view st acc) acc l e = false → Rel (core.step s) st ∧ (core.step s).reg .physical = 1#1 ∧
      (pteIsLeaf e = true → (core.step s).reg .phase = (if acc = .exec then Phase.fetch else Phase.exec) ∧
        (core.step s).reg .pa = leafAddr e va l) ∧
      (pteIsLeaf e = false → ∃ k, l = k + 1 ∧ Walking (core.step s) st acc va k Phase.walk ∧
        ((core.step s).reg .pa).zeroExtend 64 = pteAddr (ptePpn e) (vpnOf va k))) := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := walk_flags h.phase (.inr rfl)
  obtain ⟨hr, hh, ht, hd, hq, hds, hva⟩ := h.stays (.inr rfl)
  obtain ⟨n1, n2⟩ := idle_stays p0 p1
  obtain ⟨f1, f2⟩ := pteFault_eq h.rel ⟨hds, h.asks.store⟩ (accPriv_view h.rel hds p4) hu hl h.level he
  have hph : (core.step s).reg .phase = if val s .pteFault = 1#1 then Phase.trap else if val s .pteLeaf = 1#1 then
      (if s.reg .data = 1#1 then Phase.exec else Phase.fetch) else Phase.walk := by
    change (next .phase).eval s (core.settle s) = _
    simp only [next, Expr.eval, Ref.val, p0, n2, p4, p5]; rfl
  have hpa : (core.step s).reg .pa = (((e.extractLsb' 28 26 ++
        (if val s .pteLeaf &&& (s.reg .level).extractLsb' 1 1 = 1#1 then va.extractLsb' 21 9 else e.extractLsb' 19 9)) ++
        (if val s .pteLeaf &&& ~~~BitVec.ofBool (s.reg .level == 0#2) = 1#1 then va.extractLsb' 12 9 else e.extractLsb' 10 9)) ++
        (if val s .pteLeaf = 1#1 then va.extractLsb' 0 12 else
          ((if (s.reg .level).extractLsb' 1 1 = 1#1 then va.extractLsb' 21 9 else va.extractLsb' 12 9) ++ 0#3 : BitVec 12)) :
        BitVec 56) := by
    rw [← hva, ← he]
    change (if val s .inEntry = 1#1 then _ else _) = _; rw [p5]; rfl
  refine ⟨ht, hh, fun hy => ?_, fun hy => ⟨hr, hq, fun hf => ⟨?_, ?_⟩, fun hf => ?_⟩⟩
  · exact walk_trapped p1 hr (by rw [hph, f1, hy]; rfl) (page_cause hds h.asks.store (by rw [n1, p5]; rfl)) hva
  · rw [hph, f1, hy, f2 hy, hf, h.data]; cases acc <;> rfl
  · rw [hpa, f2 hy, hf, h.level]
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  · have hl0 : l ≠ 0 := by
      rintro rfl
      unfold entryFault at hy; rw [hf] at hy; simp at hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
    have hk : k = 0 ∨ k = 1 := by omega
    refine ⟨k, rfl, ⟨by rw [hph, f1, hy, f2 hy, hf]; rfl, hr, h.asks.next hh, ?_, hd, hq⟩, ?_⟩
    · change (if val s .inEntry = 1#1 then s.reg .level - 1#2 else _) = _
      rw [p5, h.level]; rcases hk with rfl | rfl <;> rfl
    · rw [hpa, f2 hy, hf, h.level]
      rcases hk with rfl | rfl <;> exact next_cat e _

/-! ### The whole walk -/

/-- The processor has the physical address `pa` for its access and is back in the phase that asked for it. -/
structure Arrived (s0 s : State R M) (st : Stage3State) (acc : MemAccess) (pa : BitVec 64) : Prop where
  phase : s.reg .phase = if acc = .exec then Phase.fetch else Phase.exec
  phys  : s.reg .physical = 1#1
  pa    : (s.reg .pa).zeroExtend 64 = pa
  rel   : Rel s st
  holds : Holds s0 s

/-- After `k` cycles without output the processor has the address that the model has, or is at the same exception. In the cycles
    between, it is in the phases of a walk. -/
def Ends (s : State R M) (st : Stage3State) (acc : MemAccess) (va : BitVec 64) (k : Nat) : TransResult → Prop
  | .ok pa => sent k s = [] ∧ Calm k s ∧ Arrived s (core.run k s) st acc pa ∧ ∀ j, 0 < j → j < k → Walks (core.run j s)
  | .pageFault => sent (k + 1) s = [] ∧ Calm (k + 1) s ∧ Trapped (core.run (k + 1) s) st (trap3 st (pageCause acc) va) ∧
      ∀ j, 0 < j → j < k + 1 → Walks (core.run j s)
  | .accessFault => sent (k + 1) s = [] ∧ Calm (k + 1) s ∧ Trapped (core.run (k + 1) s) st (trap3 st (accessCause acc) va) ∧
      ∀ j, 0 < j → j < k + 1 → Walks (core.run j s)
  | .misaligned => False

/-- Cycles in the phases of a walk, in two parts. -/
theorem walks_after {j k : Nat} (h3 : ∀ i, 0 < i → i ≤ j → Walks (core.run i s))
    (h : ∀ i, 0 < i → i < k → Walks (core.run i (core.run j s))) (i : Nat) (h0 : 0 < i) (hi : i < j + k) :
    Walks (core.run i s) := by
  by_cases hj : i ≤ j
  · exact h3 i h0 hj
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hj)
    rw [run_add]; exact h n (by omega) (by omega)

/-- Cycles from a state before a result to the result. -/
theorem Ends.after {acc : MemAccess} {va : BitVec 64} {j k : Nat} (h1 : sent j s = []) (hm : Calm j s) (h2 : Holds s (core.run j s))
    (h3 : ∀ i, 0 < i → i ≤ j → Walks (core.run i s)) {r : TransResult} (h : Ends (core.run j s) st acc va k r) : Ends s st acc va (j + k) r := by
  cases r with
  | ok pa =>
    obtain ⟨a, m, b, w⟩ := h
    refine ⟨by rw [sent_add, h1, a]; rfl, hm.add m, ?_, walks_after h3 w⟩
    rw [run_add]; exact ⟨b.phase, b.phys, b.pa, b.rel, h2.trans b.holds⟩
  | pageFault =>
    obtain ⟨a, m, b, w⟩ := h
    exact ⟨by rw [Nat.add_assoc, sent_add, h1, a]; rfl, hm.add m, by rw [Nat.add_assoc, run_add]; exact b,
      walks_after (k := k + 1) h3 w⟩
  | accessFault =>
    obtain ⟨a, m, b, w⟩ := h
    exact ⟨by rw [Nat.add_assoc, sent_add, h1, a]; rfl, hm.add m, by rw [Nat.add_assoc, run_add]; exact b,
      walks_after (k := k + 1) h3 w⟩
  | misaligned => exact h

/-- Number of cycles that the walk of the model takes here, from the page table of level `l` on. The last cycle before an
    exception does not count. -/
def walkTime (st : Stage3State) (va : BitVec 64) (acc : MemAccess) : Nat → BitVec 44 → Nat
  | 0, table => if entryReadable st (pteAddr table (vpnOf va 0)) then
      (if entryFault st acc 0 (readU64 st.mem (pteAddr table (vpnOf va 0))) then 1 else 2) else 0
  | l + 1, table => if entryReadable st (pteAddr table (vpnOf va (l + 1))) then
      (if entryFault st acc (l + 1) (readU64 st.mem (pteAddr table (vpnOf va (l + 1)))) then 1 else
        if pteIsLeaf (readU64 st.mem (pteAddr table (vpnOf va (l + 1)))) then 2 else
          2 + walkTime st va acc l (ptePpn (readU64 st.mem (pteAddr table (vpnOf va (l + 1)))))) else 0

theorem walkTime_le (st : Stage3State) (va : BitVec 64) (acc : MemAccess) (l : Nat) (table : BitVec 44) :
    walkTime st va acc l table ≤ 2 * l + 2 := by
  induction l generalizing table with
  | zero => unfold walkTime; split <;> try split
            all_goals omega
  | succ l ih =>
    unfold walkTime
    have := ih (ptePpn (readU64 st.mem (pteAddr table (vpnOf va (l + 1)))))
    split <;> try split
    all_goals try split
    all_goals omega

theorem view_mem (acc : MemAccess) : (view st acc).mem = st.mem := by unfold view; split <;> rfl
theorem view_readable (acc : MemAccess) (a : BitVec 64) : entryReadable (view st acc) a = entryReadable st a := by
  unfold view; split <;> rfl

theorem two_quiet (h1 : tx s = []) (h2 : tx (core.step s) = []) : sent 2 s = [] := by simp only [sent, h1, h2]; rfl

theorem no_cycle {P : Nat → Prop} (j : Nat) (h0 : 0 < j) (h1 : j < 1) : P j := absurd h1 (by omega)

theorem one_cycle {P : State R M → Prop} (h : P (core.step s)) (j : Nat) (h0 : 0 < j) (h1 : j < 2) : P (core.run j s) := by
  obtain rfl : j = 1 := by omega
  exact h

/-- **The walk**, from the page table of level `l` on, ends as the walk of the model. -/
theorem walk_ends {acc : MemAccess} {va : BitVec 64} {l : Nat} (hl : l ≤ 2) {table : BitVec 44}
    (hu : (view st acc).privMode = PRIV_U ∨ (view st acc).privMode = PRIV_S) (h : Walking s st acc va l Phase.walk)
    (ha : (s.reg .pa).zeroExtend 64 = pteAddr table (vpnOf va l)) :
    Ends s st acc va (walkTime (view st acc) va acc l table) (walkFrom (view st acc) va acc l table) := by
  induction l generalizing s table with
  | zero =>
    obtain ⟨t1, h1, c1, c2⟩ := walk_cycle h ha (pteAddr_low _ _)
    unfold walkFrom walkTime walkLevel
    rw [view_readable, view_mem]
    cases hy : entryReadable st (pteAddr table (vpnOf va 0))
    · exact ⟨by rw [sent, t1]; rfl, .one (no_store (by rw [h.phase]; decide)), c2 hy, no_cycle⟩
    obtain ⟨w, e⟩ := c1 hy
    obtain ⟨t2, h2, d1, d2⟩ := entry_cycle w hl hu e
    have m2 : Calm 2 s := .two (by rw [h.phase]; decide) (by rw [w.phase]; decide)
    cases hf : entryFault (view st acc) acc 0 (readU64 st.mem (pteAddr table (vpnOf va 0)))
    · obtain ⟨r1, r2, r3, r4⟩ := d2 hf
      cases hx : pteIsLeaf (readU64 st.mem (pteAddr table (vpnOf va 0)))
      · obtain ⟨k, hk, _⟩ := r4 hx; cases hk
      · obtain ⟨q1, q2⟩ := r3 hx
        exact ⟨two_quiet t1 t2, m2, ⟨q1, r2, congrArg _ q2, r1, h1.trans h2⟩, one_cycle (.inr w.phase)⟩
    · exact ⟨two_quiet t1 t2, m2, d1 hf, one_cycle (.inr w.phase)⟩
  | succ l ih =>
    obtain ⟨t1, h1, c1, c2⟩ := walk_cycle h ha (pteAddr_low _ _)
    unfold walkFrom walkTime walkLevel
    rw [view_readable, view_mem]
    cases hy : entryReadable st (pteAddr table (vpnOf va (l + 1)))
    · exact ⟨by rw [sent, t1]; rfl, .one (no_store (by rw [h.phase]; decide)), c2 hy, no_cycle⟩
    obtain ⟨w, e⟩ := c1 hy
    obtain ⟨t2, h2, d1, d2⟩ := entry_cycle w hl hu e
    have m2 : Calm 2 s := .two (by rw [h.phase]; decide) (by rw [w.phase]; decide)
    cases hf : entryFault (view st acc) acc (l + 1) (readU64 st.mem (pteAddr table (vpnOf va (l + 1))))
    · obtain ⟨r1, r2, r3, r4⟩ := d2 hf
      cases hx : pteIsLeaf (readU64 st.mem (pteAddr table (vpnOf va (l + 1))))
      · obtain ⟨k, hk, w2, a2⟩ := r4 hx
        cases hk
        exact Ends.after (j := 2) (two_quiet t1 t2) m2 (h1.trans h2) (fun i i0 i1 => by
          obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
          · exact .inr w.phase
          · exact .inl w2.phase) (ih (by omega) w2 a2)
      · obtain ⟨q1, q2⟩ := r3 hx
        exact ⟨two_quiet t1 t2, m2, ⟨q1, r2, congrArg _ q2, r1, h1.trans h2⟩, one_cycle (.inr w.phase)⟩
    · exact ⟨two_quiet t1 t2, m2, d1 hf, one_cycle (.inr w.phase)⟩

/-! ### The start of a translation -/

theorem phase_fetch (h : s.reg .phase = Phase.fetch) :
    val s .inFetch = 1#1 ∧ val s .inExec = 0#1 ∧ val s .inMem = 0#1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [val_eq] <;> simp only [wire, Expr.eval, Ref.val, h] <;> decide

/-- The unit for multiplication and division rests outside its phase. -/
theorem not_mulDiv (h : s.reg .phase ≠ Phase.mulDiv) : val s .inMulDiv = 0#1 := by
  rw [val_eq]; change BitVec.ofBool (s.reg .phase == Phase.mulDiv) = _; rw [beq_eq_false_iff_ne.mpr h]; rfl

theorem not_late (h1 : val s .inMem = 0#1) (h2 : s.reg .phase ≠ Phase.mulDiv) : val s .late = 0#1 := by
  rw [late_eq, h1, not_mulDiv h2, BitVec.zero_and]; rfl

theorem no_trap_phase (h : s.reg .phase ≠ Phase.trap) : val s .inTrap = 0#1 := by
  rw [inTrap_eq, beq_eq_false_iff_ne.mpr h]; rfl

/-- The model with the counters of one more step. -/
abbrev counted (st : Stage3State) : Stage3State := { st with mcycle := st.mcycle + 1 }

theorem count_one (n : Nat) (x : BitVec 64) : BitVec.ofNat 64 n + x + 1#64 = BitVec.ofNat 64 (n + 1) + x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A cycle in the phase `fetch` changes nothing that a program can see. The first one counts the instruction. -/
theorem fetch_rel (h : s.reg .phase = Phase.fetch) (hr : Rel s st) :
    (s.reg .physical = 0#1 → Rel (core.step s) (counted st)) ∧ (s.reg .physical = 1#1 → Rel (core.step s) st) ∧
    Holds s (core.step s) ∧ tx s = [] := by
  obtain ⟨p1, p2, p3⟩ := phase_fetch h
  have pt := no_trap_phase (s := s) (by rw [h]; decide)
  obtain ⟨i1, i2, i3, i4⟩ := idle p2 (not_late p3 (by rw [h]; decide)) pt
  refine ⟨fun hq => ⟨i4.trans hr.pc, fun r h0 => ?_, fun a ha => ?_, fun c => ?_, ?_⟩, fun hq => ?_, ?_, i3⟩
  · simp only [step_regs, i2, hr.regs r h0]; rfl
  · rw [step_ram_same i1, hr.ram a ha]
  · change (if val s .begins = 1#1 then (next.counted c).eval s (core.settle s) else _) = _
    rw [begins_eq, p1, hq]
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
  · have q : Quiet s := by
      refine ⟨?_, pt, ?_, ?_⟩
      · rw [begins_eq, hq, p1]; rfl
      · rw [csrWe_eq, p2, BitVec.zero_and, BitVec.zero_and]
      · rw [p2, BitVec.zero_and]
    exact (data_same hr.data q i1 i2).rel (i4.trans hr.pc)
  · exact holds (by rw [h]; decide) (by rw [val_eq]; change val s .inExec &&& _ = _; rw [p2, BitVec.zero_and])
      (not_mulDiv (by rw [h]; decide)) i4

theorem canonical_eq :
    (oneOf (.bits (wi .vaddr) 38 26) [0#26, ~~~0#26] : E 1).eval s (core.settle s) =
      BitVec.ofBool ((val s .vaddr).extractLsb' 38 26 == 0#26 || (val s .vaddr).extractLsb' 38 26 == ~~~0#26) := by
  rw [← BitVec.ofBool_or_ofBool]; rfl

theorem isCanonical_bits (va : BitVec 64) :
    isCanonicalSv39 va = (va.extractLsb' 38 26 == 0#26 || va.extractLsb' 38 26 == ~~~0#26) := by
  have hb : va.getLsbD 38 = decide (va.toNat / 2 ^ 38 % 2 = 1) := by rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  unfold isCanonicalSv39
  rw [Bool.eq_iff_iff, hb, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, toNat_part,
    show (0#26).toNat = 0 from rfl, show (~~~0#26).toNat = 67108863 from rfl]
  have := va.isLt
  by_cases h : va.toNat / 2 ^ 38 % 2 = 1
  · rw [decide_eq_true h]
    simp only [↓reduceIte, beq_iff_eq]
    rw [← BitVec.toNat_inj, toNat_part, show (0x1FFFFFF#25).toNat = 33554431 from rfl]; omega
  · rw [decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rw [← BitVec.toNat_inj, toNat_part, show (0#25).toNat = 0 from rfl]; omega

theorem startWalk_eq {va : BitVec 64} (hv : val s .vaddr = va) :
    val s .startWalk = val s .needWalk &&& BitVec.ofBool (isCanonicalSv39 va) := by
  rw [val_eq, isCanonical_bits, ← hv, ← canonical_eq (s := s)]; rfl

theorem mode_bit {satp : BitVec 64} (h : satpMode satp = SATP_MODE_BARE ∨ satpMode satp = SATP_MODE_SV39) :
    satp.extractLsb' 63 1 = BitVec.ofBool (!(satpMode satp == SATP_MODE_BARE)) := by
  have hx : satp.extractLsb' 63 1 = (satpMode satp).extractLsb' 3 1 := by
    rw [← BitVec.toNat_inj, toNat_part, toNat_part, satpMode, toNat_part]; omega
  rw [hx]; rcases h with h | h <;> rw [h] <;> decide

/-- The processor asks for a translation if the model has one. -/
theorem needWalk_view (hr : Rel s st) (hl : satpMode st.satp = SATP_MODE_BARE ∨ satpMode st.satp = SATP_MODE_SV39)
    {acc : MemAccess} (hd : val s .dataSide = BitVec.ofBool (acc != .exec)) (hw : val s .inWalk = 0#1)
    (ha : val s .inFetch ||| (val s .inExec &&& (val s .isLoad ||| val s .isStore)) = 1#1) (hq : s.reg .physical = 0#1) :
    val s .needWalk = BitVec.ofBool (!isDirect (view st acc)) := by
  have hs : (view st acc).satp = st.satp := by unfold view; split <;> rfl
  rw [needWalk_eq, ha, hq, hr.csr, accPriv_view hr hd hw, isDirect, hs]
  change _ &&& st.satp.extractLsb' 63 1 &&& _ = _
  rw [mode_bit hl]
  generalize (satpMode st.satp == SATP_MODE_BARE) = x; generalize ((view st acc).privMode == PRIV_M) = y
  revert x y; decide

private theorem closed (x y : BitVec 1) : x &&& ~~~(y ||| 1#1) = 0#1 := by revert x y; decide

/-- Until the address is translated the access is not made. -/
theorem waits (hn : val s .needWalk = 1#1) : val s .permitted = 0#1 := by
  rw [val_eq]; change _ &&& ~~~(val s .crosses ||| val s .needWalk) = _; rw [hn]; exact closed _ _

/-- The first cycle of a walk, if the address is canonical. -/
theorem start_cycle {st' : Stage3State} {acc : MemAccess} {va : BitVec 64} (hr : Rel s st) (hr' : Rel (core.step s) st')
    (hh : Holds s (core.step s)) (ha : Asks s acc va) (hd : val s .dataSide = BitVec.ofBool (acc != .exec))
    (hw : val s .inWalk = 0#1 ∧ val s .inEntry = 0#1) (hn : val s .needWalk = 1#1) (hc : isCanonicalSv39 va = true) :
    Walking (core.step s) st' acc va 2 Phase.walk ∧
      ((core.step s).reg .pa).zeroExtend 64 = pteAddr (satpPpn st.satp) (vpnOf va 2) := by
  have hv := ha.vaddr hd
  have hs : val s .startWalk = 1#1 := by rw [startWalk_eq hv, hn, hc]; rfl
  refine ⟨⟨?_, hr', ha.next hh, ?_, hd, ?_⟩, ?_⟩
  · change (if val s .startWalk = 1#1 then Phase.walk else _) = _; rw [hs]; rfl
  · change (if val s .inEntry = 1#1 then _ else if val s .inWalk = 1#1 then _ else 2#2) = _; rw [hw.1, hw.2]; rfl
  · change val s .startWalk ||| val s .inWalk ||| val s .inEntry = _; rw [hs, hw.1, hw.2]; rfl
  · rw [← pteAddr_cat, ← hv]
    change ((if val s .inEntry = 1#1 then _ else
      ((s.reg (.csr .satp)).extractLsb' 0 44 ++ (val s .vaddr).extractLsb' 30 9 ++ 0#3 : BitVec (44 + 9 + 3))) : BitVec 56).zeroExtend 64 = _
    rw [hw.2, hr.csr]; rfl

/-- Number of cycles between the first cycle of an access and the one that has its physical address, or that ends in an
    exception. -/
def transTime (st : Stage3State) (va : BitVec 64) (acc : MemAccess) : Nat :=
  if isDirect st then 0 else if !isCanonicalSv39 va then 0 else 1 + walkTime st va acc 2 (satpPpn st.satp)

theorem transTime_le (st : Stage3State) (va : BitVec 64) (acc : MemAccess) : transTime st va acc ≤ 7 := by
  have := walkTime_le st va acc 2 (satpPpn st.satp)
  unfold transTime; split <;> try split
  all_goals omega

theorem walking_mode {st : Stage3State} {acc : MemAccess} (hl : CsrLegal st) (h : isDirect (view st acc) = false) :
    (view st acc).privMode = PRIV_U ∨ (view st acc).privMode = PRIV_S := by
  have h2 : (view st acc).privMode ≠ 2#2 := by
    unfold view; split
    · exact hl.priv
    · change effectivePriv st.privMode st.mstatus ≠ 2#2
      unfold effectivePriv; split
      · exact hl.mpp
      · exact hl.priv
  have h3 : (view st acc).privMode ≠ PRIV_M := by
    intro e; rw [isDirect, e] at h; simp at h
  revert h2 h3
  generalize (view st acc).privMode = p; revert p; decide

/-- **The address of an instruction** is translated as in the model. -/
theorem fetch_translates (h : s.reg .phase = Phase.fetch) (hq : s.reg .physical = 0#1) (hr : Rel s st) (hl : CsrLegal st)
    (hd : isDirect st = false) : Ends s (counted st) .exec st.pc (transTime (counted st) st.pc .exec)
      (place (counted st) st.pc .exec) := by
  obtain ⟨p1, p2, p3⟩ := phase_fetch h
  have hw := not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)
  obtain ⟨r1, _, hh, t⟩ := fetch_rel h hr
  have hds : val s .dataSide = BitVec.ofBool (MemAccess.exec != .exec) := by rw [dataSide_eq, p2, hw.1, hw.2, BitVec.or_zero, BitVec.zero_and]; rfl
  have ha : Asks s .exec st.pc := ⟨fun x => absurd rfl x, hr.pc⟩
  have hn : val s .needWalk = 1#1 := by
    rw [needWalk_view hr hl.satp hds hw.1 (by rw [p1]; exact one_or _) hq]
    change BitVec.ofBool (!isDirect st) = _; rw [hd]; rfl
  have hv := ha.vaddr hds
  have hd' : isDirect (counted st) = false := hd
  unfold place transTime
  simp only [hd', Bool.false_eq_true, ↓reduceIte]
  cases hc : isCanonicalSv39 st.pc
  · refine ⟨by rw [sent, t]; rfl, .one (no_store (by rw [h]; decide)), walk_trapped p2 (r1 hq) ?_ (page_cause hds ha.store (by rw [hn]; exact one_or _)) hv, no_cycle⟩
    change (if val s .startWalk = 1#1 then _ else if val s .inFetch = 1#1 then
      (if val s .permitted &&& val s .inRam = 1#1 then _ else _) else _) = _
    rw [startWalk_eq hv, hc, p1, waits hn, BitVec.zero_and, show BitVec.ofBool false = 0#1 from rfl, BitVec.and_zero]; rfl
  · obtain ⟨w, a⟩ := start_cycle hr (r1 hq) hh ha hds hw hn hc
    exact Ends.after (j := 1) (by rw [sent, t]; rfl) (.one (no_store (by rw [h]; decide))) hh (fun i i0 i1 => one_cycle (.inl w.phase) i i0 (by omega)) (walk_ends (Nat.le_refl 2) (walking_mode (acc := .exec) hl hd) w a)

/-- An access that is refused sends nothing. -/
theorem refused_tx (h : s.reg .phase = Phase.exec) (hz : val s .permitted = 0#1) : tx s = [] := by
  have : val s .uartValid = 0#1 := by
    rw [uartValid_eq h, storeUart_eq, hz, BitVec.zero_and, BitVec.and_zero, BitVec.zero_and]
  rw [tx, this]; rfl

theorem two_parts (x : BitVec 64) : (x.extractLsb' 12 52 ++ x.extractLsb' 0 12 : BitVec 64) = x := by
  have := x.isLt
  rw [← BitVec.toNat_inj]
  change ((x.extractLsb' 12 52 ++ x.extractLsb' 0 12 : BitVec (52 + 12))).toNat = _
  rw [toNat_cat, toNat_part, toNat_part]; omega

/-- The groups of instructions with an access to data. -/
def IsAccess (k : Kind) (acc : MemAccess) : Prop := k = .load ∧ acc = .read ∨ k = .store ∧ acc = .write

/-- **The address of a load or store** is translated as in the model. -/
theorem data_translates (h : s.reg .phase = Phase.exec) (hq : s.reg .physical = 0#1) (hr : Rel s st) (hl : CsrLegal st)
    {k : Kind} (f : Flags s k) {acc : MemAccess} (hk : IsAccess k acc) {va : BitVec 64}
    (hva : s.reg .a + (if val s .isStore = 1#1 then val s .immSx else val s .immIx) = va)
    (hd : isDirect st.dataView = false) : Ends s st acc va (transTime st.dataView va acc) (place st.dataView va acc) := by
  obtain ⟨p1, p2, p3⟩ := phase_exec h
  have hw := not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)
  have hne : acc ≠ .exec := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hvw : view st acc = st.dataView := by unfold view; rw [ite_eq_right hne]
  have hds : val s .dataSide = BitVec.ofBool (acc != .exec) := by
    rw [dataSide_exec h]; rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have ha : Asks s acc va := by
    refine ⟨fun _ => ?_, by rw [ite_eq_right hne]; exact hva⟩
    rw [f.store]; rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hn : val s .needWalk = 1#1 := by
    rw [needWalk_view hr hl.satp hds hw.1 (by rw [p1, p2, f.load, f.store]; rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl) hq, hvw, hd]
    rfl
  have hv := ha.vaddr hds
  have hk' : k = .load ∨ k = .store := by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hz := waits hn
  have hz' : val s .permitted &&& val s .inRam = 0#1 := by rw [hz, BitVec.zero_and]
  have haddr : val s .addr = va := by
    rw [val_eq]; change (if s.reg .physical = 1#1 then _ else val s .vaddr) = _; rw [hq, hv]; rfl
  have hst : val s .store = 0#1 := by rw [store_eq h, hz', BitVec.and_zero]
  unfold place transTime
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  cases hc : isCanonicalSv39 va
  · have hs : val s .startWalk = 0#1 := by rw [startWalk_eq hv, hc]; exact BitVec.and_zero
    have hx := access_trapped h hs hr f hk' rfl (p := false) hz rfl
      (page_cause hds ha.store (by rw [hn]; exact one_or _))
    have hfv : val s .faultVa = va := by
      rw [val_eq]
      change ((if s.reg .physical = 1#1 then (val s .vaddr).extractLsb' 12 52 else (val s .faultAddr).extractLsb' 12 52) ++
        (val s .faultAddr).extractLsb' 0 12 : BitVec 64) = _
      rw [hq, faultAddr_view, hn, haddr, show val s .crosses ||| 1#1 = 1#1 from by generalize val s .crosses = x; revert x; decide,
        one_or, one_or, one_or]
      exact two_parts va
    rw [hfv] at hx
    exact ⟨by rw [sent, refused_tx h hz]; rfl, .one hst, hx, no_cycle⟩
  · have ht : val s .trap = 1#1 := by
      rw [trap_eq, memFault_eq, hz, show val s .isLoad ||| val s .isStore = 1#1 from by
        rw [f.load, f.store]; rcases hk' with rfl | rfl <;> rfl]
      generalize val s .illegal ||| val s .isEcall ||| val s .isEbreak ||| val s .misaligned = x
      generalize val s .inRam ||| _ = y; revert x y; decide
    have hen : val s .writeRd = 0#1 := by
      rw [val_eq]
      change _ &&& (val s .late ||| (val s .inExec &&& ~~~val s .trap &&& _)) = _
      rw [(exec_not_late h).2, ht]
      generalize (_ : BitVec 1) = x
      simp
    have hpc := exec_pc_stay h (.inl ht)
    have hr' := (data_same hr.data (f.quiet h (by rcases hk' with rfl | rfl <;> decide)) hst hen).rel (hpc.trans hr.pc)
    have hh := holds (s := s) (by rw [h]; decide) (start0 h f (by rcases hk' with rfl | rfl <;> decide))
      (not_mulDiv (by rw [h]; decide)) hpc
    obtain ⟨w, a⟩ := start_cycle hr hr' hh ha hds hw hn hc
    have hm := walking_mode (st := st) (acc := acc) hl (by rw [hvw]; exact hd)
    have hx := walk_ends (Nat.le_refl 2) hm w a
    rw [hvw] at hx
    exact Ends.after (j := 1) (by rw [sent, refused_tx h hz]; rfl) (.one hst) hh
      (fun i i0 i1 => one_cycle (.inl w.phase) i i0 (by omega)) hx

end PhysProofSoC.Core64
