import PhysProofSoC.Core64Csr
import PhysProofSoC.Core64Unit

/-!
# PhysProofSoC.Core64Pmp — memory protection in the circuit

The wire `permitted` says whether the PMP entries of the model allow the access of this cycle, and `faultAddr` is the value
that the model writes to `mtval` if they do not.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {s : State R M} {st : Stage3State}

/-! ### One entry and one word -/

theorem pmpAt_eq (k : Fin 3) : val s (.pmpAt k) = unitAt (val s .addr) k.val := val_eq s _

/-- `pmpaddr i`. -/
abbrev addrOf (st : Stage3State) (i : Fin 8) : BitVec 64 := csrOf st (.pmpaddr i)

/-- Lower end of a range: the address of the entry before. -/
def prevOf (st : Stage3State) (i : Fin 8) : BitVec 64 := if i.val = 0 then 0#64 else addrOf st (i - 1)

abbrev cfgOf (st : Stage3State) (i : Fin 8) : BitVec 8 := st.pmpcfg0.extractLsb' (8 * i.val) 8

theorem cfg_bit (x : BitVec 64) (i : Fin 8) {b : Nat} (hb : b < 8) :
    x.extractLsb' (8 * i.val + b) 1 = (x.extractLsb' (8 * i.val) 8).extractLsb' b 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : b + j < 8 := by omega
  simp only [BitVec.getLsbD_extractLsb', this, decide_true, Bool.true_and, Nat.add_assoc]

theorem not_lt_le (a b : BitVec 64) : (!BitVec.ult a b) = decide (b ≤ a) := by
  rw [Bool.eq_iff_iff]; simp [BitVec.ult, BitVec.le_def]

theorem pmpBelow_eq (hr : Rel s st) (k : Fin 3) (i : Fin 8) :
    val s (.pmpBelow k i) = BitVec.ofBool (BitVec.ult (unitAt (val s .addr) k.val) (addrOf st i <<< 2)) := by
  rw [val_eq]
  change BitVec.ofBool (BitVec.ult (val s (.pmpAt k)) (val s (.pmpTop i))) = _
  rw [pmpAt_eq, val_eq s (.pmpTop i)]
  change BitVec.ofBool (BitVec.ult _ (s.reg (.csr (.pmpaddr i)) <<< 2)) = _
  rw [hr.csr]

theorem pmpMatch_eq (hr : Rel s st) (k : Fin 3) (i : Fin 8) : val s (.pmpMatch k i) =
    BitVec.ofBool (pmpEntryMatch (cfgOf st i) (prevOf st i) (addrOf st i) (unitAt (val s .addr) k.val)) := by
  have hc : s.reg (.csr .pmpcfg0) = st.pmpcfg0 := hr.csr .pmpcfg0
  have hlow : (if i.val = 0 then Expr.lit 1#1 else Expr.not (W.pmpBelow k (i - 1)) : E 1).eval s (core.settle s) =
      BitVec.ofBool (decide (prevOf st i <<< 2 ≤ unitAt (val s .addr) k.val)) := by
    unfold prevOf
    split
    · have : (0#64 <<< 2 ≤ unitAt (val s .addr) k.val) := by simp [BitVec.le_def]
      rw [decide_eq_true this]; rfl
    · change ~~~val s (.pmpBelow k (i - 1)) = _
      rw [pmpBelow_eq hr, not_bool, not_lt_le]
  rw [val_eq]
  change (if (s.reg (.csr .pmpcfg0)).extractLsb' (8 * i.val + 4) 1 = 1#1 then
      ((s.reg (.csr .pmpcfg0)).extractLsb' (8 * i.val + 3) 1 &&&
        BitVec.ofBool (s.reg (.csr (.pmpaddr i)) &&& 0x001FFFFFFFFFFFFF#64 == 0x001FFFFFFFFFFFFF#64)) |||
      BitVec.ofBool ((val s (.pmpAt k) ^^^ val s (.pmpTop i)) &&& val s (.pmpKeep i) == 0#64)
    else (s.reg (.csr .pmpcfg0)).extractLsb' (8 * i.val + 3) 1 &&&
      (if i.val = 0 then Expr.lit 1#1 else Expr.not (W.pmpBelow k (i - 1)) : E 1).eval s (core.settle s) &&&
      val s (.pmpBelow k i)) = _
  rw [hlow, pmpBelow_eq hr, pmpAt_eq, val_eq s (.pmpTop i), val_eq s (.pmpKeep i)]
  change (if (s.reg (.csr .pmpcfg0)).extractLsb' (8 * i.val + 4) 1 = 1#1 then
      ((s.reg (.csr .pmpcfg0)).extractLsb' (8 * i.val + 3) 1 &&&
        BitVec.ofBool (s.reg (.csr (.pmpaddr i)) &&& 0x001FFFFFFFFFFFFF#64 == 0x001FFFFFFFFFFFFF#64)) |||
      BitVec.ofBool ((unitAt (val s .addr) k.val ^^^ s.reg (.csr (.pmpaddr i)) <<< 2) &&&
        ~~~(if (s.reg (.csr .pmpcfg0)).extractLsb' (8 * i.val + 3) 1 = 1#1 then
          ((s.reg (.csr (.pmpaddr i)) ^^^ (s.reg (.csr (.pmpaddr i)) + 1#64)) <<< 2) ||| 3#64 else 3#64) == 0#64)
    else _) = _
  rw [hr.csr (.pmpaddr i), hc, cfg_bit _ i (by decide), cfg_bit _ i (by decide)]
  change _ = BitVec.ofBool (pmpEntryMatch (st.pmpcfg0.extractLsb' (8 * i.val) 8) _ _ _)
  generalize st.pmpcfg0.extractLsb' (8 * i.val) 8 = cfg
  have hmode : ((cfg >>> 3) &&& 3#8 = 0#8 ∧ cfg.extractLsb' 4 1 = 0#1 ∧ cfg.extractLsb' 3 1 = 0#1) ∨
      ((cfg >>> 3) &&& 3#8 = 1#8 ∧ cfg.extractLsb' 4 1 = 0#1 ∧ cfg.extractLsb' 3 1 = 1#1) ∨
      ((cfg >>> 3) &&& 3#8 = 2#8 ∧ cfg.extractLsb' 4 1 = 1#1 ∧ cfg.extractLsb' 3 1 = 0#1) ∨
      ((cfg >>> 3) &&& 3#8 = 3#8 ∧ cfg.extractLsb' 4 1 = 1#1 ∧ cfg.extractLsb' 3 1 = 1#1) := by
    revert cfg; decide
  have o (a b : Bool) : 1#1 &&& BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool (a && b) := by
    cases a <;> cases b <;> decide
  unfold pmpEntryMatch; dsimp only
  rcases hmode with ⟨h, h4, h3⟩ | ⟨h, h4, h3⟩ | ⟨h, h4, h3⟩ | ⟨h, h4, h3⟩ <;> rw [h, h4, h3]
  · simp
  · exact (ite_eq_right (by decide)).trans (o _ _)
  · simp
  · unfold napotMatch; dsimp only
    cases addrOf st i &&& 0x001FFFFFFFFFFFFF#64 == 0x001FFFFFFFFFFFFF#64
    · simp
    · simp only [↓reduceIte]; exact one_or _

/-! ### One word -/

theorem first_eval {w : Nat} (hr : Rel s st) (k : Fin 3) (f : Fin 8 → E w) (none : E w) {a : BitVec 64}
    (ha : unitAt (val s .addr) k.val = a) : (wire.first k f none).eval s (core.settle s) =
      if pmpEntryMatch (cfgOf st 0) 0#64 st.pmpaddr0 a then (f 0).eval s (core.settle s)
      else if pmpEntryMatch (cfgOf st 1) st.pmpaddr0 st.pmpaddr1 a then (f 1).eval s (core.settle s)
      else if pmpEntryMatch (cfgOf st 2) st.pmpaddr1 st.pmpaddr2 a then (f 2).eval s (core.settle s)
      else if pmpEntryMatch (cfgOf st 3) st.pmpaddr2 st.pmpaddr3 a then (f 3).eval s (core.settle s)
      else if pmpEntryMatch (cfgOf st 4) st.pmpaddr3 st.pmpaddr4 a then (f 4).eval s (core.settle s)
      else if pmpEntryMatch (cfgOf st 5) st.pmpaddr4 st.pmpaddr5 a then (f 5).eval s (core.settle s)
      else if pmpEntryMatch (cfgOf st 6) st.pmpaddr5 st.pmpaddr6 a then (f 6).eval s (core.settle s)
      else if pmpEntryMatch (cfgOf st 7) st.pmpaddr6 st.pmpaddr7 a then (f 7).eval s (core.settle s)
      else none.eval s (core.settle s) := by
  subst ha
  have m (i : Fin 8) := pmpMatch_eq hr k i
  change (if val s (.pmpMatch k 0) = 1#1 then _ else if val s (.pmpMatch k 1) = 1#1 then _ else
    if val s (.pmpMatch k 2) = 1#1 then _ else if val s (.pmpMatch k 3) = 1#1 then _ else
    if val s (.pmpMatch k 4) = 1#1 then _ else if val s (.pmpMatch k 5) = 1#1 then _ else
    if val s (.pmpMatch k 6) = 1#1 then _ else if val s (.pmpMatch k 7) = 1#1 then _ else _) = _
  simp only [m, ofBool_ite]; rfl

/-- The number of the first entry that matches, 8 if there is none. -/
def firstNo (st : Stage3State) (a : BitVec 64) : Option Nat :=
  pmpFirstMatch8 st.pmpcfg0 st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3 st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 st.pmpaddr7 a

def code : Option Nat → BitVec 4
  | some n => BitVec.ofNat 4 n
  | none => 8#4

theorem pmpFirst_eq (hr : Rel s st) (k : Fin 3) :
    val s (.pmpFirst k) = code (firstNo st (unitAt (val s .addr) k.val)) := by
  rw [val_eq]
  refine (first_eval hr k (fun i => .lit (BitVec.ofNat 4 i.val)) (.lit 8#4) rfl).trans ?_
  unfold firstNo pmpFirstMatch8
  simp only [apply_ite code]; rfl

theorem firstNo_small (st : Stage3State) (a : BitVec 64) : ∀ n, firstNo st a = some n → n < 8 := by
  unfold firstNo pmpFirstMatch8
  repeat' split
  all_goals intro n h; cases h <;> decide

theorem code_inj {x y : Option Nat} (hx : ∀ n, x = some n → n < 8) (hy : ∀ n, y = some n → n < 8) :
    (code x == code y) = (x == y) := by
  have h : ∀ n, n < 8 → ∀ m, m < 8 → (BitVec.ofNat 4 n == BitVec.ofNat 4 m) = (n == m) ∧
      (BitVec.ofNat 4 n == 8#4) = false ∧ (8#4 == BitVec.ofNat 4 n) = false := by decide
  cases x with
  | none => cases y with
    | none => rfl
    | some m => exact (h m (hy m rfl) 0 (by decide)).2.2
  | some n => cases y with
    | none => exact (h n (hx n rfl) 0 (by decide)).2.1
    | some m => exact (h n (hx n rfl) m (hy m rfl)).1

theorem pmpAllow8_view (p : BitVec 2) (a : BitVec 64) (m : BitVec 8) : pmpAllow8 st p a m =
    if pmpEntryMatch (cfgOf st 0) 0#64 st.pmpaddr0 a then pmpCheckCfg p (cfgOf st 0) m
    else if pmpEntryMatch (cfgOf st 1) st.pmpaddr0 st.pmpaddr1 a then pmpCheckCfg p (cfgOf st 1) m
    else if pmpEntryMatch (cfgOf st 2) st.pmpaddr1 st.pmpaddr2 a then pmpCheckCfg p (cfgOf st 2) m
    else if pmpEntryMatch (cfgOf st 3) st.pmpaddr2 st.pmpaddr3 a then pmpCheckCfg p (cfgOf st 3) m
    else if pmpEntryMatch (cfgOf st 4) st.pmpaddr3 st.pmpaddr4 a then pmpCheckCfg p (cfgOf st 4) m
    else if pmpEntryMatch (cfgOf st 5) st.pmpaddr4 st.pmpaddr5 a then pmpCheckCfg p (cfgOf st 5) m
    else if pmpEntryMatch (cfgOf st 6) st.pmpaddr5 st.pmpaddr6 a then pmpCheckCfg p (cfgOf st 6) m
    else if pmpEntryMatch (cfgOf st 7) st.pmpaddr6 st.pmpaddr7 a then pmpCheckCfg p (cfgOf st 7) m
    else p == PRIV_M := rfl

/-- The bit that the access needs. -/
structure Wants (s : State R M) (p : BitVec 2) (m : BitVec 8) : Prop where
  priv : val s .accPriv = p
  mask : ∀ c : BitVec 8, (if val s .inFetch = 1#1 then c.extractLsb' 2 1 else
    if val s .inExec &&& val s .isStore = 1#1 then c.extractLsb' 1 1 else c.extractLsb' 0 1) = BitVec.ofBool (c &&& m == m)

theorem pmpOk_eq (hr : Rel s st) {p : BitVec 2} {m : BitVec 8} (hw : Wants s p m) (k : Fin 3) :
    val s (.pmpOk k) = BitVec.ofBool (pmpAllow8 st p (unitAt (val s .addr) k.val) m) := by
  have hf := (val_eq s (.pmpFirst k)).trans
    (first_eval hr k (fun i => .lit (BitVec.ofNat 4 i.val)) (.lit 8#4) rfl)
  have hc := (val_eq s (.pmpCfg k)).trans
    (first_eval hr k (fun i => .bits (re (.csr .pmpcfg0)) (8 * i.val) 8) (.lit 0#8) rfl)
  have hm := hw.mask (val s (.pmpCfg k))
  rw [val_eq]
  change (if BitVec.ofBool (val s (.pmpFirst k) == 8#4) = 1#1 then BitVec.ofBool (val s .accPriv == PRIV_M) else
    (BitVec.ofBool (val s .accPriv == PRIV_M) &&& BitVec.ofBool (val s (.pmpCfg k) &&& PMP_L == 0#8)) |||
      (if val s .inFetch = 1#1 then (val s (.pmpCfg k)).extractLsb' 2 1 else
        if val s .inExec &&& val s .isStore = 1#1 then (val s (.pmpCfg k)).extractLsb' 1 1 else
        (val s (.pmpCfg k)).extractLsb' 0 1)) = _
  rw [hm, hw.priv, BitVec.ofBool_and_ofBool, BitVec.ofBool_or_ofBool, hf, hc]
  have hcfg (i : Fin 8) : (Expr.bits (re (.csr .pmpcfg0)) (8 * i.val) 8 : E 8).eval s (core.settle s) = cfgOf st i := by
    change (s.reg (.csr .pmpcfg0)).extractLsb' _ 8 = _; rw [hr.csr]; rfl
  simp only [hcfg]
  have check (c : BitVec 8) : (p == PRIV_M && c &&& PMP_L == 0#8 || c &&& m == m) = pmpCheckCfg p c m := by
    unfold pmpCheckCfg; cases (p == PRIV_M && c &&& PMP_L == 0#8) <;> rfl
  rw [pmpAllow8_view]
  generalize pmpEntryMatch (cfgOf st 0) _ _ _ = c0; generalize pmpEntryMatch (cfgOf st 1) _ _ _ = c1
  generalize pmpEntryMatch (cfgOf st 2) _ _ _ = c2; generalize pmpEntryMatch (cfgOf st 3) _ _ _ = c3
  generalize pmpEntryMatch (cfgOf st 4) _ _ _ = c4; generalize pmpEntryMatch (cfgOf st 5) _ _ _ = c5
  generalize pmpEntryMatch (cfgOf st 6) _ _ _ = c6; generalize pmpEntryMatch (cfgOf st 7) _ _ _ = c7
  cases c0; case true => exact congrArg BitVec.ofBool (check _)
  cases c1; case true => exact congrArg BitVec.ofBool (check _)
  cases c2; case true => exact congrArg BitVec.ofBool (check _)
  cases c3; case true => exact congrArg BitVec.ofBool (check _)
  cases c4; case true => exact congrArg BitVec.ofBool (check _)
  cases c5; case true => exact congrArg BitVec.ofBool (check _)
  cases c6; case true => exact congrArg BitVec.ofBool (check _)
  cases c7; case true => exact congrArg BitVec.ofBool (check _)
  rfl

/-! ### An access -/

theorem span_second (x : BitVec 2) (n : BitVec 3) :
    (n.zeroExtend 4 + (0#2 ++ x)).extractLsb' 2 1 ||| (n.zeroExtend 4 + (0#2 ++ x)).extractLsb' 3 1 =
      BitVec.ofBool (!decide (x.toNat + n.toNat < 4)) := by revert x n; decide

theorem span_third (x : BitVec 2) (n : BitVec 3) :
    (n.zeroExtend 4 + (0#2 ++ x)).extractLsb' 3 1 = BitVec.ofBool (!decide (x.toNat + n.toNat < 8)) := by
  revert x n; decide

theorem low_bits (a : BitVec 64) : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by
  rw [toNat_part]; omega

theorem second_eq {a : BitVec 64} {n : BitVec 3} (ha : val s .addr = a) (hn : val s .size = n) :
    wire.second.eval s (core.settle s) = BitVec.ofBool (!decide (a.toNat % 4 + n.toNat < 4)) := by
  change (val s .pmpSpan).extractLsb' 2 1 ||| (val s .pmpSpan).extractLsb' 3 1 = _
  rw [val_eq s .pmpSpan]
  change (((val s .size).zeroExtend 4 + (0#2 ++ (val s .addr).extractLsb' 0 2)).extractLsb' 2 1 |||
    ((val s .size).zeroExtend 4 + (0#2 ++ (val s .addr).extractLsb' 0 2)).extractLsb' 3 1) = _
  rw [ha, hn, span_second, low_bits]

theorem third_eq {a : BitVec 64} {n : BitVec 3} (ha : val s .addr = a) (hn : val s .size = n) :
    wire.third.eval s (core.settle s) = BitVec.ofBool (!decide (a.toNat % 4 + n.toNat < 8)) := by
  change (val s .pmpSpan).extractLsb' 3 1 = _
  rw [val_eq s .pmpSpan]
  change ((val s .size).zeroExtend 4 + (0#2 ++ (val s .addr).extractLsb' 0 2)).extractLsb' 3 1 = _
  rw [ha, hn, span_third, low_bits]

theorem and_low (a : BitVec 64) (n : BitVec 3) : (a &&& BitVec.ofNat 64 n.toNat == 0#64) = (a.extractLsb' 0 3 &&& n == 0#3) := by
  have h : a &&& BitVec.ofNat 64 n.toNat = (a.extractLsb' 0 3 &&& n).zeroExtend 64 := by
    rw [ofNat_size]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi,
      decide_true, Bool.true_and, Nat.zero_add]
    by_cases h3 : i < 3
    · simp only [h3, decide_true, Bool.true_and]
    · rw [BitVec.getLsbD_of_ge n i (by omega)]; simp
  rw [h, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  generalize a.extractLsb' 0 3 &&& n = x
  revert x; decide

theorem aligned_eq {a : BitVec 64} {n : BitVec 3} (ha : val s .addr = a) (hn : val s .size = n) :
    val s .aligned = BitVec.ofBool (a &&& BitVec.ofNat 64 n.toNat == 0#64) := by
  rw [val_eq, and_low]
  change BitVec.ofBool ((val s .addr).extractLsb' 0 3 &&& val s .size == 0#3) = _
  rw [ha, hn]

theorem firstNo_unit (a : BitVec 64) : firstNo st a = firstNo st (unitAt a 0) := by
  unfold firstNo pmpFirstMatch8
  simp only [← pmpEntryMatch_unit]

/-- The two halves of an aligned doubleword are the first two words. -/
theorem splits_units (a : BitVec 64) : pmpSplitsDword8 st a =
    (a &&& BitVec.ofNat 64 7 == 0#64 && !(firstNo st (unitAt a 0) == firstNo st (unitAt a 1))) := by
  change (a &&& 7#64 == 0#64 && firstNo st a != firstNo st (a + 4#64)) = _
  cases h : a &&& 7#64 == 0#64
  · rfl
  · have h4 : a.toNat % 4 = 0 := by
      have : (a &&& 7#64).toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
      rw [BitVec.toNat_and, show (7#64).toNat = 7 from rfl, PhysProofISA.Bits.and_seven] at this
      omega
    have h1 : a + 4#64 = unitAt a 1 := unit_start a (i := 4) (j := 1) (by decide) (by rw [h4])
    rw [h1, ← firstNo_unit]; rfl

theorem or_not (a b : Bool) : ~~~BitVec.ofBool (!a) ||| BitVec.ofBool b = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

theorem ne_seven {n : BitVec 3} : n.toNat ≠ 7 → (n == 7#3) = false := by revert n; decide

/-- **`permitted`** is the answer of the model for all bytes of the access. -/
theorem permitted_eq (hr : Rel s st) (hx : val s .crosses = 0#1) (hy : val s .needWalk = 0#1) {p : BitVec 2} {m : BitVec 8} (hw : Wants s p m) {a : BitVec 64} {n : BitVec 3}
    (ha : val s .addr = a) (hn : val s .size = n) (hs : n.toNat = 0 ∨ n.toNat = 1 ∨ n.toNat = 3 ∨ n.toNat = 7) :
    val s .permitted = BitVec.ofBool (pmpAllow8Range st p a (n.toNat + 1) m) := by
  obtain ⟨b0, b1, b3, b7⟩ := bytes_units (f := fun x => pmpAllow8 st p x m) (fun x => pmpAllow8_unit st p x m) a
  have hf (k : Fin 3) := pmpFirst_eq hr k
  have hc : BitVec.ofBool (val s (.pmpFirst 0) == val s (.pmpFirst 1)) =
      BitVec.ofBool (firstNo st (unitAt a 0) == firstNo st (unitAt a 1)) := by
    rw [hf 0, hf 1, code_inj (firstNo_small _ _) (firstNo_small _ _), ha]; rfl
  have hu : val s .permitted = BitVec.ofBool (unitsAllow (fun x => pmpAllow8 st p x m) a n.toNat &&
      !(a &&& BitVec.ofNat 64 n.toNat == 0#64 && n == 7#3 && !(firstNo st (unitAt a 0) == firstNo st (unitAt a 1)))) := by
    rw [val_eq]
    change val s (.pmpOk 0) &&& (~~~wire.second.eval s (core.settle s) ||| val s (.pmpOk 1)) &&&
      (~~~wire.third.eval s (core.settle s) ||| val s (.pmpOk 2)) &&&
      ~~~(val s .aligned &&& BitVec.ofBool (val s .size == 7#3) &&&
        ~~~BitVec.ofBool (val s (.pmpFirst 0) == val s (.pmpFirst 1))) &&& ~~~(val s .crosses ||| val s .needWalk) = _
    rw [hx, hy, show ~~~(0#1 ||| 0#1) = BitVec.ofBool true from rfl, second_eq ha hn, third_eq ha hn, aligned_eq ha hn, hc, hn, pmpOk_eq hr hw, pmpOk_eq hr hw, pmpOk_eq hr hw, ha,
      or_not, or_not]
    simp only [not_bool, BitVec.ofBool_and_ofBool, Bool.and_true]; rfl
  rw [hu]
  rcases hs with h | h | h | h
  · rw [ne_seven (by omega), h, ← b0]; simp [pmpAllow8Range]
  · rw [ne_seven (by omega), h, ← b1]; simp [pmpAllow8Range]
  · rw [ne_seven (by omega), h, ← b3]; simp [pmpAllow8Range]
  · obtain rfl : n = 7#3 := BitVec.eq_of_toNat_eq h
    change BitVec.ofBool (unitsAllow _ a 7 && !(a &&& BitVec.ofNat 64 7 == 0#64 && true && _)) = _
    rw [← b7, Bool.and_true, ← splits_units]; rfl

theorem faultAddr_view : val s .faultAddr =
    if val s .crosses ||| val s .needWalk ||| ~~~val s .inRam ||| val s .aligned ||| ~~~val s (.pmpOk 0) = 1#1 then val s .addr else
    if wire.second.eval s (core.settle s) &&& ~~~val s (.pmpOk 1) = 1#1 then val s (.pmpAt 1) else
    if wire.third.eval s (core.settle s) &&& ~~~val s (.pmpOk 2) = 1#1 then val s (.pmpAt 2) else val s .addr := by
  rw [val_eq]; simp only [wire, Expr.eval, Ref.val, val]; congr

/-- **`faultAddr`** is `mtval` for an access that the entries refuse, and the address of the access otherwise. -/
theorem faultAddr_eq (hr : Rel s st) (hx : val s .crosses = 0#1) (hy : val s .needWalk = 0#1) {p : BitVec 2} {m : BitVec 8} (hw : Wants s p m) {a : BitVec 64} {n : BitVec 3}
    (ha : val s .addr = a) (hn : val s .size = n) (hs : n.toNat = 0 ∨ n.toNat = 1 ∨ n.toNat = 3 ∨ n.toNat = 7) :
    val s .faultAddr = accessFaultAddr (pmpAllow8 st p · m) a a (n.toNat + 1) := by
  have hin : val s .inRam = BitVec.ofBool (inDramRange a (n.toNat + 1)) := by
    rw [inRam_eq, inDramRange_eq hs, hn, ha, ofNat_size]
  have fu : accessFaultAddr (pmpAllow8 st p · m) a a (n.toNat + 1) =
      if (a &&& BitVec.ofNat 64 n.toNat == 0#64 || !inDramRange a (n.toNat + 1)) = true then a else
        unitsFault (pmpAllow8 st p · m) a n.toNat := by
    rw [← fault_units (f := fun x => pmpAllow8 st p x m) (fun x => pmpAllow8_unit st p x m) a hs]; rfl
  rw [fu, faultAddr_view, hx, hy, show 0#1 ||| 0#1 = BitVec.ofBool false from rfl]
  rw [second_eq ha hn, third_eq ha hn, aligned_eq ha hn, hin, pmpOk_eq hr hw, pmpOk_eq hr hw, pmpOk_eq hr hw, pmpAt_eq,
    pmpAt_eq, ha]
  simp only [not_bool, BitVec.ofBool_and_ofBool, BitVec.ofBool_or_ofBool, ofBool_ite, unitsFault]
  generalize inDramRange a (n.toNat + 1) = x; generalize (a &&& BitVec.ofNat 64 n.toNat == 0#64) = y
  cases x <;> cases y <;> simp

end PhysProofSoC.Core64
