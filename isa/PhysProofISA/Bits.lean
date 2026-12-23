/-! Bitwise facts with short proofs. The core versions pull 3 to 6 MB of library proofs into an exported closure. -/
namespace PhysProofISA

/-! `==` on `BitVec` is found through the order hierarchy of `Std` by default. That instance drags half a megabyte
    of order lemmas into every exported proof, and the kernel unfolds six definitions for each comparison.
    These instances are the same functions by definition. -/
instance (priority := high) instBEqBitVecDirect {n : Nat} : BEq (BitVec n) := instBEqOfDecidableEq

instance (priority := high) instLawfulBEqBitVecDirect {n : Nat} : LawfulBEq (BitVec n) where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

instance (priority := high) instReflBEqBitVecDirect {n : Nat} : ReflBEq (BitVec n) where
  rfl := decide_eq_true rfl
instance (priority := high) instReflBEqNatDirect : ReflBEq Nat where
  rfl := decide_eq_true rfl
instance (priority := high) instLawfulBEqNatDirect : LawfulBEq Nat where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

end PhysProofISA

namespace PhysProofISA.Bits

theorem two_mul_add_div (n b : Nat) (h : b < 2) : (2 * n + b) / 2 = n :=
by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt h, Nat.zero_add]

theorem two_mul_add_mod (n b : Nat) (h : b < 2) : (2 * n + b) % 2 = b := by
  rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h

theorem toNat_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem beq_mod_two (n : Nat) : (Nat.beq (n % 2) 1).toNat = n % 2 := by
  have h : n % 2 < 2 := Nat.mod_lt _ (by decide)
  revert h; generalize n % 2 = r; intro h
  match r, h with
  | 0, _ => rfl
  | 1, _ => rfl

theorem two_mul_div_add (n : Nat) : 2 * (n / 2) + (Nat.beq (n % 2) 1).toNat = n := by
  rw [beq_mod_two]; exact Nat.div_add_mod n 2

/-- One step of `Nat.bitwise`: the low bit and the rest are combined separately. -/
theorem bitwise_step (f : Bool → Bool → Bool) (hf : f false false = false) (n m : Nat) :
    Nat.bitwise f n m =
      2 * Nat.bitwise f (n / 2) (m / 2) + (f (Nat.beq (n % 2) 1) (Nat.beq (m % 2) 1)).toNat := by
  have h0 : ∀ k, Nat.bitwise f 0 k = if f false true = true then k else 0 := fun k => by
    rw [Nat.bitwise.eq_def]; exact ite_eq_left rfl
  have h1 : ∀ k, Nat.bitwise f k 0 = if f true false = true then k else 0 := fun k => by
    rw [Nat.bitwise.eq_def]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, hk]; cases f false true <;> cases f true false <;> rfl
    · rw [ite_eq_right hk, ite_eq_left rfl]
  by_cases hn : n = 0
  · subst hn
    show Nat.bitwise f 0 m = 2 * Nat.bitwise f 0 (m / 2) + (f false (Nat.beq (m % 2) 1)).toNat
    rw [h0, h0]
    cases hx : f false true
    · cases Nat.beq (m % 2) 1
      · rw [hf]; rfl
      · rw [hx]; rfl
    · refine (two_mul_div_add m).symm.trans ?_
      cases Nat.beq (m % 2) 1
      · rw [hf]; rfl
      · rw [hx]; rfl
  by_cases hm : m = 0
  · subst hm
    show Nat.bitwise f n 0 = 2 * Nat.bitwise f (n / 2) 0 + (f (Nat.beq (n % 2) 1) false).toNat
    rw [h1, h1]
    cases hx : f true false
    · cases Nat.beq (n % 2) 1
      · rw [hf]; rfl
      · rw [hx]; rfl
    · refine (two_mul_div_add n).symm.trans ?_
      cases Nat.beq (n % 2) 1
      · rw [hf]; rfl
      · rw [hx]; rfl
  rw [Nat.bitwise.eq_def, ite_eq_right hn, ite_eq_right hm]
  show (if f (Nat.beq (n % 2) 1) (Nat.beq (m % 2) 1) = true then _ else _) = _
  rw [Nat.two_mul]
  cases f (Nat.beq (n % 2) 1) (Nat.beq (m % 2) 1) <;> rfl

theorem pow_succ_mul (k a : Nat) : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

/-- `Nat.bitwise` works on the bits above and below `2 ^ k` separately. -/
theorem bitwise_split (f : Bool → Bool → Bool) (hf : f false false = false) :
    ∀ (k a b r s : Nat), r < 2 ^ k → s < 2 ^ k →
      Nat.bitwise f (2 ^ k * a + r) (2 ^ k * b + s) = 2 ^ k * Nat.bitwise f a b + Nat.bitwise f r s
  | 0, a, b, r, s, hr, hs => by
    have hr := Nat.lt_one_iff.mp hr
    have hs := Nat.lt_one_iff.mp hs
    subst hr; subst hs
    have h0 : Nat.bitwise f 0 0 = 0 := by
      rw [Nat.bitwise.eq_def, ite_eq_left rfl]; cases f false true <;> rfl
    rw [h0, Nat.pow_zero, Nat.one_mul, Nat.one_mul, Nat.one_mul]; rfl
  | k + 1, a, b, r, s, hr, hs => by
    have hd : ∀ {x : Nat}, x < 2 ^ (k + 1) → x / 2 < 2 ^ k := fun h => by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact h
    have h2 : ∀ x y : Nat, (2 ^ (k + 1) * x + y) / 2 = 2 ^ k * x + y / 2 := fun x y => by
      rw [pow_succ_mul, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_comm]
    have h3 : ∀ x y : Nat, (2 ^ (k + 1) * x + y) % 2 = y % 2 := fun x y => by
      rw [pow_succ_mul, Nat.mul_add_mod]
    rw [bitwise_step f hf (2 ^ (k + 1) * a + r), bitwise_step f hf r s, h2, h2, h3, h3,
      bitwise_split f hf k a b (r / 2) (s / 2) (hd hr) (hd hs), Nat.mul_add, ← pow_succ_mul, Nat.add_assoc]

theorem bitwise_split' (f : Bool → Bool → Bool) (hf : f false false = false) (k n m : Nat) :
    Nat.bitwise f n m =
      2 ^ k * Nat.bitwise f (n / 2 ^ k) (m / 2 ^ k) + Nat.bitwise f (n % 2 ^ k) (m % 2 ^ k) := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [← bitwise_split f hf k _ _ _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp), Nat.div_add_mod, Nat.div_add_mod]

theorem and_zero' (n : Nat) : n &&& 0 = 0 := by
  show Nat.bitwise _ n 0 = 0
  rw [Nat.bitwise.eq_def]
  by_cases h : n = 0
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_left rfl]; rfl

theorem bool_toNat_and_one (b : Bool) : (b && true) = b := by cases b <;> rfl

theorem and_ones : ∀ (n x : Nat), x < 2 ^ n → x &&& (2 ^ n - 1) = x
  | 0, x, h => by rw [Nat.lt_one_iff.mp h]; rfl
  | n + 1, x, h => by
    have hd : x / 2 < 2 ^ n := by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact h
    have hq : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
      rw [Nat.pow_succ, Nat.mul_comm]
      cases hx : 2 ^ n with
      | zero => rw [hx] at hp; exact absurd hp (Nat.lt_irrefl 0)
      | succ q => rfl
    refine (bitwise_step _ rfl _ _).trans ?_
    rw [hq, two_mul_add_div _ _ (by decide), two_mul_add_mod _ _ (by decide)]
    show 2 * (x / 2 &&& (2 ^ n - 1)) + ((Nat.beq (x % 2) 1) && true).toNat = x
    rw [and_ones n _ hd, Bool.and_true, two_mul_div_add]

theorem eq_of_xor_eq_zero : ∀ (n a b : Nat), a < 2 ^ n → b < 2 ^ n → a ^^^ b = 0 → a = b
  | 0, a, b, ha, hb, _ => (Nat.lt_one_iff.mp ha).trans (Nat.lt_one_iff.mp hb).symm
  | n + 1, a, b, ha, hb, h => by
    have hd : ∀ {x : Nat}, x < 2 ^ (n + 1) → x / 2 < 2 ^ n := fun h => by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact h
    have h := (bitwise_step _ rfl a b).symm.trans h
    have h1 : a / 2 ^^^ b / 2 = 0 := by
      cases hx : a / 2 ^^^ b / 2 with
      | zero => rfl
      | succ q =>
        have hx : Nat.bitwise bne (a / 2) (b / 2) = q + 1 := hx
        rw [hx] at h
        exact absurd (Nat.eq_zero_of_add_eq_zero_right h) (Nat.succ_ne_zero _)
    have h2 := eq_of_xor_eq_zero n _ _ (hd ha) (hd hb) h1
    have h3 := Nat.eq_zero_of_add_eq_zero_left h
    rw [← two_mul_div_add a, ← two_mul_div_add b, h2]
    revert h3
    cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> intro h3 <;> first | rfl | exact absurd h3 (by decide)

theorem xor_self' (a : Nat) : ∀ n, a < 2 ^ n → a ^^^ a = 0
  | n, h => by
    induction n generalizing a with
    | zero => rw [Nat.lt_one_iff.mp h]; rfl
    | succ n ih =>
      refine (bitwise_step _ rfl a a).trans ?_
      have h1 : a / 2 ^^^ a / 2 = 0 := ih _ (by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact h)
      rw [show Nat.bitwise bne (a / 2) (a / 2) = 0 from h1]
      cases Nat.beq (a % 2) 1 <;> rfl

/-- Two addresses agree under a mask of the bits from `k` up iff their quotients by `2 ^ k` agree. -/
theorem masked_xor_iff (k j : Nat) (a c m : BitVec 64) (hkj : 2 ^ k * 2 ^ j = 2 ^ 64)
    (hm : m.toNat = 2 ^ k * (2 ^ j - 1)) :
    (((a ^^^ c) &&& m) == 0#64) = decide (a.toNat / 2 ^ k = c.toNat / 2 ^ k) := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hq : ∀ x : BitVec 64, x.toNat / 2 ^ k < 2 ^ j := fun x => by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, hkj]; exact x.isLt
  have key : ((a ^^^ c) &&& m).toNat = 2 ^ k * (a.toNat / 2 ^ k ^^^ c.toNat / 2 ^ k) := by
    show (a.toNat ^^^ c.toNat) &&& m.toNat = _
    have hx := bitwise_split' bne rfl k a.toNat c.toNat
    have hlt : a.toNat % 2 ^ k ^^^ c.toNat % 2 ^ k < 2 ^ k := Nat.bitwise_lt_two_pow (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
    have hy := bitwise_split and rfl k (a.toNat / 2 ^ k ^^^ c.toNat / 2 ^ k) (2 ^ j - 1) _ 0 hlt hp
    refine (congrArg (· &&& m.toNat) hx).trans ?_
    rw [hm]
    refine hy.trans ?_
    show 2 ^ k * ((a.toNat / 2 ^ k ^^^ c.toNat / 2 ^ k) &&& (2 ^ j - 1)) + ((a.toNat % 2 ^ k ^^^ c.toNat % 2 ^ k) &&& 0) = _
    have ho : (a.toNat / 2 ^ k ^^^ c.toNat / 2 ^ k) &&& (2 ^ j - 1) = a.toNat / 2 ^ k ^^^ c.toNat / 2 ^ k :=
      and_ones j _ (Nat.bitwise_lt_two_pow (hq a) (hq c))
    rw [and_zero', Nat.add_zero, ho]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have h := key.symm.trans (congrArg BitVec.toNat h)
    exact eq_of_xor_eq_zero j _ _ (hq a) (hq c) (Nat.eq_of_mul_eq_mul_left hp h)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [key, h, xor_self' _ j (hq c)]; rfl

theorem div_eq_iff_range (a p q r : Nat) (hp : 0 < p) (hr : r + 1 = p * q + p) :
    decide (a / p = q) = (decide (p * q ≤ a) && decide (a ≤ r)) := by
  have h1 : p * q ≤ a ↔ q ≤ a / p := by rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
  have h2 : a ≤ r ↔ a / p < q + 1 := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul, Nat.mul_comm, ← hr]; exact Nat.lt_succ_iff.symm
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, h1, h2]
  exact ⟨fun h => ⟨Nat.le_of_eq h.symm, Nat.lt_succ_of_le (Nat.le_of_eq h)⟩,
    fun h => Nat.le_antisymm (Nat.le_of_lt_succ h.2) h.1⟩

theorem masked_page_iff (k j lo hi : Nat) (a c m : BitVec 64) (hkj : 2 ^ k * 2 ^ j = 2 ^ 64)
    (hm : m.toNat = 2 ^ k * (2 ^ j - 1)) (hlo : 2 ^ k * (c.toNat / 2 ^ k) = lo) (hhi : hi + 1 = lo + 2 ^ k) :
    (((a ^^^ c) &&& m) == 0#64) = (decide (lo ≤ a.toNat) && decide (a.toNat ≤ hi)) := by
  subst hlo
  rw [masked_xor_iff k j a c m hkj hm, div_eq_iff_range _ _ _ hi (Nat.pow_pos (by decide)) hhi]

/-- `a &&& 3` is the remainder modulo 4. -/
theorem and_three (n : Nat) : n &&& 3 = n % 4 := by
  refine (bitwise_split' and rfl 2 n 3).trans ?_
  show 4 * (n / 4 &&& 0) + (n % 4 &&& 3) = n % 4
  rw [and_zero', Nat.mul_zero, Nat.zero_add]
  exact and_ones 2 _ (Nat.mod_lt _ (by decide))

theorem and_seven (n : Nat) : n &&& 7 = n % 8 := by
  refine (bitwise_split' and rfl 3 n 7).trans ?_
  show 8 * (n / 8 &&& 0) + (n % 8 &&& 7) = n % 8
  rw [and_zero', Nat.mul_zero, Nat.zero_add]
  exact and_ones 3 _ (Nat.mod_lt _ (by decide))

/-- The mask of a NAPOT entry covers the low three bits, so `pa` and `pa + 4` compare the same if `pa` is
    a multiple of 8. -/
theorem napot_dword (cur pa : BitVec 64) (hAl : pa &&& 7#64 = 0#64) :
    ((pa + 4#64) ^^^ (cur <<< 2)) &&& ~~~(((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64) =
      (pa ^^^ (cur <<< 2)) &&& ~~~(((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64) := by
  have hp : pa.toNat % 8 = 0 := (and_seven pa.toNat).symm.trans (congrArg BitVec.toNat hAl)
  have hOdd : (cur ^^^ (cur + 1#64)).toNat % 2 = 1 := by
    show (cur.toNat ^^^ (cur.toNat + 1) % 2 ^ 64) % 2 = 1
    rw [show cur.toNat ^^^ (cur.toNat + 1) % 2 ^ 64 = _ from bitwise_step bne rfl _ _,
      two_mul_add_mod _ _ (toNat_lt _), Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
    have h : cur.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    revert h; generalize cur.toNat % 2 = r; intro h
    match r, h with
    | 0, _ => rfl
    | 1, _ => rfl
  have hShl : ((cur ^^^ (cur + 1#64)) <<< 2).toNat % 8 = 4 := by
    rw [BitVec.toNat_shiftLeft, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.shiftLeft_eq,
      ← Nat.div_add_mod (cur ^^^ (cur + 1#64)).toNat 2, hOdd, Nat.add_mul, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_add_mod]
  have hMask : (((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64).toNat % 8 = 7 := by
    show (((cur ^^^ (cur + 1#64)) <<< 2).toNat ||| 3) % 8 = 7
    rw [show ((cur ^^^ (cur + 1#64)) <<< 2).toNat ||| 3 = _ from bitwise_split' or rfl 3 _ _]
    show (8 * _ + ((((cur ^^^ (cur + 1#64)) <<< 2).toNat % 8) ||| 3)) % 8 = 7
    rw [Nat.mul_add_mod, hShl]; decide
  have hNot : (~~~(((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64)).toNat % 8 = 0 := by
    show ((BitVec.allOnes 64).toNat ^^^ (((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64).toNat) % 8 = 0
    rw [show (BitVec.allOnes 64).toNat ^^^ (((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64).toNat = _ from
      bitwise_split' bne rfl 3 _ _]
    show (8 * _ + (((BitVec.allOnes 64).toNat % 8) ^^^ ((((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64).toNat % 8))) % 8 = 0
    rw [Nat.mul_add_mod, hMask]; decide
  generalize ~~~(((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64) = m at hNot
  generalize cur <<< 2 = s
  have hAnd : ∀ u : Nat, u &&& m.toNat = 8 * (u / 8 &&& m.toNat / 8) := fun u => by
    refine (bitwise_split' and rfl 3 u m.toNat).trans ?_
    show 8 * (u / 8 &&& m.toNat / 8) + (u % 8 &&& m.toNat % 8) = _
    rw [hNot, and_zero', Nat.add_zero]
  have hXor : ∀ u : Nat, (u ^^^ s.toNat) / 8 = u / 8 ^^^ s.toNat / 8 := fun u => by
    have h8 : u % 8 ^^^ s.toNat % 8 < 2 ^ 3 := Nat.bitwise_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    rw [show u ^^^ s.toNat = _ from bitwise_split' bne rfl 3 u s.toNat]
    show (8 * (u / 8 ^^^ s.toNat / 8) + (u % 8 ^^^ s.toNat % 8)) / 8 = _
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt h8, Nat.zero_add]
  have hDiv : (pa + 4#64).toNat / 8 = pa.toNat / 8 := by
    have h64 : pa.toNat / 8 + 1 ≤ 2 ^ 61 := by
      rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by decide)]; exact pa.isLt
    have hlt : pa.toNat + 4 < 2 ^ 64 := by
      have h := Nat.div_add_mod pa.toNat 8
      rw [hp, Nat.add_zero] at h
      have h' : 8 * (pa.toNat / 8 + 1) ≤ 2 ^ 64 := Nat.mul_le_mul_left 8 h64
      rw [Nat.mul_succ, h] at h'
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h'
    show (pa.toNat + 4) % 2 ^ 64 / 8 = _
    have h := Nat.div_add_mod pa.toNat 8
    rw [hp, Nat.add_zero] at h
    rw [Nat.mod_eq_of_lt hlt]
    refine (congrArg (fun x => (x + 4) / 8) h.symm).trans ?_
    show (8 * (pa.toNat / 8) + 4) / 8 = _
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 8)]
    exact Nat.zero_add _
  apply BitVec.eq_of_toNat_eq
  show ((pa + 4#64).toNat ^^^ s.toNat) &&& m.toNat = (pa.toNat ^^^ s.toNat) &&& m.toNat
  rw [hAnd, hAnd, hXor, hXor, hDiv]

/-- A number whose low `n` bits are zero, with a smaller number in these bits. -/
theorem mul_or (n a b : Nat) (hb : b < 2 ^ n) : (2 ^ n * a) ||| b = 2 ^ n * a + b := by
  have h := bitwise_split or rfl n a 0 0 b (Nat.pow_pos (by decide)) hb
  rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h
  refine h.trans ?_
  have h0 : ∀ x : Nat, Nat.bitwise or x 0 = x := fun x => by
    rw [Nat.bitwise.eq_def]
    by_cases hx : x = 0
    · rw [ite_eq_left hx, hx]; rfl
    · rw [ite_eq_right hx, ite_eq_left rfl]; rfl
  have h1 : Nat.bitwise or 0 b = b := by rw [Nat.bitwise.eq_def, ite_eq_left rfl]; rfl
  rw [h0, h1]

end PhysProofISA.Bits
