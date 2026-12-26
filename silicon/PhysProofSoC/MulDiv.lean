import PhysProofISA.Stage3Spec

/-!
# PhysProofSoC.MulDiv — multiplication and division, one bit per round

The arithmetic behind the multiply and divide unit of `PhysProofSoC.Core64`, without the circuit. The unit works on
absolute values and holds them in two numbers of 64 bits, `hi` and `lo`:

* `mulStep` adds the multiplicand to `hi` if the lowest bit of `lo` is set, and shifts the pair right. After 64 rounds
  the pair is the product (`mul_rounds`).
* `divStep` shifts the pair left, and subtracts the divisor from `hi` if it fits. After 64 rounds `lo` is the quotient
  and `hi` the remainder (`div_rounds`). A division by zero needs no case of its own: 0 always fits, so all bits of the
  quotient are set and the remainder is the dividend, which is what RISC-V asks for.

`finish` puts the sign back. `compute_eq` shows that the result is that of the ISA model for all 13 instructions of the M
extension and all operands.
-/

namespace PhysProofSoC.MulDiv

open PhysProofISA PhysProofISA.Stage3Isa

/-! ### Rounds -/

/-- One round of a multiplication by `m`. -/
def mulStep (m : BitVec 64) (p : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  let sum : BitVec 65 := p.1.zeroExtend 65 + if p.2.extractLsb' 0 1 = 1#1 then m.zeroExtend 65 else 0#65
  (sum.extractLsb' 1 64, sum.extractLsb' 0 1 ++ p.2.extractLsb' 1 63)

/-- One round of a division by `m`. -/
def divStep (m : BitVec 64) (p : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  let rest : BitVec 65 := p.1 ++ p.2.extractLsb' 63 1
  let fits := !BitVec.ult rest (m.zeroExtend 65)
  (if fits then (rest - m.zeroExtend 65).extractLsb' 0 64 else rest.extractLsb' 0 64,
    p.2.extractLsb' 0 63 ++ BitVec.ofBool fits)

/-- `n` times the function `f`. -/
def rounds {α : Type} (f : α → α) : Nat → α → α
  | 0,     x => x
  | n + 1, x => rounds f n (f x)

theorem rounds_succ {α : Type} (f : α → α) (n : Nat) (x : α) : rounds f (n + 1) x = f (rounds f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private theorem toNat_part {w : Nat} (x : BitVec w) (lo n : Nat) :
    (x.extractLsb' lo n).toNat = x.toNat / 2 ^ lo % 2 ^ n := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem bit_eq (x : BitVec 64) (i : Nat) : (x.extractLsb' i 1 = 1#1) ↔ x.toNat / 2 ^ i % 2 = 1 := by
  rw [← BitVec.toNat_inj, toNat_part]; rfl

private theorem toNat_append {v w : Nat} (x : BitVec v) (y : BitVec w) :
    (x ++ y).toNat = x.toNat * 2 ^ w + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt y.isLt]

/-- The pair as one number. -/
def pair (p : BitVec 64 × BitVec 64) : Nat := p.1.toNat * 2 ^ 64 + p.2.toNat

theorem mulStep_pair (m : BitVec 64) (p : BitVec 64 × BitVec 64) :
    2 * pair (mulStep m p) + p.2.toNat % 2 = pair p + p.2.toNat % 2 * (m.toNat * 2 ^ 64) ∧
    ∃ c, c < 2 ∧ (mulStep m p).2.toNat = c * 2 ^ 63 + p.2.toNat / 2 := by
  obtain ⟨hi, lo⟩ := p
  have hh := hi.isLt; have hl := lo.isLt; have hm := m.isLt
  have hsum : ∀ x : BitVec 65, x.toNat < 2 ^ 64 → (hi.zeroExtend 65 + x).toNat = hi.toNat + x.toNat := by
    intro x hx
    rw [BitVec.toNat_add, BitVec.toNat_setWidth]; omega
  have hz : (m.zeroExtend 65).toNat = m.toNat := by rw [BitVec.toNat_setWidth]; omega
  simp only [mulStep, pair, bit_eq, toNat_append, toNat_part]
  by_cases hb : lo.toNat / 2 ^ 0 % 2 = 1
  · have hb' : lo.toNat % 2 = 1 := by omega
    simp only [hb, ↓reduceIte, hsum _ (by rw [hz]; exact hm), hz, hb']
    exact ⟨by omega, (hi.toNat + m.toNat) % 2, Nat.mod_lt _ (by decide), by omega⟩
  · have hb' : lo.toNat % 2 = 0 := by omega
    simp only [hb, ↓reduceIte, hsum 0#65 (by decide), BitVec.toNat_ofNat, hb', Nat.zero_mul]
    exact ⟨by omega, hi.toNat % 2, Nat.mod_lt _ (by decide), by omega⟩

/-- After `n` rounds the lowest `n` bits of `lo` have been multiplied. -/
theorem mul_rounds_pair (m : BitVec 64) : ∀ (n : Nat), n ≤ 64 → ∀ p : BitVec 64 × BitVec 64,
    2 ^ n * pair (rounds (mulStep m) n p) + p.2.toNat % 2 ^ n =
      pair p + p.2.toNat % 2 ^ n * (m.toNat * 2 ^ 64)
  | 0, _, p => by simp only [rounds, Nat.pow_zero, Nat.mod_one, Nat.one_mul, Nat.zero_mul]
  | n + 1, hn, p => by
    have ih := mul_rounds_pair m n (by omega) (mulStep m p)
    obtain ⟨h1, c, _, h2⟩ := mulStep_pair m p
    have hsplit : p.2.toNat % 2 ^ (n + 1) = 2 * (p.2.toNat / 2 % 2 ^ n) + p.2.toNat % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mod_mul]; omega
    have hlow : (mulStep m p).2.toNat % 2 ^ n = p.2.toNat / 2 % 2 ^ n := by
      rw [h2, show 63 = (63 - n) + n from by omega, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
    rw [hlow] at ih
    rw [rounds, hsplit, Nat.pow_succ]
    generalize p.2.toNat / 2 % 2 ^ n = x at ih ⊢
    generalize p.2.toNat % 2 = b at h1 ⊢
    generalize m.toNat * 2 ^ 64 = k at ih h1 ⊢
    generalize pair (rounds (mulStep m) n (mulStep m p)) = y at ih ⊢
    rw [Nat.add_mul, Nat.mul_assoc 2 x k, Nat.mul_right_comm, Nat.mul_comm (2 ^ n * y) 2]
    omega

/-- **64 rounds multiply.** -/
theorem mul_rounds (a m : BitVec 64) : pair (rounds (mulStep m) 64 (0#64, a)) = a.toNat * m.toNat := by
  have h := mul_rounds_pair m 64 (Nat.le_refl _) (0#64, a)
  have ha := a.isLt
  simp only [pair, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt ha] at h ⊢
  rw [← Nat.mul_assoc] at h
  omega

/-- What holds after `i` rounds of a division of `a` by `m`: `q` is the quotient of the highest `i` bits of `a`. -/
private structure DivInv (a m : BitVec 64) (i : Nat) (p : BitVec 64 × BitVec 64) (q : Nat) : Prop where
  low  : p.2.toNat = a.toNat % 2 ^ (64 - i) * 2 ^ i + q
  high : q * m.toNat + p.1.toNat = a.toNat / 2 ^ (64 - i)
  q_lt : q < 2 ^ i
  rest : m.toNat ≠ 0 → p.1.toNat < m.toNat
  zero : m.toNat = 0 → q = 2 ^ i - 1

private theorem div_inv_step {a m : BitVec 64} {i : Nat} (hi : i < 64) {p : BitVec 64 × BitVec 64} {q : Nat}
    (h : DivInv a m i p q) : ∃ q', DivInv a m (i + 1) (divStep m p) q' := by
  obtain ⟨hi', lo⟩ := p
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h4
  have hh := hi'.isLt; have hm := m.isLt; have ha := a.isLt
  obtain ⟨j, hj⟩ : ∃ j, 64 - i = j + 1 := ⟨63 - i, by omega⟩
  have hj' : 64 - (i + 1) = j := by omega
  have hz : (m.zeroExtend 65).toNat = m.toNat := by rw [BitVec.toNat_setWidth]; omega
  -- the next bit of `a`
  have hbit : ∃ b, b < 2 ∧ a.toNat / 2 ^ j = 2 * (a.toNat / 2 ^ (j + 1)) + b ∧
      a.toNat % 2 ^ (j + 1) = b * 2 ^ j + a.toNat % 2 ^ j := by
    refine ⟨a.toNat / 2 ^ j % 2, Nat.mod_lt _ (by decide), ?_, ?_⟩
    · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    · rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ j)]; omega
  obtain ⟨b, hb, hb1, hb2⟩ := hbit
  have hpow : 2 ^ j * 2 ^ i = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
  have hlo : lo.toNat = b * 2 ^ 63 + (a.toNat % 2 ^ j * 2 ^ i + q) := by
    rw [h1, hj, hb2, Nat.add_mul, Nat.mul_assoc, hpow]; omega
  have hsmall : a.toNat % 2 ^ j * 2 ^ i + q < 2 ^ 63 := by
    have h6 : a.toNat % 2 ^ j + 1 ≤ 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h7 := Nat.mul_le_mul_right (2 ^ i) h6
    rw [hpow, Nat.add_mul] at h7
    omega
  have hrest : (hi' ++ lo.extractLsb' 63 1 : BitVec 65).toNat = 2 * hi'.toNat + b := by
    rw [toNat_append, toNat_part]; omega
  have hlow : (lo.extractLsb' 0 63).toNat = a.toNat % 2 ^ j * 2 ^ i + q := by
    rw [toNat_part]; omega
  have hq : 2 * hi'.toNat + b + 2 * q * m.toNat = a.toNat / 2 ^ j := by
    rw [hb1, ← hj, ← h2, Nat.mul_add, Nat.mul_assoc]; omega
  have hle : a.toNat / 2 ^ j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have hshift (c : Nat) : (a.toNat % 2 ^ j * 2 ^ i + q) * 2 ^ 1 + c = a.toNat % 2 ^ j * 2 ^ (i + 1) + (2 * q + c) := by
    rw [Nat.pow_succ 2 i, ← Nat.mul_assoc, Nat.add_mul]; omega
  by_cases hf : m.toNat ≤ 2 * hi'.toNat + b
  · have hu : (!BitVec.ult (hi' ++ lo.extractLsb' 63 1 : BitVec 65) (m.zeroExtend 65)) = true := by
      simp only [BitVec.ult, hrest, hz, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    refine ⟨2 * q + 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hj']
      simp only [divStep, hu]
      rw [toNat_append, hlow]; exact hshift 1
    · rw [hj']
      simp only [divStep, hu, ↓reduceIte]
      rw [toNat_part, BitVec.toNat_sub, hrest, hz, Nat.add_mul, Nat.one_mul]; omega
    · rw [Nat.pow_succ]; omega
    · intro hm0
      have := h4 hm0
      simp only [divStep, hu, ↓reduceIte]
      rw [toNat_part, BitVec.toNat_sub, hrest, hz]; omega
    · intro hm0
      have := Nat.two_pow_pos i
      rw [h5 hm0, Nat.pow_succ]; omega
  · have hu : (!BitVec.ult (hi' ++ lo.extractLsb' 63 1 : BitVec 65) (m.zeroExtend 65)) = false := by
      simp only [BitVec.ult, hrest, hz, Bool.not_eq_false', decide_eq_true_eq]; omega
    refine ⟨2 * q, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hj']
      simp only [divStep, hu]
      rw [toNat_append, hlow]; exact hshift 0
    · rw [hj']
      simp only [divStep, hu, Bool.false_eq_true, ↓reduceIte]
      rw [toNat_part, hrest]; omega
    · rw [Nat.pow_succ]; omega
    · intro hm0
      simp only [divStep, hu, Bool.false_eq_true, ↓reduceIte]
      rw [toNat_part, hrest]; omega
    · intro hm0; omega

private theorem div_inv (a m : BitVec 64) : ∀ i, i ≤ 64 → ∃ q, DivInv a m i (rounds (divStep m) i (0#64, a)) q
  | 0, _ => by
    have ha := a.isLt
    refine ⟨0, ?_, ?_, by decide, fun h => ?_, fun _ => rfl⟩
    · simp only [rounds]; omega
    · simp only [rounds, BitVec.toNat_ofNat]; omega
    · simp only [rounds, BitVec.toNat_ofNat]; omega
  | i + 1, h => by
    obtain ⟨q, hq⟩ := div_inv a m i (by omega)
    rw [rounds_succ]
    exact div_inv_step (by omega) hq

/-- **64 rounds divide.** The quotient of a division by zero has all bits set. -/
theorem div_rounds (a m : BitVec 64) :
    (rounds (divStep m) 64 (0#64, a)).2.toNat = (if m.toNat = 0 then 2 ^ 64 - 1 else a.toNat / m.toNat) ∧
    (rounds (divStep m) 64 (0#64, a)).1.toNat = a.toNat % m.toNat := by
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := div_inv a m 64 (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.zero_mul, Nat.zero_add, Nat.div_one] at h1 h2
  rw [h1]
  by_cases hm : m.toNat = 0
  · rw [hm, Nat.mul_zero, Nat.zero_add] at h2
    rw [hm, h2, Nat.mod_zero]; exact ⟨h5 hm, rfl⟩
  · have hr := h4 hm
    have hd : a.toNat / m.toNat = q ∧ a.toNat % m.toNat = _ :=
      (Nat.div_mod_unique (Nat.pos_of_ne_zero hm)).mpr ⟨by rw [Nat.mul_comm, Nat.add_comm]; exact h2, hr⟩
    simp only [hm, ↓reduceIte]
    exact ⟨hd.1.symm, hd.2.symm⟩

/-! ### Signs -/

/-- `x` is taken as a signed number (`sg`) and is negative. -/
def isNeg (sg : Bool) (x : BitVec 64) : Bool := sg && x.msb

/-- The absolute value of `x`, taken as a signed (`sg`) or unsigned number. -/
def mag (sg : Bool) (x : BitVec 64) : BitVec 64 := if isNeg sg x then 0#64 - x else x

/-- The number that `x` stands for. -/
def value (sg : Bool) (x : BitVec 64) : Int := if sg then x.toInt else x.toNat

theorem value_eq (sg : Bool) (x : BitVec 64) :
    value sg x = if isNeg sg x then -((mag sg x).toNat : Int) else ((mag sg x).toNat : Int) := by
  have hx := x.isLt
  cases sg
  · rfl
  · simp only [value, isNeg, mag, Bool.true_and, ↓reduceIte, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide]
    by_cases h : 2 ^ (64 - 1) ≤ x.toNat
    · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- The result from the pair after the rounds: the upper or the lower number, with its sign changed if `neg`. The
    negative of the pair has the upper half `~~~p.1`, plus 1 only if the lower half is 0 (`carry`). -/
def signed (neg carry : Bool) (x : BitVec 64) : BitVec 64 := if neg then ~~~x + (if carry then 1#64 else 0#64) else x

theorem signed_neg (neg : Bool) (x : BitVec 64) : signed neg true x = if neg then -x else x := by
  cases neg
  · rfl
  · exact (BitVec.neg_eq_not_add x).symm

/-- The upper half of a product. -/
theorem high_eq (sa sb : Bool) (a b : BitVec 64) {p : BitVec 64 × BitVec 64}
    (hp : pair p = (mag sa a).toNat * (mag sb b).toNat) :
    signed (isNeg sa a ^^ isNeg sb b) (p.2 == 0#64) p.1 = BitVec.ofInt 64 (value sa a * value sb b / 2 ^ 64) := by
  have h2 := p.2.isLt
  have hz : (p.2 == 0#64) = decide (p.2.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have pos : BitVec.ofInt 64 ((pair p : Int) / 2 ^ 64) = p.1 := by
    rw [show (pair p : Int) / 2 ^ 64 = (p.1.toNat : Int) by unfold pair; omega, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have neg : BitVec.ofInt 64 (-(pair p : Int) / 2 ^ 64) = signed true (p.2 == 0#64) p.1 := by
    have e : (p.1.toNat : Int) = (pair p : Int) / 2 ^ 64 := by unfold pair; omega
    have hn : ~~~p.1 = -p.1 - 1#64 := by rw [BitVec.neg_eq_not_add, BitVec.add_sub_cancel]
    have hi : BitVec.ofInt 64 (p.1.toNat : Int) = p.1 := by
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hz]
    by_cases h0 : p.2.toNat = 0
    · rw [show -(pair p : Int) / 2 ^ 64 = -(p.1.toNat : Int) by unfold pair; omega, BitVec.ofInt_neg, hi]
      simp only [h0, decide_true, signed_neg, ↓reduceIte]
    · rw [show -(pair p : Int) / 2 ^ 64 = -(p.1.toNat : Int) + (-1 : Int) by unfold pair; omega, BitVec.ofInt_add,
        BitVec.ofInt_neg, hi]
      simp only [h0, decide_false, signed, ↓reduceIte, Bool.false_eq_true, BitVec.add_zero, hn]
      rw [BitVec.sub_eq_add_neg, show BitVec.ofInt 64 (-1) = -1#64 from by decide]
  rw [value_eq, value_eq]
  cases isNeg sa a <;> cases isNeg sb b <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.natCast_mul, ← hp, pos, neg] <;> rfl

private theorem mag_zero (sg : Bool) (b : BitVec 64) : (mag sg b).toNat = 0 ↔ b = 0#64 := by
  constructor
  · intro h
    have h' : mag sg b = 0#64 := BitVec.eq_of_toNat_eq h
    unfold mag at h'
    split at h'
    · rw [BitVec.sub_eq_iff_eq_add] at h'; rw [← BitVec.zero_add b]; exact h'.symm
    · exact h'
  · rintro rfl; cases sg <;> rfl

private theorem ofInt_toNat (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The quotient. -/
theorem quot_eq (sg : Bool) (a b : BitVec 64) :
    signed ((isNeg sg a ^^ isNeg sg b) && !(b == 0#64)) true (rounds (divStep (mag sg b)) 64 (0#64, mag sg a)).2 =
      if b = 0#64 then BitVec.ofInt 64 (-1) else BitVec.ofInt 64 ((value sg a).tdiv (value sg b)) := by
  have h := (div_rounds (mag sg a) (mag sg b)).1
  generalize (rounds (divStep (mag sg b)) 64 (0#64, mag sg a)).2 = r at h ⊢
  by_cases hb : b = 0#64
  · rw [ite_eq_left ((mag_zero sg b).mpr hb)] at h
    rw [ite_eq_left hb, hb, signed_neg]
    simp only [BEq.rfl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact BitVec.eq_of_toNat_eq h
  · rw [ite_eq_right (fun h' => hb ((mag_zero sg b).mp h'))] at h
    have hq : r = BitVec.ofInt 64 (((mag sg a).toNat : Int).tdiv ((mag sg b).toNat : Int)) := by
      rw [← ofInt_toNat r, h, Int.ofNat_tdiv]
    rw [ite_eq_right hb, beq_eq_false_iff_ne.mpr hb, signed_neg, hq, value_eq, value_eq]
    cases isNeg sg a <;> cases isNeg sg b <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_eq_true,
        ↓reduceIte, Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, BitVec.ofInt_neg]

/-- The remainder. It has the sign of the dividend. -/
theorem rem_eq (sg : Bool) (a b : BitVec 64) :
    signed (isNeg sg a) true (rounds (divStep (mag sg b)) 64 (0#64, mag sg a)).1 =
      BitVec.ofInt 64 ((value sg a).tmod (value sg b)) := by
  have h := (div_rounds (mag sg a) (mag sg b)).2
  generalize (rounds (divStep (mag sg b)) 64 (0#64, mag sg a)).1 = r at h ⊢
  have hr : r = BitVec.ofInt 64 (((mag sg a).toNat : Int).tmod ((mag sg b).toNat : Int)) := by
    rw [← ofInt_toNat r, h, Int.ofNat_tmod]
  rw [signed_neg, hr, value_eq, value_eq]
  cases isNeg sg a <;> cases isNeg sg b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_tmod, Int.tmod_neg, BitVec.ofInt_neg]

/-! ### The 13 instructions

`f3` is the field `funct3` of the instruction, and `w` says that it is one of the five that work on words. -/

/-- The first operand is a signed number: `mulh`, `mulhsu`, `div`, `rem`. -/
def signedA (f3 : BitVec 3) : Bool := f3 == 1#3 || f3 == 2#3 || f3 == 4#3 || f3 == 6#3
/-- The second operand is a signed number: `mulh`, `div`, `rem`. -/
def signedB (f3 : BitVec 3) : Bool := f3 == 1#3 || f3 == 4#3 || f3 == 6#3
def isDiv (f3 : BitVec 3) : Bool := f3.extractLsb' 2 1 == 1#1
def isRem (f3 : BitVec 3) : Bool := f3.extractLsb' 1 1 == 1#1
/-- The result comes from `lo`: `mul`, `div`, `divu`. -/
def fromLo (f3 : BitVec 3) : Bool := f3 == 0#3 || f3 == 4#3 || f3 == 5#3

/-- An operand. The instructions on words use its lower half, extended to 64 bits. -/
def operand (w sg : Bool) (x : BitVec 64) : BitVec 64 :=
  if w then (if sg then (x.extractLsb' 0 32).signExtend 64 else (x.extractLsb' 0 32).zeroExtend 64) else x

/-- The result is the negative of what the rounds give, for operands `a` and `b`. -/
def negated (f3 : BitVec 3) (a b : BitVec 64) : Bool :=
  if isDiv f3 then
    if isRem f3 then isNeg (signedA f3) a else (isNeg (signedA f3) a ^^ isNeg (signedB f3) b) && !(b == 0#64)
  else isNeg (signedA f3) a ^^ isNeg (signedB f3) b

/-- One round. -/
def round (f3 : BitVec 3) (m : BitVec 64) (p : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  if isDiv f3 then divStep m p else mulStep m p

/-- The value for `rd`, from the pair after the rounds. -/
def finish (f3 : BitVec 3) (w neg : Bool) (p : BitVec 64 × BitVec 64) : BitVec 64 :=
  let r := signed neg (isDiv f3 || p.2 == 0#64) (if fromLo f3 then p.2 else p.1)
  if w then (r.extractLsb' 0 32).signExtend 64 else r

/-- What the unit computes from the operands. -/
def compute (f3 : BitVec 3) (w : Bool) (a b : BitVec 64) : BitVec 64 :=
  let a := operand w (signedA f3) a
  let b := operand w (signedB f3) b
  finish f3 w (negated f3 a b) (rounds (round f3 (mag (signedB f3) b)) 64 (0#64, mag (signedA f3) a))

/-- What the ISA model writes to `rd`. For words, `f3` is not 1, 2 or 3. -/
def model (f3 : BitVec 3) (w : Bool) (a b : BitVec 64) : BitVec 64 :=
  match w, f3 with
  | false, 0#3 => a * b
  | false, 1#3 => MulDivOp.mulh.eval a b
  | false, 2#3 => MulDivOp.mulhsu.eval a b
  | false, 3#3 => BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)
  | false, 4#3 => MulDivOp.div.eval a b
  | false, 5#3 => if b == 0#64 then 0xFFFFFFFFFFFFFFFF#64 else BitVec.ofNat 64 (a.toNat / b.toNat)
  | false, 6#3 => MulDivOp.rem.eval a b
  | false, 7#3 => if b == 0#64 then a else BitVec.ofNat 64 (a.toNat % b.toNat)
  | true,  0#3 => MulDivOp.mulw.eval a b
  | true,  4#3 => MulDivOp.divw.eval a b
  | true,  5#3 => MulDivOp.divuw.eval a b
  | true,  6#3 => MulDivOp.remw.eval a b
  | true,  7#3 => MulDivOp.remuw.eval a b
  | _,     _   => 0#64

private theorem quot_unit (sg : Bool) (a b : BitVec 64) :
    signed ((isNeg sg a ^^ isNeg sg b) && !(b == 0#64)) true (rounds (divStep (mag sg b)) 64 (0#64, mag sg a)).2 =
      BitVec.ofInt 64 (if value sg b = 0 then -1 else (value sg a).tdiv (value sg b)) := by
  rw [quot_eq]
  have : b = 0#64 ↔ value sg b = 0 := by
    rw [← mag_zero sg b, value_eq]; split <;> omega
  simp only [this]; split <;> rfl

private theorem low_product (a b : BitVec 64) : (rounds (mulStep b) 64 (0#64, a)).2 = a * b := by
  have h := mul_rounds a b
  apply BitVec.eq_of_toNat_eq
  have := (rounds (mulStep b) 64 (0#64, a)).2.isLt
  rw [BitVec.toNat_mul, ← h]; unfold pair; omega

private theorem value_word (sg : Bool) (x : BitVec 64) :
    value sg (operand true sg x) = if sg then (x.setWidth 32).toInt else ((x.setWidth 32).toNat : Int) := by
  have e : x.extractLsb' 0 32 = x.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]; rfl
  cases sg
  · simp only [value, operand, e, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]; omega
  · simp only [value, operand, e, ↓reduceIte]; exact BitVec.toInt_signExtend_of_le (by decide)

private theorem low_word (z : Int) :
    ((BitVec.ofInt 64 z).extractLsb' 0 32).signExtend 64 = BitVec.ofInt 64 (BitVec.ofInt 32 z).toInt := by
  have : (BitVec.ofInt 64 z).extractLsb' 0 32 = BitVec.ofInt 32 z := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_zero]; omega
  rw [this]; rfl

private theorem toInt_zero {n : Nat} (x : BitVec n) : x.toInt = 0 ↔ x.toNat = 0 := by
  rw [show (0 : Int) = (0#n).toInt from BitVec.toInt_zero.symm, BitVec.toInt_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.zero_mod]

/-- **The unit computes what the ISA model says**, for all operands, also for a division by zero and for the overflow
    of a signed division. -/
theorem compute_eq (f3 : BitVec 3) (w : Bool) (h : w = true → f3 ≠ 1#3 ∧ f3 ≠ 2#3 ∧ f3 ≠ 3#3) (a b : BitVec 64) :
    compute f3 w a b = model f3 w a b := by
  have hf : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 2#3 ∨ f3 = 3#3 ∨ f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3 := by
    clear h; revert f3; decide
  have hz : (b == 0#64) = decide (b.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  cases w
  · clear h
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact low_product a b
    · exact (high_eq true true a b (mul_rounds _ _)).trans (Stage3Spec.eval_eq_spec .mulh a b).symm
    · exact (high_eq true false a b (mul_rounds _ _)).trans (Stage3Spec.eval_eq_spec .mulhsu a b).symm
    · refine (high_eq false false a b (mul_rounds _ _)).trans ?_
      show BitVec.ofInt 64 ((a.toNat : Int) * (b.toNat : Int) / 2 ^ 64) = BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)
      rw [Nat.shiftRight_eq_div_pow, ← BitVec.ofInt_natCast]; rfl
    · refine (quot_unit true a b).trans ((Stage3Spec.eval_eq_spec .div a b).trans ?_).symm
      show (if b.toNat = 0 then _ else _) = BitVec.ofInt 64 (if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt)
      simp only [toInt_zero]; split <;> rfl
    · refine (quot_unit false a b).trans ?_
      show BitVec.ofInt 64 (if (b.toNat : Int) = 0 then -1 else (a.toNat : Int).tdiv b.toNat) =
        if b == 0#64 then 0xFFFFFFFFFFFFFFFF#64 else BitVec.ofNat 64 (a.toNat / b.toNat)
      rw [hz]
      by_cases h0 : b.toNat = 0
      · rw [ite_eq_left (by omega), decide_eq_true h0]; rfl
      · rw [ite_eq_right (by omega), decide_eq_false h0, ← Int.ofNat_tdiv, BitVec.ofInt_natCast]; rfl
    · refine (rem_eq true a b).trans ((Stage3Spec.eval_eq_spec .rem a b).trans ?_).symm
      show (if b.toNat = 0 then _ else _) = BitVec.ofInt 64 (a.toInt.tmod b.toInt)
      split
      · next h0 => rw [(toInt_zero b).mpr h0, Int.tmod_zero, BitVec.ofInt_toInt]
      · rfl
    · refine (rem_eq false a b).trans ?_
      show BitVec.ofInt 64 ((a.toNat : Int).tmod b.toNat) = if b == 0#64 then a else BitVec.ofNat 64 (a.toNat % b.toNat)
      rw [hz, ← Int.ofNat_tmod, BitVec.ofInt_natCast]
      by_cases h0 : b.toNat = 0
      · rw [h0, Nat.mod_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
      · rw [decide_eq_false h0]; rfl
  · have hw := h rfl
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show ((rounds (mulStep _) 64 (0#64, _)).2.extractLsb' 0 32).signExtend 64 = _
      rw [low_product]
      refine congrArg (BitVec.signExtend 64) (BitVec.eq_of_toNat_eq ?_)
      show (((a.extractLsb' 0 32).zeroExtend 64 * (b.extractLsb' 0 32).zeroExtend 64).extractLsb' 0 32).toNat = _
      generalize a.extractLsb' 0 32 = x
      generalize b.extractLsb' 0 32 = y
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega), Nat.shiftRight_zero,
        Nat.mod_mod_of_dvd _ (by decide)]
    · exact absurd rfl hw.1
    · exact absurd rfl hw.2.1
    · exact absurd rfl hw.2.2
    · refine (congrArg (fun x : BitVec 64 => (x.extractLsb' 0 32).signExtend 64)
        (quot_unit true (operand true true a) (operand true true b))).trans ?_
      refine (low_word _).trans ((Stage3Spec.eval_eq_spec .divw a b).trans ?_).symm
      rw [value_word, value_word]
      simp only [Stage3Spec.mulDivSpec, ↓reduceIte, toInt_zero]
      split <;> rfl
    · refine (congrArg (fun x : BitVec 64 => (x.extractLsb' 0 32).signExtend 64)
        (quot_unit false (operand true false a) (operand true false b))).trans ?_
      refine (low_word _).trans ((Stage3Spec.eval_eq_spec .divuw a b).trans ?_).symm
      rw [value_word, value_word]
      simp only [Stage3Spec.mulDivSpec, Bool.false_eq_true, ↓reduceIte, Int.natCast_eq_zero]
      split
      · rfl
      · rw [← Int.ofNat_tdiv, BitVec.ofInt_natCast]
    · refine (congrArg (fun x : BitVec 64 => (x.extractLsb' 0 32).signExtend 64)
        (rem_eq true (operand true true a) (operand true true b))).trans ?_
      refine (low_word _).trans ((Stage3Spec.eval_eq_spec .remw a b).trans ?_).symm
      rw [value_word, value_word]
      simp only [Stage3Spec.mulDivSpec, ↓reduceIte]
      split
      · next h0 => rw [(toInt_zero _).mpr h0, Int.tmod_zero, BitVec.ofInt_toInt]
      · rfl
    · refine (congrArg (fun x : BitVec 64 => (x.extractLsb' 0 32).signExtend 64)
        (rem_eq false (operand true false a) (operand true false b))).trans ?_
      refine (low_word _).trans ((Stage3Spec.eval_eq_spec .remuw a b).trans ?_).symm
      rw [value_word, value_word]
      simp only [Stage3Spec.mulDivSpec, Bool.false_eq_true, ↓reduceIte]
      rw [← Int.ofNat_tmod, BitVec.ofInt_natCast]
      split
      · next h0 => rw [h0, Nat.mod_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rfl

end PhysProofSoC.MulDiv
