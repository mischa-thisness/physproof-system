import PhysProofSoC.Core64Mem

/-!
# PhysProofSoC.Core64Unit — memory protection looks at units of four bytes

The model asks the PMP entries about every byte of an access. No entry can tell the four bytes of an aligned word apart, so the
processor asks only about the words that the access touches, which are at most three. This file proves that both give the
same answer and the same value for `mtval`.
-/

namespace PhysProofSoC.Core64

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

/-- The address of the word `k` words after the one that holds `a`. -/
def unitAt (a : BitVec 64) (k : Nat) : BitVec 64 := (a.extractLsb' 2 62 + BitVec.ofNat 62 k) ++ 0#2

theorem unitAt_toNat (a : BitVec 64) (k : Nat) : (unitAt a k).toNat = (a.toNat / 4 + k) % 2 ^ 62 * 4 := by
  have h : (unitAt a k).toNat = (a.extractLsb' 2 62 + BitVec.ofNat 62 k).toNat <<< 2 ||| 0 := BitVec.toNat_append _ _
  rw [h, Nat.or_zero, Nat.shiftLeft_eq, BitVec.toNat_add, toNat_part, BitVec.toNat_ofNat]
  have := a.isLt
  omega

theorem unitAt_bit (a : BitVec 64) {i : Nat} (h : 2 ≤ i) : (unitAt a 0).getLsbD i = a.getLsbD i := by
  have e : unitAt a 0 = a.extractLsb' 2 62 ++ 0#2 := by
    unfold unitAt; rw [show BitVec.ofNat 62 0 = 0#62 from rfl, BitVec.add_zero]
  rw [e, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have h1 : ¬ i < 2 := by omega
  simp only [h1, ↓reduceIte, decide_false, Bool.cond_false]
  by_cases h2 : i - 2 < 62
  · simp only [h2, decide_true, Bool.true_and]; rw [show 2 + (i - 2) = i from by omega]
  · simp only [h2, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge a i (by omega)).symm

theorem masked_unit (a c m : BitVec 64) (h0 : m.getLsbD 0 = true) (h1 : m.getLsbD 1 = true) :
    (a ^^^ c) &&& ~~~m = (unitAt a 0 ^^^ c) &&& ~~~m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not]
  by_cases h : 2 ≤ i
  · rw [unitAt_bit a h]
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [h0]; simp
    · rw [h1]; simp

/-- An entry matches all bytes of a word or none. -/
theorem pmpEntryMatch_unit (cfg : BitVec 8) (prev cur a : BitVec 64) :
    pmpEntryMatch cfg prev cur a = pmpEntryMatch cfg prev cur (unitAt a 0) := by
  have hu := unitAt_toNat a 0
  have ha := a.isLt
  have s (x : BitVec 64) : (x <<< 2).toNat = x.toNat * 4 % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have lo : decide (prev <<< 2 ≤ a) = decide (prev <<< 2 ≤ unitAt a 0) := by
    simp only [BitVec.le_def, s, hu, decide_eq_decide]; omega
  have hi : decide (a < cur <<< 2) = decide (unitAt a 0 < cur <<< 2) := by
    simp only [BitVec.lt_def, s, hu, decide_eq_decide]; omega
  have nap : napotMatch cur a = napotMatch cur (unitAt a 0) := by
    unfold napotMatch; dsimp only
    rw [masked_unit a (cur <<< 2) (((cur ^^^ (cur + 1#64)) <<< 2) ||| 3#64) (by simp) (by simp)]
  unfold pmpEntryMatch; dsimp only
  rw [lo, hi, nap, masked_unit a (cur <<< 2) 3#64 (by decide) (by decide)]

theorem pmpAllow8_unit (st : Stage3State) (p : BitVec 2) (a : BitVec 64) (m : BitVec 8) :
    pmpAllow8 st p a m = pmpAllow8 st p (unitAt a 0) m := by
  unfold pmpAllow8 pmpAllow8Raw; dsimp only
  simp only [← pmpEntryMatch_unit]

/-- Byte `i` of the access lies in the word `(a mod 4 + i) / 4`. -/
theorem unit_of_byte (a : BitVec 64) {i : Nat} (hi : i < 8) :
    unitAt (a + BitVec.ofNat 64 i) 0 = unitAt a ((a.toNat % 4 + i) / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [unitAt_toNat, unitAt_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt
  omega

/-- The start of a later word, from the address of the access. -/
theorem unit_start (a : BitVec 64) {i j : Nat} (hi : i < 8) (h : a.toNat % 4 + i = 4 * j) :
    a + BitVec.ofNat 64 i = unitAt a j := by
  apply BitVec.eq_of_toNat_eq
  rw [unitAt_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt
  omega

/-- What the processor finds out about an access of `n + 1` bytes: the answers for the words that it touches. -/
def unitsAllow (f : BitVec 64 → Bool) (a : BitVec 64) (n : Nat) : Bool :=
  f (unitAt a 0) && (decide (a.toNat % 4 + n < 4) || f (unitAt a 1)) && (decide (a.toNat % 4 + n < 8) || f (unitAt a 2))

/-- The first byte in the word after the first one that is refused. -/
def unitsFault (f : BitVec 64 → Bool) (a : BitVec 64) (n : Nat) : BitVec 64 :=
  if !f (unitAt a 0) then a else
  if !decide (a.toNat % 4 + n < 4) && !f (unitAt a 1) then unitAt a 1 else
  if !decide (a.toNat % 4 + n < 8) && !f (unitAt a 2) then unitAt a 2 else a

theorem mod4_cases (a : BitVec 64) : a.toNat % 4 = 0 ∨ a.toNat % 4 = 1 ∨ a.toNat % 4 = 2 ∨ a.toNat % 4 = 3 := by omega

section
variable {f : BitVec 64 → Bool} (hf : ∀ a, f a = f (unitAt a 0)) (a : BitVec 64)
include hf

theorem byte_unit {i : Nat} (hi : i < 8) : f (a + BitVec.ofNat 64 i) = f (unitAt a ((a.toNat % 4 + i) / 4)) := by
  rw [hf, unit_of_byte a hi]

theorem bytes_units :
    f a = unitsAllow f a 0 ∧ (f a && f (a + 1#64)) = unitsAllow f a 1 ∧
    (f a && f (a + 1#64) && f (a + 2#64) && f (a + 3#64)) = unitsAllow f a 3 ∧
    (f a && f (a + 1#64) && f (a + 2#64) && f (a + 3#64) && f (a + 4#64) && f (a + 5#64) && f (a + 6#64) &&
      f (a + 7#64)) = unitsAllow f a 7 := by
  have b1 := byte_unit hf a (i := 1) (by decide); have b2 := byte_unit hf a (i := 2) (by decide)
  have b3 := byte_unit hf a (i := 3) (by decide); have b4 := byte_unit hf a (i := 4) (by decide)
  have b5 := byte_unit hf a (i := 5) (by decide); have b6 := byte_unit hf a (i := 6) (by decide)
  have b7 := byte_unit hf a (i := 7) (by decide)
  rw [b1, b2, b3, b4, b5, b6, b7, hf a]
  unfold unitsAllow
  rcases mod4_cases a with h | h | h | h <;> rw [h] <;>
    generalize f (unitAt a 0) = x <;> simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceLT, decide_true, decide_false,
      Bool.true_or, Bool.false_or, Bool.and_true] <;>
    generalize f (unitAt a 1) = y <;> generalize f (unitAt a 2) = z <;> revert x y z <;> decide

theorem fault_units {n : Nat} (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    a + BitVec.ofNat 64 (((List.range (n + 1)).find? fun i => !f (a + BitVec.ofNat 64 i)).getD 0) = unitsFault f a n := by
  have b0 : f (a + 0#64) = f (unitAt a 0) := by rw [BitVec.add_zero]; exact hf a
  have b1 := byte_unit hf a (i := 1) (by decide); have b2 := byte_unit hf a (i := 2) (by decide)
  have b3 := byte_unit hf a (i := 3) (by decide); have b4 := byte_unit hf a (i := 4) (by decide)
  have b5 := byte_unit hf a (i := 5) (by decide); have b6 := byte_unit hf a (i := 6) (by decide)
  have b7 := byte_unit hf a (i := 7) (by decide)
  have z : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have r1 : List.range 1 = [0] := by decide
  have r2 : List.range 2 = [0, 1] := by decide
  have r4 : List.range 4 = [0, 1, 2, 3] := by decide
  have r8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have u (i j : Nat) (hi : i < 8) (h : a.toNat % 4 + i = 4 * j) := unit_start a hi h
  unfold unitsFault
  rcases mod4_cases a with h | h | h | h <;> rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceAdd, r1, r2, r4, r8, List.find?, b0, b1, b2, b3, b4, b5, b6, b7, h, Nat.reduceDiv, Nat.reduceLT,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and] <;>
    cases f (unitAt a 0) <;> cases f (unitAt a 1) <;> cases f (unitAt a 2) <;>
    simp only [Bool.not_true, Bool.not_false, Option.getD, z, Bool.false_eq_true, ↓reduceIte] <;>
    first | rfl | exact u _ _ (by decide) (by rw [h])
end

end PhysProofSoC.Core64
