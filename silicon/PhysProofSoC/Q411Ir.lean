import PhysProofSoC.RtlIr
import PhysProofSoC.Q411MacTile

/-!
# The printed `Q4.11` multiply-accumulate tile computes signed sums (`SOC-015`)

`Q411MacTile` proves facts about sums of products of integers. The theorems here connect those sums
to the syntax trees from which `pp_q411_mul16` and `pp_q411_mac_ctrl` are printed:

* `ir_q411_mul16_signed`: the multiplier's output is the signed product, for all operand pairs;
* `ir_q411_tile_step`: one step of the tile adds the signed product to the accumulator;
* `ir_q411_tile_exact`: after at most 4,096 steps from zero, the accumulator is `macSplitK1` of the
  operands, with no overflow.

`unsigned_mul16_wrong` records why this file exists: until 2026-12-26 the printed multiplier was
unsigned, and wrong for almost every product with a negative factor.

Not covered: the printer that turns the syntax trees into Verilog text, and the hand-written wrapper
`pp_q411_mac_tile`, which only connects the two modules (`tileStep` models that connection). The tile
returns the 64-bit sum. Scaling and saturation (`finalizeQ411`) are not part of the circuit.
-/

namespace PhysProofSoC.Q411Ir

open PhysProofSoC.RtlIr PhysProofSoC.Q411MacTile

/-- Input wires of the multiplier. -/
def mulEnv (w x : BitVec 16) : String → BitVec 128 :=
  fun n => if n = "w_q411" then w.setWidth 128 else if n = "x_q411" then x.setWidth 128 else 0

/-- The `prod_w` output of the printed multiplier. -/
def mulOut (w x : BitVec 16) : BitVec 128 :=
  evalWires (mulEnv w x) q411Mul16Module.wires "prod_w"

private theorem maskNat (x : BitVec 128) (w : Nat) (hm : (widthMask w).toNat = 2 ^ w - 1) :
    (x &&& widthMask w).toNat = x.toNat % 2 ^ w := by
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

/-- The sign bit of an operand, as the circuit reads it. -/
private theorem signBit (w : BitVec 16) :
    ((w.setWidth 128 >>> 15) &&& widthMask (15 - 15 + 1)).toNat = w.toNat / 32768 := by
  rw [maskNat _ 1 (by decide), BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
      Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

private theorem ne_zero_iff (x : BitVec 128) : ((x != 0#128) = true) ↔ x.toNat ≠ 0 := by
  rw [bne_iff_ne]
  exact not_congr BitVec.toNat_eq.symm.symm

/-- A correction term: the other operand if this one is negative, and zero otherwise. -/
private theorem fixTerm (w x : BitVec 16) :
    ((if ((w.setWidth 128 >>> 15) &&& widthMask (15 - 15 + 1)) != 0#128 then x.setWidth 128
      else BitVec.ofNat 128 0 &&& widthMask 16) &&& widthMask 16).toNat =
    if 32768 ≤ w.toNat then x.toNat else 0 := by
  have hw := w.isLt
  have hx := x.isLt
  have hs := signBit w
  by_cases h : 32768 ≤ w.toNat
  · rw [ite_eq_left ((ne_zero_iff _).2 (by omega)), ite_eq_left h, maskNat _ 16 (by decide),
        BitVec.toNat_setWidth]
    omega
  · rw [ite_eq_right (fun hc => (ne_zero_iff _).1 hc (by omega)), ite_eq_right h]
    decide

/-- **The printed multiplier is signed.** For every pair of 16-bit operands, `prod_w` is the product
    of the operands read as two's-complement numbers, in 64 bits. -/
theorem ir_q411_mul16_signed (w x : BitVec 16) :
    mulOut w x = (BitVec.ofInt 64 (w.toInt * x.toInt)).setWidth 128 := by
  have hW :
      let W := w.setWidth 128
      let X := x.setWidth 128
      let sw := (W >>> 15) &&& widthMask (15 - 15 + 1)
      let sx := (X >>> 15) &&& widthMask (15 - 15 + 1)
      let p := (W * X) &&& widthMask 32
      let fx := (if sw != 0#128 then X else BitVec.ofNat 128 0 &&& widthMask 16) &&& widthMask 16
      let fw := (if sx != 0#128 then W else BitVec.ofNat 128 0 &&& widthMask 16) &&& widthMask 16
      let f := (fx + fw) &&& widthMask 17
      let both := (sw &&& sx) &&& widthMask 1
      mulOut w x = (p + both <<< 32 - f <<< 16) &&& widthMask 64 := rfl
  dsimp only at hW
  rw [hW]
  have hw := w.isLt
  have hx := x.isLt
  have hP : w.toNat * x.toNat ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  -- the five wires, as numbers
  have hp : ((w.setWidth 128 * x.setWidth 128) &&& widthMask 32).toNat = w.toNat * x.toNat := by
    rw [maskNat _ 32 (by decide), BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show w.toNat < 2 ^ 128 by omega),
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 by omega)]
    omega
  have hfx := fixTerm w x
  have hfw := fixTerm x w
  have hsw := signBit w
  have hsx := signBit x
  generalize ((w.setWidth 128 * x.setWidth 128) &&& widthMask 32) = p at hp ⊢
  generalize ((if ((w.setWidth 128 >>> 15) &&& widthMask (15 - 15 + 1)) != 0#128 then x.setWidth 128
      else BitVec.ofNat 128 0 &&& widthMask 16) &&& widthMask 16) = fx at hfx ⊢
  generalize ((if ((x.setWidth 128 >>> 15) &&& widthMask (15 - 15 + 1)) != 0#128 then w.setWidth 128
      else BitVec.ofNat 128 0 &&& widthMask 16) &&& widthMask 16) = fw at hfw ⊢
  generalize ((w.setWidth 128 >>> 15) &&& widthMask (15 - 15 + 1)) = sw at hsw ⊢
  generalize ((x.setWidth 128 >>> 15) &&& widthMask (15 - 15 + 1)) = sx at hsx ⊢
  have hf : ((fx + fw) &&& widthMask 17).toNat = fx.toNat + fw.toNat := by
    rw [maskNat _ 17 (by decide), BitVec.toNat_add]
    split at hfx <;> split at hfw <;> omega
  have hboth : ((sw &&& sx) &&& widthMask 1).toNat =
      if 32768 ≤ w.toNat ∧ 32768 ≤ x.toNat then 1 else 0 := by
    have h1 : sw = if 32768 ≤ w.toNat then 1#128 else 0#128 := by
      apply BitVec.eq_of_toNat_eq; split <;> simp <;> omega
    have h2 : sx = if 32768 ≤ x.toNat then 1#128 else 0#128 := by
      apply BitVec.eq_of_toNat_eq; split <;> simp <;> omega
    rw [h1, h2]
    by_cases c1 : 32768 ≤ w.toNat <;> by_cases c2 : 32768 ≤ x.toNat <;> simp [c1, c2] <;> decide
  generalize ((fx + fw) &&& widthMask 17) = f at hf ⊢
  generalize ((sw &&& sx) &&& widthMask 1) = both at hboth ⊢
  -- the signed product, expanded
  have hwi : w.toInt = if 32768 ≤ w.toNat then (w.toNat : Int) - 65536 else w.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> split <;> omega
  have hxi : x.toInt = if 32768 ≤ x.toNat then (x.toNat : Int) - 65536 else x.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> split <;> omega
  have hz : w.toInt * x.toInt = (w.toNat * x.toNat : Nat) + (both.toNat : Int) * 4294967296
      - (f.toNat : Int) * 65536 := by
    rw [hwi, hxi, hf, hfx, hfw, hboth, Int.natCast_mul]
    by_cases c1 : 32768 ≤ w.toNat <;> by_cases c2 : 32768 ≤ x.toNat <;>
      simp only [c1, c2, ite_true, ite_false, and_self, and_true, and_false, Int.sub_mul,
        Int.mul_sub] <;> omega
  have hbl : both.toNat ≤ 1 := by rw [hboth]; split <;> omega
  have hfl : f.toNat < 131072 := by
    rw [hf]; split at hfx <;> split at hfw <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [maskNat _ 64 (by decide), BitVec.toNat_setWidth, BitVec.toNat_ofInt, hz, ← hp,
      BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have := p.isLt
  rw [← hp] at hP
  omega

/-- One step of the tile: the multiplier's output goes to `prod_in` of the printed accumulator.
    This connection models the wrapper `pp_q411_mac_tile`. The control inputs `ctl` are arbitrary. -/
def tileStep (ctl : String → BitVec 128) (acc : BitVec 64) (w x : BitVec 16) : BitVec 64 :=
  (evalWires
    (fun n => if n = "prod_in" then mulOut w x else if n = "acc_in" then acc.setWidth 128 else ctl n)
    q411MacTileModule.wires "acc_next").setWidth 64

/-- **One step adds the signed product**, whatever the control inputs are. -/
theorem ir_q411_tile_step (ctl : String → BitVec 128) (acc : BitVec 64) (w x : BitVec 16) :
    tileStep ctl acc w x = acc + BitVec.ofInt 64 (w.toInt * x.toInt) := by
  have h : tileStep ctl acc w x = ((acc.setWidth 128 + mulOut w x) &&& widthMask 64).setWidth 64 := rfl
  rw [h, ir_q411_mul16_signed]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, maskNat _ 64 (by decide), BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := acc.isLt
  have := (BitVec.ofInt 64 (w.toInt * x.toInt)).isLt
  omega

/-- The accumulator after the tile has processed a list of operand pairs. -/
def tileRun (ctl : String → BitVec 128) (acc : BitVec 64) : List (BitVec 16 × BitVec 16) → BitVec 64
  | [] => acc
  | (w, x) :: rest => tileRun ctl (tileStep ctl acc w x) rest

/-- The operand pairs as signed integers. -/
def signedPairs (xs : List (BitVec 16 × BitVec 16)) : List (Int × Int) :=
  xs.map fun p => (p.1.toInt, p.2.toInt)

/-- For a list of any length, the accumulator is the signed sum of products modulo `2^64`. -/
theorem ir_q411_tile_sum (ctl : String → BitVec 128) :
    ∀ (xs : List (BitVec 16 × BitVec 16)) (acc : BitVec 64),
      tileRun ctl acc xs = acc + BitVec.ofInt 64 (macSum (signedPairs xs))
  | [], acc => by simp [tileRun, signedPairs, macSum]
  | (w, x) :: rest, acc => by
    rw [tileRun, ir_q411_tile_sum ctl rest, ir_q411_tile_step, BitVec.add_assoc, ← BitVec.ofInt_add]
    rfl

/-- Each product of two 16-bit operands is at most `2^30` in size. -/
private theorem product_bound (w x : BitVec 16) :
    -1073741824 ≤ w.toInt * x.toInt ∧ w.toInt * x.toInt ≤ 1073741824 := by
  have hw1 := BitVec.toInt_lt (x := w)
  have hw2 := BitVec.le_toInt (x := w)
  have hx1 := BitVec.toInt_lt (x := x)
  have hx2 := BitVec.le_toInt (x := x)
  have h : (w.toInt * x.toInt).natAbs ≤ 32768 * 32768 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem macSum_bound : ∀ xs : List (BitVec 16 × BitVec 16),
    -(1073741824 * (xs.length : Int)) ≤ macSum (signedPairs xs) ∧
      macSum (signedPairs xs) ≤ 1073741824 * (xs.length : Int)
  | [] => by simp [signedPairs, macSum]
  | (w, x) :: rest => by
    have h1 := product_bound w x
    have h2 := macSum_bound rest
    have h3 : macSum (signedPairs ((w, x) :: rest)) =
        w.toInt * x.toInt + macSum (signedPairs rest) := rfl
    rw [h3, List.length_cons]
    omega

/-- **The tile computes the sum that `Q411MacTile` reasons about.** Started from zero, after at most
    4,096 operand pairs, the accumulator read as a signed number is `macSplitK1` of the signed
    operands, exactly. With `q411_splitK8_eq_splitK1` the order and grouping of the pairs do not
    matter. -/
theorem ir_q411_tile_exact (ctl : String → BitVec 128) (xs : List (BitVec 16 × BitVec 16))
    (hLen : xs.length ≤ 4096) :
    (tileRun ctl 0#64 xs).toInt = macSplitK1 (signedPairs xs) := by
  have hb := macSum_bound xs
  rw [ir_q411_tile_sum, BitVec.zero_add, macSplitK1_eq_macSum, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The multiplier that was printed until 2026-12-26: `{48'd0, w_q411} * {48'd0, x_q411}`. -/
def unsignedMulExpr : RtlExpr :=
  .mul (.zext 48 (.wire "w_q411")) (.zext 48 (.wire "x_q411"))

/-- Negative control: that multiplier gives `65535` for `-1 * 1`, and the present one gives `-1`. -/
theorem unsigned_mul16_wrong :
    (evalExpr (mulEnv (-1) 1) unsignedMulExpr &&& widthMask 64) = 65535#128 ∧
    (mulOut (-1) 1).setWidth 64 = BitVec.ofInt 64 (-1) := by
  decide

/-- The tile gives a negative sum on a short example: `-1 * 1 + 2048 * -2048 + 3 * 5`. -/
theorem ir_q411_tile_example :
    (tileRun (fun _ => 0) 0#64 [(-1, 1), (2048, -2048), (3, 5)]).toInt = -4194290 := by
  decide

end PhysProofSoC.Q411Ir
