import PhysProofSoC.RtlIr
import PhysProofSoC.Mac61Tile

/-!
# PhysProofSoC.Mac61Ir — the emitted MAC unit computes `hwMac61`

`pp_mac61_unit` is printed from `RtlIr.mac61DatapathModule`. The theorems here are about that syntax
tree, under the semantics `evalWires`: for all 64-bit inputs its outputs are `hwMac61` and the result
of the tag comparison. With `Mac61Tile.hwMac61_eq_wcMac61` the tag is the Wegman-Carter tag of `isa/`.

Not covered: the printer that turns the syntax tree into Verilog text, and the constant keys of the
wrapper `tt_um_physproof_guard`.
-/

namespace PhysProofSoC.Mac61Ir

open PhysProofSoC.RtlIr PhysProofSoC.Mac61Tile

/-- 128-bit wire value holding a 64-bit word. -/
private abbrev z (x : BitVec 64) : BitVec 128 := x.zeroExtend 128

private theorem maskNat (x : BitVec 128) (w : Nat) (m : BitVec 128) (hm : m.toNat = 2 ^ w - 1) :
    (x &&& m).toNat = x.toNat % 2 ^ w := by
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
private theorem mask64 (x : BitVec 128) : x &&& widthMask 64 = z (x.setWidth 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat x 64 _ (by decide)]
  simp only [z, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega
private theorem mask128 (x : BitVec 128) : x &&& widthMask 128 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat x 128 _ (by decide)]; exact Nat.mod_eq_of_lt x.isLt
private theorem sw_z (x : BitVec 64) : (z x).setWidth 64 = x := by simp [z]
private theorem cP : (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64) = z P61_BV64 := by decide
private theorem z_and (a b : BitVec 64) : (z a &&& z b).setWidth 64 = a &&& b := by simp [z]
private theorem z_add (a b : BitVec 64) : (z a + z b).setWidth 64 = a + b := by
  rw [BitVec.setWidth_add _ _ (by decide), sw_z, sw_z]
private theorem z_sub (a b : BitVec 64) : (z a - z b).setWidth 64 = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [z, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.zeroExtend]
  have := a.isLt; have := b.isLt; omega
private theorem z_shr (a : BitVec 64) (k : Nat) : (z a >>> k).setWidth 64 = a >>> k := by
  apply BitVec.eq_of_toNat_eq
  simp only [z, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.zeroExtend]
  have h := a.isLt
  have h2 : a.toNat >>> k ≤ a.toNat := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^128 by omega), Nat.mod_eq_of_lt (by omega)]
private theorem lo (p : BitVec 128) : ((p >>> 0) &&& widthMask (60 - 0 + 1)).setWidth 64 = (p.extractLsb' 0 61).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, maskNat _ 61 _ (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
private theorem hi (p : BitVec 128) : ((p >>> 61) &&& widthMask (124 - 61 + 1)).setWidth 64 = (p.extractLsb' 61 64).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, maskNat _ 64 _ (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
private theorem le_z (a b : BitVec 64) : (z a ≤ z b) = (a ≤ b) := by
  simp only [z, BitVec.le_def, BitVec.toNat_setWidth, BitVec.zeroExtend]
  have := a.isLt; have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem finalMux (a : BitVec 64) :
    (if ((if P61_BV64 ≤ a then 1#128 else 0#128) &&& widthMask 1) != 0#128 then z a - z P61_BV64 else z a).setWidth 64 =
    (if P61_BV64 ≤ a then a - P61_BV64 else a) := by
  have b1 : ((1#128 &&& widthMask 1) != 0#128) = true := by decide
  have b0 : ((0#128 &&& widthMask 1) != 0#128) = false := by decide
  by_cases h : P61_BV64 ≤ a
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left b1, z_sub]
  · rw [ite_eq_right h, ite_eq_right h, b0, ite_eq_right (by decide), sw_z]

/-- The `tag_out` wire of the emitted `pp_mac61_unit` is `hwMac61` of the three 64-bit inputs. -/
theorem ir_mac61_tag_eq_hwMac61 (env : String → BitVec 128) (k1 k2 msg : BitVec 64)
    (h1 : env "k1" = k1.zeroExtend 128) (h2 : env "k2" = k2.zeroExtend 128)
    (hm : env "msg" = msg.zeroExtend 128) :
    evalWires env mac61DatapathModule.wires "tag_out" = (hwMac61 k1 k2 msg).zeroExtend 128 := by
  change env "k1" = z k1 at h1
  change env "k2" = z k2 at h2
  change env "msg" = z msg at hm
  change _ = z (hwMac61 k1 k2 msg)
  have hW :
      let k1m := (env "k1" &&& (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64)) &&& widthMask 64
      let k2m := (env "k2" &&& (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64)) &&& widthMask 64
      let mm  := (env "msg" &&& (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64)) &&& widthMask 64
      let p := ((k1m &&& widthMask 128) * (mm &&& widthMask 128) + (k2m &&& widthMask 128)) &&& widthMask 128
      let lo1 := ((p >>> 0) &&& widthMask (60 - 0 + 1)) &&& widthMask 64
      let hi1 := ((p >>> 61) &&& widthMask (124 - 61 + 1)) &&& widthMask 64
      let s1 := (lo1 + hi1) &&& widthMask 64
      let lo2 := (s1 &&& (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64)) &&& widthMask 64
      let hi2 := (s1 >>> 61) &&& widthMask 64
      let s2 := (lo2 + hi2) &&& widthMask 64
      let ge := (if (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64) <= s2 then 1#128 else 0#128) &&& widthMask 1
      evalWires env mac61DatapathModule.wires "tag_out" =
        (if ge != 0#128 then s2 - (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64) else s2) &&& widthMask 64 := rfl
  dsimp only at hW
  rw [hW, h1, h2, hm, cP]
  simp only [mask64, mask128, z_and]
  simp only [lo, hi, z_add, z_shr, le_z]
  exact congrArg z (finalMux _)

/-- The `verify_ok` wire is 1 if the tag equals the expected tag, and 0 otherwise. -/
theorem ir_mac61_verify_ok (env : String → BitVec 128) (k1 k2 msg t : BitVec 64)
    (h1 : env "k1" = k1.zeroExtend 128) (h2 : env "k2" = k2.zeroExtend 128)
    (hm : env "msg" = msg.zeroExtend 128) (ht : env "expected_tag" = t.zeroExtend 128) :
    evalWires env mac61DatapathModule.wires "verify_ok" = if hwMac61 k1 k2 msg = t then 1#128 else 0#128 := by
  have hv : evalWires env mac61DatapathModule.wires "verify_ok" =
      (if evalWires env mac61DatapathModule.wires "tag_out" == env "expected_tag" then 1#128 else 0#128) &&& widthMask 1 := rfl
  have inj : ∀ a b : BitVec 64, (z a == z b) = (a == b) := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · have hn : z a ≠ z b := fun he => h (by rw [← sw_z a, he, sw_z])
      rw [beq_false_of_ne hn, beq_false_of_ne h]
  rw [hv, ir_mac61_tag_eq_hwMac61 env k1 k2 msg h1 h2 hm, ht]
  change (if (z _ == z _) = true then _ else _) &&& _ = _
  rw [inj]
  by_cases h : hwMac61 k1 k2 msg = t
  · subst h; simp; decide
  · rw [beq_false_of_ne h]; simp [h]

/-- The hypotheses can be met: with `k1 = 7`, `k2 = 13`, `msg = 42` the unit accepts the tag 307. -/
theorem ir_mac61_accepts_example :
    evalWires
      (fun n => if n = "k1" then 7 else if n = "k2" then 13 else if n = "msg" then 42 else
        if n = "expected_tag" then 307 else 0)
      mac61DatapathModule.wires "verify_ok" = 1#128 := by
  rw [ir_mac61_verify_ok _ 7 13 42 307 rfl rfl rfl rfl]
  decide

end PhysProofSoC.Mac61Ir
