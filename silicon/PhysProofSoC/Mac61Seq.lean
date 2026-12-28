import PhysProofSoC.RtlIr
import PhysProofSoC.Mac61Tile

/-!
# PhysProofSoC.Mac61Seq — Verified Multi-Cycle $\mathbb{F}_{2^{61}-1}$ Hardware MAC (`pp_mac61_seq`)

Implements and mechanically verifies a 4-limb 16-bit Horner shift-add + Mersenne `2^61 - 1` fold
multi-cycle MAC unit (`mac61SeqModule`, emitted as `pp_mac61_seq`):

- **Handshake:** `start` / `busy` / `done` / `tag_out` / `verify_ok`.
- **Schedule (6 clock edges from any initial state):**
  - Clock 0 (`start = 1`): loads `step <= 1`, `acc <= 0`, `done_reg <= 0` (`busy = 1, done = 0`).
  - Clocks 1..4 (`start = 0`, `step = 1..4`): processes the four 16-bit limbs of `msg & P61`
    MSB-first (`[63:48]`, `[47:32]`, `[31:16]`, `[15:0]`), folding `(acc << 16) + k1_m * limb`
    modulo `P61 = 2^61 - 1` into `< 2^61 + 2^18` on every cycle (`busy = 1, done = 0`).
  - Clock 5 (`start = 0`, `step = 5`): adds `k2 & P61`, folds once, and performs the branchless
    conditional subtraction of `P61`, entering `step = 0`, `done_reg = 1` (`busy = 0, done = 1`,
    `tag_out = Mac61Tile.hwMac61 k1 k2 msg`, `verify_ok = (tag_out == expected_tag)`).
- **Theorems (`0 sorry`, `0 native_decide`, `⊆ {propext, Classical.choice, Quot.sound}`):**
  1. `ir_mac61_seq_outputs` & `ir_mac61_seq_step`: bit-exact 1-cycle IR semantics equals pure model.
  2. `mac61_seq_correct`, `mac61_seq_eq_wcMac61`, `ir_mac61_seq_correct`: exactness from any state.
  3. `mac61_seq_latency_data_independent`, `mac61_seq_trace_data_independent`,
     `ir_mac61_seq_control_data_independent`: constant-time control trace independent of `k1, k2, msg`.
  4. `mac61_seq_positive_witness` & `mac61_seq_mutant_wrong`: positive witness & negative control.

**Honest limits:** `RtlIr.emitVerilogModule` (the Verilog-2005 pretty-printer) is not formally
verified; inputs `k1, k2, msg` must be held stable during steps 1..5; bits 61..63 of `k1, k2, msg`
are masked out identically to `Mac61Tile.hwMac61` (a caller must reject `msg >= P61`).
-/

namespace PhysProofSoC.Mac61Seq

open PhysProofISA.ItsCrypto
open PhysProofSoC.RtlIr
open PhysProofSoC.Mac61Tile

/-! ### Pure Multi-Cycle State Machine Model -/

/-- Architectural register state of `pp_mac61_seq`. -/
structure Mac61SeqState where
  step : BitVec 3
  acc  : BitVec 64
  done : Bool
  deriving DecidableEq, Repr

/-- Hardware reset state (`rst = 1`). -/
def mac61SeqReset : Mac61SeqState :=
  { step := 0#3, acc := 0#64, done := false }

/-- Active multiply-accumulate limb step (`step ∈ {1, 2, 3, 4}`). -/
def mac61SeqIsMulStep (step : BitVec 3) : Bool :=
  step == 1#3 || step == 2#3 || step == 3#3 || step == 4#3

/-- Busy output (`step ∈ {1, 2, 3, 4, 5}`). -/
def mac61SeqBusy (s : Mac61SeqState) : Bool :=
  mac61SeqIsMulStep s.step || s.step == 5#3

/-- Tag verification output (`done && acc == expectedTag`). -/
def mac61SeqVerifyOk (s : Mac61SeqState) (expectedTag : BitVec 64) : Bool :=
  s.done && (s.acc == expectedTag)

/-- Select the 16-bit limb of `msg_m` MSB-first across steps 1..4. -/
def mac61Limb (msg_m : BitVec 64) (step : BitVec 3) : BitVec 16 :=
  if step == 1#3 then msg_m.extractLsb' 48 16
  else if step == 2#3 then msg_m.extractLsb' 32 16
  else if step == 3#3 then msg_m.extractLsb' 16 16
  else msg_m.extractLsb' 0 16

/-- One Horner shift-add-and-fold step: `fold80((acc << 16) + k1_m * limb)`. -/
def mac61SeqMulStep (k1_m acc : BitVec 64) (limb : BitVec 16) : BitVec 64 :=
  let raw : BitVec 80 := (acc.zeroExtend 80 <<< 16) + (k1_m.zeroExtend 80 * limb.zeroExtend 80)
  let foldLo : BitVec 64 := (raw.extractLsb' 0 61).zeroExtend 64
  let foldHi : BitVec 64 := (raw.extractLsb' 61 19).zeroExtend 64
  foldLo + foldHi

/-- Final step (`step = 5`): add `k2_m`, single Mersenne fold, and canonical conditional subtract. -/
def mac61SeqFinalStep (k2_m acc : BitVec 64) : BitVec 64 :=
  let sum5 : BitVec 64 := acc + k2_m
  let s5Lo : BitVec 64 := sum5 &&& P61_BV64
  let s5Hi : BitVec 64 := sum5 >>> 61
  let s5Fold : BitVec 64 := s5Lo + s5Hi
  if P61_BV64 <= s5Fold then s5Fold - P61_BV64 else s5Fold

/-- Single-clock pure transition function of `pp_mac61_seq`. -/
def mac61SeqStep (s : Mac61SeqState) (start : Bool) (k1 k2 msg : BitVec 64) : Mac61SeqState :=
  let k1_m  := k1 &&& P61_BV64
  let k2_m  := k2 &&& P61_BV64
  let msg_m := msg &&& P61_BV64
  if start then
    { step := 1#3, acc := 0#64, done := false }
  else if mac61SeqIsMulStep s.step then
    { step := s.step + 1#3
    , acc  := mac61SeqMulStep k1_m s.acc (mac61Limb msg_m s.step)
    , done := false }
  else if s.step == 5#3 then
    { step := 0#3
    , acc  := mac61SeqFinalStep k2_m s.acc
    , done := true }
  else
    { step := 0#3, acc := s.acc, done := s.done }

/-- Run `mac61SeqStep` over a list of `start` strobes with held inputs `(k1, k2, msg)`. -/
def mac61SeqRun (s : Mac61SeqState) (k1 k2 msg : BitVec 64) : List Bool → Mac61SeqState
  | [] => s
  | st :: rest => mac61SeqRun (mac61SeqStep s st k1 k2 msg) k1 k2 msg rest

/-! ### Synthesizable `RtlIr.RtlModule` (`pp_mac61_seq`) -/

/-- Multi-cycle constant-time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC (`pp_mac61_seq`).
    Uses a single `61 x 16`-bit partial multiplier per cycle over 4 Horner steps plus 1 final
    Mersenne fold-and-subtract cycle, replacing the monolithic combinational `61 x 61` multiplier
    in `tt_um_physproof_guard`. -/
def mac61SeqModule : RtlModule :=
  { name := "pp_mac61_seq"
  , comments :=
      [ "PhysProof-SoC v0.5 — Multi-Cycle Constant-Time F_{2^61-1} Wegman-Carter MAC (4-limb 16-bit Horner)"
      , "Generated directly from Lean 4 verified IR (PhysProofSoC.Mac61Seq.mac61SeqModule)."
      , "Kernel theorems: ir_mac61_seq_correct (exact after start + 5 clocks), mac61_seq_latency_data_independent."
      ]
  , ports :=
      [ (.input,  { name := "clk",          width := 1 })
      , (.input,  { name := "rst",          width := 1 })
      , (.input,  { name := "start",        width := 1 })
      , (.input,  { name := "k1",           width := 64 })
      , (.input,  { name := "k2",           width := 64 })
      , (.input,  { name := "msg",          width := 64 })
      , (.input,  { name := "expected_tag", width := 64 })
      , (.output, { name := "busy",         width := 1 })
      , (.output, { name := "done",         width := 1 })
      , (.output, { name := "tag_out",      width := 64 })
      , (.output, { name := "verify_ok",    width := 1 })
      ]
  , regs :=
      [ { name := "step",     width := 3,  init := 0 }
      , { name := "acc",      width := 64, init := 0 }
      , { name := "done_reg", width := 1,  init := 0 }
      ]
  , wires :=
      [ { target := "k1_m",          width := 64, rhs := .bitAnd (.wire "k1")  (.const 64 0x1FFFFFFFFFFFFFFF) }
      , { target := "k2_m",          width := 64, rhs := .bitAnd (.wire "k2")  (.const 64 0x1FFFFFFFFFFFFFFF) }
      , { target := "msg_m",         width := 64, rhs := .bitAnd (.wire "msg") (.const 64 0x1FFFFFFFFFFFFFFF) }
      , { target := "is_s1",         width := 1,  rhs := .eq (.wire "step") (.const 3 1) }
      , { target := "is_s2",         width := 1,  rhs := .eq (.wire "step") (.const 3 2) }
      , { target := "is_s3",         width := 1,  rhs := .eq (.wire "step") (.const 3 3) }
      , { target := "is_s4",         width := 1,  rhs := .eq (.wire "step") (.const 3 4) }
      , { target := "is_s5",         width := 1,  rhs := .eq (.wire "step") (.const 3 5) }
      , { target := "is_mul_step",   width := 1
        , rhs := .bitOr (.bitOr (.wire "is_s1") (.wire "is_s2")) (.bitOr (.wire "is_s3") (.wire "is_s4")) }
      , { target := "limb3",         width := 16, rhs := .slice (.wire "msg_m") 63 48 }
      , { target := "limb2",         width := 16, rhs := .slice (.wire "msg_m") 47 32 }
      , { target := "limb1",         width := 16, rhs := .slice (.wire "msg_m") 31 16 }
      , { target := "limb0",         width := 16, rhs := .slice (.wire "msg_m") 15 0 }
      , { target := "limb_23",       width := 16, rhs := .mux (.wire "is_s3") (.wire "limb1") (.wire "limb0") }
      , { target := "limb_123",      width := 16, rhs := .mux (.wire "is_s2") (.wire "limb2") (.wire "limb_23") }
      , { target := "limb",          width := 16, rhs := .mux (.wire "is_s1") (.wire "limb3") (.wire "limb_123") }
      , { target := "k1_80",         width := 80, rhs := .zext 16 (.wire "k1_m") }
      , { target := "limb_80",       width := 80, rhs := .zext 64 (.wire "limb") }
      , { target := "prod_80",       width := 80, rhs := .mul (.wire "k1_80") (.wire "limb_80") }
      , { target := "acc_80",        width := 80, rhs := .zext 16 (.wire "acc") }
      , { target := "acc_shl",       width := 80, rhs := .shl (.wire "acc_80") 16 }
      , { target := "raw_80",        width := 80, rhs := .add (.wire "acc_shl") (.wire "prod_80") }
      , { target := "fold_lo",       width := 64, rhs := .zext 3 (.slice (.wire "raw_80") 60 0) }
      , { target := "fold_hi",       width := 64, rhs := .zext 45 (.slice (.wire "raw_80") 79 61) }
      , { target := "step_acc",      width := 64, rhs := .add (.wire "fold_lo") (.wire "fold_hi") }
      , { target := "sum5",          width := 64, rhs := .add (.wire "acc") (.wire "k2_m") }
      , { target := "s5_lo",         width := 64, rhs := .bitAnd (.wire "sum5") (.const 64 0x1FFFFFFFFFFFFFFF) }
      , { target := "s5_hi",         width := 64, rhs := .shr (.wire "sum5") 61 }
      , { target := "s5_fold",       width := 64, rhs := .add (.wire "s5_lo") (.wire "s5_hi") }
      , { target := "s5_ge_p61",     width := 1,  rhs := .uge (.wire "s5_fold") (.const 64 0x1FFFFFFFFFFFFFFF) }
      , { target := "final_acc",     width := 64
        , rhs := .mux (.wire "s5_ge_p61") (.sub (.wire "s5_fold") (.const 64 0x1FFFFFFFFFFFFFFF)) (.wire "s5_fold") }
      , { target := "step_inc",      width := 3,  rhs := .add (.wire "step") (.const 3 1) }
      , { target := "next_step_run", width := 3,  rhs := .mux (.wire "is_mul_step") (.wire "step_inc") (.const 3 0) }
      , { target := "next_step",     width := 3,  rhs := .mux (.wire "start") (.const 3 1) (.wire "next_step_run") }
      , { target := "next_acc_s5",   width := 64, rhs := .mux (.wire "is_s5") (.wire "final_acc") (.wire "acc") }
      , { target := "next_acc_run",  width := 64, rhs := .mux (.wire "is_mul_step") (.wire "step_acc") (.wire "next_acc_s5") }
      , { target := "next_acc",      width := 64, rhs := .mux (.wire "start") (.const 64 0) (.wire "next_acc_run") }
      , { target := "next_done_s5",  width := 1,  rhs := .mux (.wire "is_s5") (.const 1 1) (.wire "done_reg") }
      , { target := "next_done_run", width := 1,  rhs := .mux (.wire "is_mul_step") (.const 1 0) (.wire "next_done_s5") }
      , { target := "next_done",     width := 1,  rhs := .mux (.wire "start") (.const 1 0) (.wire "next_done_run") }
      , { target := "busy",          width := 1,  rhs := .bitOr (.wire "is_mul_step") (.wire "is_s5") }
      , { target := "done",          width := 1,  rhs := .wire "done_reg" }
      , { target := "tag_out",       width := 64, rhs := .wire "acc" }
      , { target := "tag_eq",        width := 1,  rhs := .eq (.wire "acc") (.wire "expected_tag") }
      , { target := "verify_ok",     width := 1,  rhs := .bitAnd (.wire "done_reg") (.wire "tag_eq") }
      ]
  , nextRegs :=
      [ { target := "step",     next := .wire "next_step" }
      , { target := "acc",      next := .wire "next_acc" }
      , { target := "done_reg", next := .wire "next_done" }
      ]
  }

/-! ### Clocked IR Semantics over `mac61SeqModule` -/

/-- Build the 128-bit wire environment from register state and input ports. -/
def mkMac61SeqEnv (s : Mac61SeqState) (start : Bool) (k1 k2 msg expectedTag : BitVec 64) :
    String → BitVec 128 :=
  fun n =>
    if n = "step" then s.step.zeroExtend 128
    else if n = "acc" then s.acc.zeroExtend 128
    else if n = "done_reg" then if s.done then 1#128 else 0#128
    else if n = "start" then if start then 1#128 else 0#128
    else if n = "k1" then k1.zeroExtend 128
    else if n = "k2" then k2.zeroExtend 128
    else if n = "msg" then msg.zeroExtend 128
    else if n = "expected_tag" then expectedTag.zeroExtend 128
    else 0#128

/-- Evaluate a single synchronous register's next-state expression in an `RtlModule`. -/
def evalRegNext (m : RtlModule) (env : String → BitVec 128) (regName : String) : BitVec 128 :=
  let out := evalWires env m.wires
  let width := ((m.regs.find? fun r => r.name == regName).map (·.width)).getD 128
  match m.nextRegs.find? fun a => a.target == regName with
  | some a => evalExpr out a.next &&& widthMask width
  | none   => out regName &&& widthMask width

/-- One synchronous clock edge evaluated directly over `mac61SeqModule`'s IR AST. -/
def irMac61SeqStep (s : Mac61SeqState) (start : Bool) (k1 k2 msg expectedTag : BitVec 64) :
    Mac61SeqState :=
  let env := mkMac61SeqEnv s start k1 k2 msg expectedTag
  { step := (evalRegNext mac61SeqModule env "step").setWidth 3
  , acc  := (evalRegNext mac61SeqModule env "acc").setWidth 64
  , done := evalRegNext mac61SeqModule env "done_reg" != 0#128
  }

/-! ### Bit-Vector & IR Semantics Helpers -/

private theorem maskNat (x : BitVec 128) (w : Nat) (hm : (widthMask w).toNat = 2 ^ w - 1) :
    (x &&& widthMask w).toNat = x.toNat % 2 ^ w := by
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem zext_widthMask {w : Nat} (hw : w ≤ 128) (x : BitVec w) :
    x.zeroExtend 128 &&& widthMask w = x.zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hm : (widthMask w).toNat = 2 ^ w - 1 := by
    unfold widthMask
    by_cases h128 : w ≥ 128
    · have : w = 128 := by omega
      subst this; decide
    · simp only [h128, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have h1 : (1#128).toNat = 1 := rfl
      have hpow : (1 % 2 ^ 128) <<< w = 2 ^ w := by rw [Nat.mod_eq_of_lt (by decide), Nat.shiftLeft_eq, Nat.one_mul]
      have hlt : 2 ^ w < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      rw [hpow, Nat.mod_eq_of_lt (show 1 < 2 ^ 128 by decide), Nat.mod_eq_of_lt hlt]
      omega
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hlt1 : x.toNat < 2 ^ w := x.isLt
  have hlt2 : 2 ^ w ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) hw
  have hlt128 : x.toNat < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt hlt128, Nat.mod_eq_of_lt hlt1]

private theorem boolBv_and_mask1 (b : Bool) :
    (if b then 1#128 else 0#128) &&& widthMask 1 = if b then 1#128 else 0#128 := by
  cases b <;> decide

private theorem boolBv_ne_zero (b : Bool) :
    ((if b then 1#128 else 0#128) != 0#128) = b := by
  cases b <;> decide

private theorem boolBv_or (a b : Bool) :
    ((if a then 1#128 else 0#128) ||| (if b then 1#128 else 0#128)) =
      if (a || b) then 1#128 else 0#128 := by
  cases a <;> cases b <;> decide

private theorem boolBv_and (a b : Bool) :
    ((if a then 1#128 else 0#128) &&& (if b then 1#128 else 0#128)) =
      if (a && b) then 1#128 else 0#128 := by
  cases a <;> cases b <;> decide

private theorem beq_zext {w : Nat} (hw : w ≤ 128) (a b : BitVec w) :
    (a.zeroExtend 128 == b.zeroExtend 128) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.zeroExtend 128 ≠ b.zeroExtend 128 := by
      intro heq
      apply h
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at h1
      have hpow : 2 ^ w ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) hw
      have ha : a.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le a.isLt hpow
      have hb : b.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le b.isLt hpow
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
      exact h1
    rw [beq_false_of_ne hne, beq_false_of_ne h]

private theorem sw_zext {w : Nat} (hw : w ≤ 128) (x : BitVec w) :
    (x.zeroExtend 128).setWidth w = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hpow : 2 ^ w ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) hw
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow), Nat.mod_eq_of_lt x.isLt]

private theorem z64_and_mask (x : BitVec 128) :
    x &&& widthMask 64 = (x.setWidth 64).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat x 64 (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have : x.toNat % 2 ^ 64 < 2 ^ 128 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt this]

private theorem z80_and_mask (x : BitVec 128) :
    x &&& widthMask 80 = (x.setWidth 80).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat x 80 (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have : x.toNat % 2 ^ 80 < 2 ^ 128 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt this]

private theorem z16_and_mask (x : BitVec 128) :
    x &&& widthMask 16 = (x.setWidth 16).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat x 16 (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have : x.toNat % 2 ^ 16 < 2 ^ 128 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt this]

private theorem z3_and_mask (x : BitVec 128) :
    x &&& widthMask 3 = (x.setWidth 3).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat x 3 (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have : x.toNat % 2 ^ 3 < 2 ^ 128 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt this]

private theorem z64_and (a b : BitVec 64) :
    (a.zeroExtend 128 &&& b.zeroExtend 128).setWidth 64 = a &&& b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and]
  have ha : a.toNat < 2 ^ 128 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 128 := Nat.lt_trans b.isLt (by decide)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hand : a.toNat &&& b.toNat < 2 ^ 64 := by
    have : a.toNat &&& b.toNat ≤ a.toNat := Nat.and_le_left
    exact Nat.lt_of_le_of_lt this a.isLt
  exact Nat.mod_eq_of_lt hand

private theorem z64_add (a b : BitVec 64) :
    (a.zeroExtend 128 + b.zeroExtend 128).setWidth 64 = a + b := by
  rw [BitVec.setWidth_add _ _ (by decide), sw_zext (by decide), sw_zext (by decide)]

private theorem z3_add (a b : BitVec 3) :
    (a.zeroExtend 128 + b.zeroExtend 128).setWidth 3 = a + b := by
  rw [BitVec.setWidth_add _ _ (by decide), sw_zext (by decide), sw_zext (by decide)]

private theorem z80_add (a b : BitVec 80) :
    (a.zeroExtend 128 + b.zeroExtend 128).setWidth 80 = a + b := by
  rw [BitVec.setWidth_add _ _ (by decide), sw_zext (by decide), sw_zext (by decide)]

private theorem z80_mul (a b : BitVec 80) :
    (a.zeroExtend 128 * b.zeroExtend 128).setWidth 80 = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_mul]
  have ha : a.toNat < 2 ^ 128 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 128 := Nat.lt_trans b.isLt (by decide)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hdiv : 2 ^ 80 ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 (by decide)
  exact Nat.mod_mod_of_dvd (a.toNat * b.toNat) hdiv

private theorem z80_shl16 (a : BitVec 80) :
    (a.zeroExtend 128 <<< 16).setWidth 80 = a <<< 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]
  have ha : a.toNat < 2 ^ 128 := Nat.lt_trans a.isLt (by decide)
  rw [Nat.mod_eq_of_lt ha]
  have hdiv : 2 ^ 80 ∣ 2 ^ 128 := Nat.pow_dvd_pow 2 (by decide)
  exact Nat.mod_mod_of_dvd (a.toNat <<< 16) hdiv

private theorem z64_sub (a b : BitVec 64) :
    (a.zeroExtend 128 - b.zeroExtend 128).setWidth 64 = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem z64_shr (a : BitVec 64) (k : Nat) :
    (a.zeroExtend 128 >>> k).setWidth 64 = a >>> k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have ha := a.isLt
  have hle : a.toNat >>> k ≤ a.toNat := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 128 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem le_z64 (a b : BitVec 64) :
    (a.zeroExtend 128 ≤ b.zeroExtend 128) = (a ≤ b) := by
  simp only [BitVec.zeroExtend, BitVec.le_def, BitVec.toNat_setWidth]
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem slice64_16 (x : BitVec 64) (lo : Nat) :
    (((x.zeroExtend 128 >>> lo) &&& widthMask 16) &&& widthMask 16) =
      (x.extractLsb' lo 16).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat _ 16 (by decide), maskNat _ 16 (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  have hx : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  rw [Nat.mod_eq_of_lt hx, Nat.mod_mod]
  have h16 : (x.toNat >>> lo) % 2 ^ 16 < 2 ^ 128 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt h16]

private theorem slice80_61 (x : BitVec 80) :
    (((x.zeroExtend 128 >>> 0) &&& widthMask 61) &&& widthMask 64) =
      ((x.extractLsb' 0 61).zeroExtend 64).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat _ 64 (by decide), maskNat _ 61 (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight,
             Nat.shiftRight_zero]
  have hx : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  have hlt61 : x.toNat % 2 ^ 61 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hlt128 : x.toNat % 2 ^ 61 < 2 ^ 128 := Nat.lt_trans hlt61 (by decide)
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hlt61, Nat.mod_eq_of_lt hlt128]

private theorem slice80_19 (x : BitVec 80) :
    (((x.zeroExtend 128 >>> 61) &&& widthMask 19) &&& widthMask 64) =
      ((x.extractLsb' 61 19).zeroExtend 64).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat _ 64 (by decide), maskNat _ 19 (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  have hx : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  have hlt19 : (x.toNat >>> 61) % 2 ^ 19 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hlt128 : (x.toNat >>> 61) % 2 ^ 19 < 2 ^ 128 := Nat.lt_trans hlt19 (by decide)
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hlt19, Nat.mod_eq_of_lt hlt128]

private theorem zext_64_80 (x : BitVec 64) :
    (x.zeroExtend 128).setWidth 80 = x.zeroExtend 80 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  rw [Nat.mod_eq_of_lt hx]

private theorem zext_16_80 (x : BitVec 16) :
    (x.zeroExtend 128).setWidth 80 = x.zeroExtend 80 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  rw [Nat.mod_eq_of_lt hx]

private theorem cP61_eq :
    (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64) = P61_BV64.zeroExtend 128 := by
  decide

private theorem c3_eq (n : Nat) (hn : n < 8) :
    (BitVec.ofNat 128 n &&& widthMask 3) = (BitVec.ofNat 3 n).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskNat _ 3 (by decide)]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem finalMux_sw64 (s5Fold : BitVec 64) :
    (if ((if P61_BV64 ≤ s5Fold then 1#128 else 0#128) &&& widthMask 1) != 0#128
      then s5Fold.zeroExtend 128 - P61_BV64.zeroExtend 128
      else s5Fold.zeroExtend 128).setWidth 64 =
      (if P61_BV64 ≤ s5Fold then s5Fold - P61_BV64 else s5Fold) := by
  have b1 : ((1#128 &&& widthMask 1) != 0#128) = true := by decide
  have b0 : ((0#128 &&& widthMask 1) != 0#128) = false := by decide
  by_cases h : P61_BV64 ≤ s5Fold
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left b1, z64_sub]
  · rw [ite_eq_right h, ite_eq_right h, b0, ite_eq_right (by decide), sw_zext (by decide)]

/-! ### Theorem 1: One-Clock IR Semantics Refinement -/

/-- **IR Output Wire Refinement (`ir_mac61_seq_outputs`)**:
    In `mac61SeqModule`, the four output wires `busy`, `done`, `tag_out`, and `verify_ok`
    match the pure model `mac61SeqBusy`, `s.done`, `s.acc`, and `mac61SeqVerifyOk` bit-for-bit. -/
theorem ir_mac61_seq_outputs (s : Mac61SeqState) (start : Bool) (k1 k2 msg expectedTag : BitVec 64) :
    let out := evalWires (mkMac61SeqEnv s start k1 k2 msg expectedTag) mac61SeqModule.wires
    out "busy" = (if mac61SeqBusy s then 1#128 else 0#128) ∧
    out "done" = (if s.done then 1#128 else 0#128) ∧
    out "tag_out" = s.acc.zeroExtend 128 ∧
    out "verify_ok" = (if mac61SeqVerifyOk s expectedTag then 1#128 else 0#128) := by
  have hW :
      let env := mkMac61SeqEnv s start k1 k2 msg expectedTag
      let s1 := (if env "step" == (BitVec.ofNat 128 1 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let s2 := (if env "step" == (BitVec.ofNat 128 2 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let s3 := (if env "step" == (BitVec.ofNat 128 3 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let s4 := (if env "step" == (BitVec.ofNat 128 4 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let s5 := (if env "step" == (BitVec.ofNat 128 5 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let ms := ((s1 ||| s2) ||| (s3 ||| s4)) &&& widthMask 1
      let out := evalWires env mac61SeqModule.wires
      out "busy" = (ms ||| s5) &&& widthMask 1 ∧
      out "done" = env "done_reg" &&& widthMask 1 ∧
      out "tag_out" = env "acc" &&& widthMask 64 ∧
      out "verify_ok" = (env "done_reg" &&& ((if env "acc" == env "expected_tag" then 1#128 else 0#128) &&& widthMask 1)) &&& widthMask 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rcases hW with ⟨hb, hd, ht, hv⟩
  dsimp only
  have hEnvStep : mkMac61SeqEnv s start k1 k2 msg expectedTag "step" = s.step.zeroExtend 128 := rfl
  have hEnvAcc  : mkMac61SeqEnv s start k1 k2 msg expectedTag "acc" = s.acc.zeroExtend 128 := rfl
  have hEnvDone : mkMac61SeqEnv s start k1 k2 msg expectedTag "done_reg" = if s.done then 1#128 else 0#128 := rfl
  have hEnvExp  : mkMac61SeqEnv s start k1 k2 msg expectedTag "expected_tag" = expectedTag.zeroExtend 128 := rfl
  have h1 : (BitVec.ofNat 128 1 &&& widthMask 3) = (1#3).zeroExtend 128 := c3_eq 1 (by decide)
  have h2 : (BitVec.ofNat 128 2 &&& widthMask 3) = (2#3).zeroExtend 128 := c3_eq 2 (by decide)
  have h3 : (BitVec.ofNat 128 3 &&& widthMask 3) = (3#3).zeroExtend 128 := c3_eq 3 (by decide)
  have h4 : (BitVec.ofNat 128 4 &&& widthMask 3) = (4#3).zeroExtend 128 := c3_eq 4 (by decide)
  have h5 : (BitVec.ofNat 128 5 &&& widthMask 3) = (5#3).zeroExtend 128 := c3_eq 5 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb, hEnvStep, h1, h2, h3, h4, h5]
    simp only [beq_zext (by decide : 3 ≤ 128), boolBv_and_mask1, boolBv_or,
               mac61SeqBusy, mac61SeqIsMulStep, Bool.or_assoc]
  · rw [hd, hEnvDone, boolBv_and_mask1]
  · rw [ht, hEnvAcc, zext_widthMask (by decide)]
  · rw [hv, hEnvDone, hEnvAcc, hEnvExp, beq_zext (by decide : 64 ≤ 128),
        boolBv_and_mask1, boolBv_and, boolBv_and_mask1]
    rfl

/-- **IR Synchronous Step Refinement (`ir_mac61_seq_step`)**:
    One clock edge evaluated directly on `mac61SeqModule`'s IR AST equals `mac61SeqStep`
    for ALL register states `s`, `start` strobes, and 64-bit inputs `k1, k2, msg, expectedTag`. -/
theorem ir_mac61_seq_step (s : Mac61SeqState) (start : Bool) (k1 k2 msg expectedTag : BitVec 64) :
    irMac61SeqStep s start k1 k2 msg expectedTag = mac61SeqStep s start k1 k2 msg := by
  have hStep :
      let env := mkMac61SeqEnv s start k1 k2 msg expectedTag
      let is1 := (if env "step" == (BitVec.ofNat 128 1 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let is2 := (if env "step" == (BitVec.ofNat 128 2 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let is3 := (if env "step" == (BitVec.ofNat 128 3 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let is4 := (if env "step" == (BitVec.ofNat 128 4 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let is5 := (if env "step" == (BitVec.ofNat 128 5 &&& widthMask 3) then 1#128 else 0#128) &&& widthMask 1
      let ms  := ((is1 ||| is2) ||| (is3 ||| is4)) &&& widthMask 1
      let k1m := (env "k1" &&& (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64)) &&& widthMask 64
      let k2m := (env "k2" &&& (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64)) &&& widthMask 64
      let mm  := (env "msg" &&& (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64)) &&& widthMask 64
      let l3  := ((mm >>> 48) &&& widthMask (63 - 48 + 1)) &&& widthMask 16
      let l2  := ((mm >>> 32) &&& widthMask (47 - 32 + 1)) &&& widthMask 16
      let l1  := ((mm >>> 16) &&& widthMask (31 - 16 + 1)) &&& widthMask 16
      let l0  := ((mm >>> 0) &&& widthMask (15 - 0 + 1)) &&& widthMask 16
      let l23 := (if is3 != 0#128 then l1 else l0) &&& widthMask 16
      let l123 := (if is2 != 0#128 then l2 else l23) &&& widthMask 16
      let lmb := (if is1 != 0#128 then l3 else l123) &&& widthMask 16
      let k80 := k1m &&& widthMask 80
      let l80 := lmb &&& widthMask 80
      let p80 := (k80 * l80) &&& widthMask 80
      let a80 := env "acc" &&& widthMask 80
      let ash := (a80 <<< 16) &&& widthMask 80
      let r80 := (ash + p80) &&& widthMask 80
      let flo := ((r80 >>> 0) &&& widthMask (60 - 0 + 1)) &&& widthMask 64
      let fhi := ((r80 >>> 61) &&& widthMask (79 - 61 + 1)) &&& widthMask 64
      let sacc := (flo + fhi) &&& widthMask 64
      let sum5 := (env "acc" + k2m) &&& widthMask 64
      let s5lo := (sum5 &&& (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64)) &&& widthMask 64
      let s5hi := (sum5 >>> 61) &&& widthMask 64
      let s5f  := (s5lo + s5hi) &&& widthMask 64
      let s5ge := (if (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64) <= s5f then 1#128 else 0#128) &&& widthMask 1
      let facc := (if s5ge != 0#128 then s5f - (BitVec.ofNat 128 0x1FFFFFFFFFFFFFFF &&& widthMask 64) else s5f) &&& widthMask 64
      let sinc := (env "step" + (BitVec.ofNat 128 1 &&& widthMask 3)) &&& widthMask 3
      let nsRun := (if ms != 0#128 then sinc else (BitVec.ofNat 128 0 &&& widthMask 3)) &&& widthMask 3
      let ns := (if env "start" != 0#128 then (BitVec.ofNat 128 1 &&& widthMask 3) else nsRun) &&& widthMask 3
      let naS5 := (if is5 != 0#128 then facc else env "acc") &&& widthMask 64
      let naRun := (if ms != 0#128 then sacc else naS5) &&& widthMask 64
      let na := (if env "start" != 0#128 then (BitVec.ofNat 128 0 &&& widthMask 64) else naRun) &&& widthMask 64
      let ndS5 := (if is5 != 0#128 then (BitVec.ofNat 128 1 &&& widthMask 1) else env "done_reg") &&& widthMask 1
      let ndRun := (if ms != 0#128 then (BitVec.ofNat 128 0 &&& widthMask 1) else ndS5) &&& widthMask 1
      let nd := (if env "start" != 0#128 then (BitVec.ofNat 128 0 &&& widthMask 1) else ndRun) &&& widthMask 1
      evalRegNext mac61SeqModule env "step" = ns &&& widthMask 3 ∧
      evalRegNext mac61SeqModule env "acc" = na &&& widthMask 64 ∧
      evalRegNext mac61SeqModule env "done_reg" = nd &&& widthMask 1 :=
    ⟨rfl, rfl, rfl⟩
  rcases hStep with ⟨hns, hna, hnd⟩
  unfold irMac61SeqStep mac61SeqStep
  dsimp only
  rw [hns, hna, hnd]
  have hEnvStep : mkMac61SeqEnv s start k1 k2 msg expectedTag "step" = s.step.zeroExtend 128 := rfl
  have hEnvAcc  : mkMac61SeqEnv s start k1 k2 msg expectedTag "acc" = s.acc.zeroExtend 128 := rfl
  have hEnvDone : mkMac61SeqEnv s start k1 k2 msg expectedTag "done_reg" = if s.done then 1#128 else 0#128 := rfl
  have hEnvStart : mkMac61SeqEnv s start k1 k2 msg expectedTag "start" = if start then 1#128 else 0#128 := rfl
  have hEnvK1   : mkMac61SeqEnv s start k1 k2 msg expectedTag "k1" = k1.zeroExtend 128 := rfl
  have hEnvK2   : mkMac61SeqEnv s start k1 k2 msg expectedTag "k2" = k2.zeroExtend 128 := rfl
  have hEnvMsg  : mkMac61SeqEnv s start k1 k2 msg expectedTag "msg" = msg.zeroExtend 128 := rfl
  have h0_3 : (BitVec.ofNat 128 0 &&& widthMask 3) = (0#3).zeroExtend 128 := c3_eq 0 (by decide)
  have h1_3 : (BitVec.ofNat 128 1 &&& widthMask 3) = (1#3).zeroExtend 128 := c3_eq 1 (by decide)
  have h2_3 : (BitVec.ofNat 128 2 &&& widthMask 3) = (2#3).zeroExtend 128 := c3_eq 2 (by decide)
  have h3_3 : (BitVec.ofNat 128 3 &&& widthMask 3) = (3#3).zeroExtend 128 := c3_eq 3 (by decide)
  have h4_3 : (BitVec.ofNat 128 4 &&& widthMask 3) = (4#3).zeroExtend 128 := c3_eq 4 (by decide)
  have h5_3 : (BitVec.ofNat 128 5 &&& widthMask 3) = (5#3).zeroExtend 128 := c3_eq 5 (by decide)
  have h0_64 : (BitVec.ofNat 128 0 &&& widthMask 64) = (0#64).zeroExtend 128 := by decide
  have h0_1 : (BitVec.ofNat 128 0 &&& widthMask 1) = 0#128 := by decide
  have h1_1 : (BitVec.ofNat 128 1 &&& widthMask 1) = 1#128 := by decide
  rw [hEnvStep, hEnvAcc, hEnvDone, hEnvStart, hEnvK1, hEnvK2, hEnvMsg,
      h0_3, h1_3, h2_3, h3_3, h4_3, h5_3, h0_64, h0_1, h1_1, cP61_eq]
  simp only [beq_zext (by decide : 3 ≤ 128), boolBv_and_mask1, boolBv_or, boolBv_ne_zero]
  have hMsEq : (((s.step == 1#3 || s.step == 2#3) || (s.step == 3#3 || s.step == 4#3))) =
      mac61SeqIsMulStep s.step := by
    unfold mac61SeqIsMulStep; simp [Bool.or_assoc]
  rw [hMsEq]
  cases start
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hms : mac61SeqIsMulStep s.step
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hs5 : (s.step == 5#3)
      · simp only [Bool.false_eq_true, ↓reduceIte, zext_widthMask (by decide : 3 ≤ 128),
                   zext_widthMask (by decide : 64 ≤ 128), sw_zext (by decide : 3 ≤ 128),
                   sw_zext (by decide : 64 ≤ 128), boolBv_and_mask1, boolBv_ne_zero]
      · simp only [↓reduceIte, zext_widthMask (by decide : 3 ≤ 128),
                   sw_zext (by decide : 3 ≤ 128), h1_1]
        have h1ne : (1#128 != 0#128) = true := rfl
        rw [h1ne]
        congr 1
        simp only [z64_and_mask, z64_and, z64_add, z64_shr, le_z64, sw_zext (by decide : 64 ≤ 128)]
        exact finalMux_sw64 _
    · simp only [↓reduceIte, z3_and_mask, z3_add, zext_widthMask (by decide : 3 ≤ 128),
                 sw_zext (by decide : 3 ≤ 128), h0_1]
      have h0ne : (0#128 != 0#128) = false := rfl
      rw [h0ne]
      congr 1
      have hK1 : (k1.zeroExtend 128 &&& P61_BV64.zeroExtend 128) &&& widthMask 64 =
          (k1 &&& P61_BV64).zeroExtend 128 := by
        rw [z64_and_mask, z64_and]
      have hMsg : (msg.zeroExtend 128 &&& P61_BV64.zeroExtend 128) &&& widthMask 64 =
          (msg &&& P61_BV64).zeroExtend 128 := by
        rw [z64_and_mask, z64_and]
      rw [hK1, hMsg]
      have hLimb :
          (if (s.step == 1#3) = true then
              (((msg &&& P61_BV64).zeroExtend 128 >>> 48 &&& widthMask (63 - 48 + 1)) &&& widthMask 16)
           else
             (if (s.step == 2#3) = true then
                (((msg &&& P61_BV64).zeroExtend 128 >>> 32 &&& widthMask (47 - 32 + 1)) &&& widthMask 16)
              else
                (if (s.step == 3#3) = true then
                   (((msg &&& P61_BV64).zeroExtend 128 >>> 16 &&& widthMask (31 - 16 + 1)) &&& widthMask 16)
                 else
                   (((msg &&& P61_BV64).zeroExtend 128 >>> 0 &&& widthMask (15 - 0 + 1)) &&& widthMask 16)) &&& widthMask 16) &&& widthMask 16) &&& widthMask 16 =
          (mac61Limb (msg &&& P61_BV64) s.step).zeroExtend 128 := by
        unfold mac61Limb
        rw [slice64_16, slice64_16, slice64_16, slice64_16]
        by_cases c1 : (s.step == 1#3) = true
        · simp [c1, zext_widthMask (by decide : 16 ≤ 128)]
        · by_cases c2 : (s.step == 2#3) = true
          · simp [c1, c2, zext_widthMask (by decide : 16 ≤ 128)]
          · by_cases c3 : (s.step == 3#3) = true
            · simp [c1, c2, c3, zext_widthMask (by decide : 16 ≤ 128)]
            · simp [c1, c2, c3, zext_widthMask (by decide : 16 ≤ 128)]
      rw [hLimb]
      simp only [z80_and_mask, zext_64_80, zext_16_80, z80_mul, z80_shl16, z80_add]
      have h61 : (60 - 0 + 1) = 61 := rfl
      have h19 : (79 - 61 + 1) = 19 := rfl
      rw [h61, h19, slice80_61, slice80_19]
      simp only [z64_and_mask, z64_add, sw_zext (by decide : 64 ≤ 128)]
      rfl
  · simp only [↓reduceIte, zext_widthMask (by decide : 3 ≤ 128),
               zext_widthMask (by decide : 64 ≤ 128), sw_zext (by decide : 3 ≤ 128),
               sw_zext (by decide : 64 ≤ 128), h0_1]
    rfl

/-! ### Theorem 2: Multi-Cycle Arithmetic Exactness (`mac61_seq_correct`) -/

private theorem p61_val : P61 = 2 ^ 61 - 1 := rfl

private theorem p61_bv64_toNat : P61_BV64.toNat = P61 := by decide

private theorem and_p61_toNat (v : BitVec 64) : (v &&& P61_BV64).toNat = v.toNat % 2 ^ 61 := by
  rw [BitVec.toNat_and, p61_bv64_toNat, p61_val, Nat.and_two_pow_sub_one_eq_mod]

private theorem mersenne_fold_mod (n : Nat) :
    (n % 2 ^ 61 + n / 2 ^ 61) % P61 = n % P61 := by
  have hdiv : n = (n / 2 ^ 61) * 2 ^ 61 + n % 2 ^ 61 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n (2 ^ 61)).symm
  have hsplit : n = (n % 2 ^ 61 + n / 2 ^ 61) + P61 * (n / 2 ^ 61) := by
    have hp : 2 ^ 61 = P61 + 1 := by decide
    have hmul : (n / 2 ^ 61) * 2 ^ 61 = P61 * (n / 2 ^ 61) + n / 2 ^ 61 := by
      rw [hp, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega
  conv => rhs; rw [hsplit, Nat.add_mul_mod_self_left]

private theorem mac61SeqMulStep_spec (k1_m acc : BitVec 64) (limb : BitVec 16)
    (hk1 : k1_m.toNat < 2 ^ 61) (hacc : acc.toNat < 2 ^ 62) :
    (mac61SeqMulStep k1_m acc limb).toNat < 2 ^ 61 + 2 ^ 18 ∧
    (mac61SeqMulStep k1_m acc limb).toNat % P61 =
      (acc.toNat * 2 ^ 16 + k1_m.toNat * limb.toNat) % P61 := by
  unfold mac61SeqMulStep
  have hlimb : limb.toNat < 2 ^ 16 := limb.isLt
  have hk1_80 : (k1_m.zeroExtend 80).toNat = k1_m.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hk1 (by decide))
  have hl_80 : (limb.zeroExtend 80).toNat = limb.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hlimb (by decide))
  have ha_80 : (acc.zeroExtend 80).toNat = acc.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hacc (by decide))
  have hshl_lt : acc.toNat * 2 ^ 16 < 2 ^ 78 := by
    have : 2 ^ 62 * 2 ^ 16 = 2 ^ 78 := by decide
    omega
  have hmul_lt : k1_m.toNat * limb.toNat < 2 ^ 77 := by
    have hle : k1_m.toNat * limb.toNat ≤ (2 ^ 61 - 1) * (2 ^ 16 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have : (2 ^ 61 - 1) * (2 ^ 16 - 1) < 2 ^ 77 := by decide
    omega
  have hraw_lt : acc.toNat * 2 ^ 16 + k1_m.toNat * limb.toNat < 2 ^ 79 :=
    Nat.lt_trans (Nat.add_lt_add hshl_lt hmul_lt) (by decide)
  have hraw_nat :
      ((acc.zeroExtend 80 <<< 16) + (k1_m.zeroExtend 80 * limb.zeroExtend 80)).toNat =
        acc.toNat * 2 ^ 16 + k1_m.toNat * limb.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, ha_80, hk1_80, hl_80,
        Nat.shiftLeft_eq]
    have h80_1 : acc.toNat * 2 ^ 16 < 2 ^ 80 := Nat.lt_trans hshl_lt (by decide)
    have h80_2 : k1_m.toNat * limb.toNat < 2 ^ 80 := Nat.lt_trans hmul_lt (by decide)
    have h80_3 : acc.toNat * 2 ^ 16 + k1_m.toNat * limb.toNat < 2 ^ 80 := Nat.lt_trans hraw_lt (by decide)
    rw [Nat.mod_eq_of_lt h80_1, Nat.mod_eq_of_lt h80_2, Nat.mod_eq_of_lt h80_3]
  let raw : BitVec 80 := (acc.zeroExtend 80 <<< 16) + (k1_m.zeroExtend 80 * limb.zeroExtend 80)
  have hraw_div : raw.toNat / 2 ^ 61 < 2 ^ 18 := by
    show ((acc.zeroExtend 80 <<< 16) + (k1_m.zeroExtend 80 * limb.zeroExtend 80)).toNat / 2 ^ 61 < 2 ^ 18
    rw [hraw_nat]
    have : 2 ^ 79 = 2 ^ 18 * 2 ^ 61 := by decide
    omega
  have hlo : ((raw.extractLsb' 0 61).zeroExtend 64).toNat = raw.toNat % 2 ^ 61 := by
    have hlt64 : raw.toNat % 2 ^ 61 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
               Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt64]
  have hhi : ((raw.extractLsb' 61 19).zeroExtend 64).toNat = raw.toNat / 2 ^ 61 := by
    have hlt19 : raw.toNat / 2 ^ 61 < 2 ^ 19 := Nat.lt_trans hraw_div (by decide)
    have hlt64 : raw.toNat / 2 ^ 61 < 2 ^ 64 := Nat.lt_trans hlt19 (by decide)
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
               Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt19, Nat.mod_eq_of_lt hlt64]
  have hsum :
      (((raw.extractLsb' 0 61).zeroExtend 64) + ((raw.extractLsb' 61 19).zeroExtend 64)).toNat =
        raw.toNat % 2 ^ 61 + raw.toNat / 2 ^ 61 := by
    rw [BitVec.toNat_add, hlo, hhi]
    have h1 : raw.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    have h2 : 2 ^ 61 + 2 ^ 18 < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · show (((raw.extractLsb' 0 61).zeroExtend 64) + ((raw.extractLsb' 61 19).zeroExtend 64)).toNat < 2 ^ 61 + 2 ^ 18
    rw [hsum]
    have h1 : raw.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    omega
  · show (((raw.extractLsb' 0 61).zeroExtend 64) + ((raw.extractLsb' 61 19).zeroExtend 64)).toNat % P61 = _
    rw [hsum, mersenne_fold_mod]
    exact congrArg (· % P61) hraw_nat

private theorem mac61SeqFinalStep_spec (k2_m acc : BitVec 64)
    (hk2 : k2_m.toNat < 2 ^ 61) (hacc : acc.toNat < 2 ^ 61 + 2 ^ 18) :
    (mac61SeqFinalStep k2_m acc).toNat = (acc.toNat + k2_m.toNat) % P61 := by
  unfold mac61SeqFinalStep
  have hsum_lt : acc.toNat + k2_m.toNat < 2 ^ 64 := by
    have : 2 ^ 61 + 2 ^ 18 + 2 ^ 61 < 2 ^ 64 := by decide
    omega
  have hsum_nat : (acc + k2_m).toNat = acc.toNat + k2_m.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum_lt]
  let sum5 : BitVec 64 := acc + k2_m
  have hlo : (sum5 &&& P61_BV64).toNat = sum5.toNat % 2 ^ 61 := and_p61_toNat sum5
  have hhi : (sum5 >>> 61).toNat = sum5.toNat / 2 ^ 61 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi_le : sum5.toNat / 2 ^ 61 ≤ 2 := by
    show (acc + k2_m).toNat / 2 ^ 61 ≤ 2
    rw [hsum_nat]
    have : 2 ^ 61 + 2 ^ 18 + 2 ^ 61 < 3 * 2 ^ 61 := by decide
    omega
  let s5Fold : BitVec 64 := (sum5 &&& P61_BV64) + (sum5 >>> 61)
  have hfold_nat : s5Fold.toNat = sum5.toNat % 2 ^ 61 + sum5.toNat / 2 ^ 61 := by
    show ((sum5 &&& P61_BV64) + (sum5 >>> 61)).toNat = _
    rw [BitVec.toNat_add, hlo, hhi]
    have h1 : sum5.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    have h2 : 2 ^ 61 + 2 < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hfold_lt : s5Fold.toNat < 2 * P61 := by
    rw [hfold_nat]
    have h1 : sum5.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    have h2 : P61 = 2 ^ 61 - 1 := rfl
    have h3 : 4 ≤ P61 := by decide
    omega
  have hfold_mod : s5Fold.toNat % P61 = (acc.toNat + k2_m.toNat) % P61 := by
    rw [hfold_nat, mersenne_fold_mod]
    exact congrArg (· % P61) hsum_nat
  change (if P61_BV64 <= s5Fold then s5Fold - P61_BV64 else s5Fold).toNat = _
  by_cases hge : P61_BV64 <= s5Fold
  · simp only [hge, ↓reduceIte]
    have hge_nat : P61 ≤ s5Fold.toNat := by
      rw [← p61_bv64_toNat]
      exact BitVec.le_def.mp hge
    have hsub : (s5Fold - P61_BV64).toNat = s5Fold.toNat - P61 := by
      rw [BitVec.toNat_sub_of_le hge, p61_bv64_toNat]
    rw [hsub, ← hfold_mod]
    have hlt_p : s5Fold.toNat - P61 < P61 := by omega
    have hadd : s5Fold.toNat = (s5Fold.toNat - P61) + P61 := by omega
    conv => rhs; rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_p]
  · simp only [hge, ↓reduceIte]
    have hlt_nat : s5Fold.toNat < P61 := by
      rw [← p61_bv64_toNat]
      have hnot : ¬ (P61_BV64.toNat ≤ s5Fold.toNat) := fun h => hge (BitVec.le_def.mpr h)
      omega
    rw [← hfold_mod, Nat.mod_eq_of_lt hlt_nat]

private theorem bv64_four_limb_decomp (x : BitVec 64) :
    ((x.extractLsb' 48 16).toNat * 2 ^ 48 +
     (x.extractLsb' 32 16).toNat * 2 ^ 32 +
     (x.extractLsb' 16 16).toNat * 2 ^ 16 +
     (x.extractLsb' 0 16).toNat) = x.toNat := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hx := x.isLt
  omega

private theorem hwMac61_toNat_eq (k1 k2 msg : BitVec 64) :
    (hwMac61 k1 k2 msg).toNat =
      ((k1 &&& P61_BV64).toNat * (msg &&& P61_BV64).toNat + (k2 &&& P61_BV64).toNat) % P61 := by
  unfold hwMac61
  have hk1 : (k1 &&& P61_BV64).toNat < 2 ^ 61 := by
    rw [and_p61_toNat]; exact Nat.mod_lt _ (by decide)
  have hk2 : (k2 &&& P61_BV64).toNat < 2 ^ 61 := by
    rw [and_p61_toNat]; exact Nat.mod_lt _ (by decide)
  have hm : (msg &&& P61_BV64).toNat < 2 ^ 61 := by
    rw [and_p61_toNat]; exact Nat.mod_lt _ (by decide)
  have hprod_lt : (k1 &&& P61_BV64).toNat * (msg &&& P61_BV64).toNat + (k2 &&& P61_BV64).toNat < 2 ^ 122 := by
    have h1 : (k1 &&& P61_BV64).toNat * (msg &&& P61_BV64).toNat ≤ (2 ^ 61 - 1) * (2 ^ 61 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 ^ 61 - 1) * (2 ^ 61 - 1) + 2 ^ 61 < 2 ^ 122 := by decide
    omega
  have hacc_nat :
      (((k1 &&& P61_BV64).zeroExtend 128 * (msg &&& P61_BV64).zeroExtend 128) +
        (k2 &&& P61_BV64).zeroExtend 128).toNat =
      (k1 &&& P61_BV64).toNat * (msg &&& P61_BV64).toNat + (k2 &&& P61_BV64).toNat := by
    have hk1_128 : (k1 &&& P61_BV64).toNat < 2 ^ 128 := Nat.lt_trans hk1 (by decide)
    have hk2_128 : (k2 &&& P61_BV64).toNat < 2 ^ 128 := Nat.lt_trans hk2 (by decide)
    have hm_128  : (msg &&& P61_BV64).toNat < 2 ^ 128 := Nat.lt_trans hm (by decide)
    have hmul_128 : (k1 &&& P61_BV64).toNat * (msg &&& P61_BV64).toNat < 2 ^ 128 := by
      have : 2 ^ 122 < 2 ^ 128 := by decide
      omega
    have htot_128 : (k1 &&& P61_BV64).toNat * (msg &&& P61_BV64).toNat + (k2 &&& P61_BV64).toNat < 2 ^ 128 :=
      Nat.lt_trans hprod_lt (by decide)
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
               Nat.mod_eq_of_lt hk1_128, Nat.mod_eq_of_lt hm_128, Nat.mod_eq_of_lt hk2_128,
               Nat.mod_eq_of_lt hmul_128, Nat.mod_eq_of_lt htot_128]
  rw [hwMersenne61Fold_toNat_eq_mod _ (by rw [hacc_nat]; exact hprod_lt), hacc_nat]

/-- **Headline Multi-Cycle MAC Correctness (`mac61_seq_correct`)**:
    From ANY initial state `s0` (idle, busy, or dirty), asserting `start = true` for 1 clock
    followed by 5 clocks with `start = false` (holding `k1, k2, msg` stable) keeps
    `busy = true, done = false` during steps 1..5 and completes after step 5 with
    `busy = false, done = true, acc = Mac61Tile.hwMac61 k1 k2 msg`. -/
theorem mac61_seq_correct (s0 : Mac61SeqState) (k1 k2 msg : BitVec 64) :
    let s1 := mac61SeqStep s0 true  k1 k2 msg
    let s2 := mac61SeqStep s1 false k1 k2 msg
    let s3 := mac61SeqStep s2 false k1 k2 msg
    let s4 := mac61SeqStep s3 false k1 k2 msg
    let s5 := mac61SeqStep s4 false k1 k2 msg
    let s6 := mac61SeqStep s5 false k1 k2 msg
    (mac61SeqBusy s1 = true  ∧ s1.done = false) ∧
    (mac61SeqBusy s2 = true  ∧ s2.done = false) ∧
    (mac61SeqBusy s3 = true  ∧ s3.done = false) ∧
    (mac61SeqBusy s4 = true  ∧ s4.done = false) ∧
    (mac61SeqBusy s5 = true  ∧ s5.done = false) ∧
    (mac61SeqBusy s6 = false ∧ s6.done = true ∧ s6.acc = hwMac61 k1 k2 msg) := by
  dsimp only
  let k1m := k1 &&& P61_BV64
  let k2m := k2 &&& P61_BV64
  let mm  := msg &&& P61_BV64
  have hk1 : k1m.toNat < 2 ^ 61 := by rw [and_p61_toNat]; exact Nat.mod_lt _ (by decide)
  have hk2 : k2m.toNat < 2 ^ 61 := by rw [and_p61_toNat]; exact Nat.mod_lt _ (by decide)
  have h1 : mac61SeqStep s0 true k1 k2 msg = { step := 1#3, acc := 0#64, done := false } := rfl
  let a1 := mac61SeqMulStep k1m 0#64 (mm.extractLsb' 48 16)
  let a2 := mac61SeqMulStep k1m a1   (mm.extractLsb' 32 16)
  let a3 := mac61SeqMulStep k1m a2   (mm.extractLsb' 16 16)
  let a4 := mac61SeqMulStep k1m a3   (mm.extractLsb' 0  16)
  let a5 := mac61SeqFinalStep k2m a4
  have h2 : mac61SeqStep { step := 1#3, acc := 0#64, done := false } false k1 k2 msg =
      { step := 2#3, acc := a1, done := false } := rfl
  have h3 : mac61SeqStep { step := 2#3, acc := a1, done := false } false k1 k2 msg =
      { step := 3#3, acc := a2, done := false } := rfl
  have h4 : mac61SeqStep { step := 3#3, acc := a2, done := false } false k1 k2 msg =
      { step := 4#3, acc := a3, done := false } := rfl
  have h5 : mac61SeqStep { step := 4#3, acc := a3, done := false } false k1 k2 msg =
      { step := 5#3, acc := a4, done := false } := rfl
  have h6 : mac61SeqStep { step := 5#3, acc := a4, done := false } false k1 k2 msg =
      { step := 0#3, acc := a5, done := true } := rfl
  rw [h1, h2, h3, h4, h5, h6]
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, ?_⟩⟩
  have hlt62 : ∀ n, n < 2 ^ 61 + 2 ^ 18 → n < 2 ^ 62 := by
    intro n hn
    have : 2 ^ 61 + 2 ^ 18 < 2 ^ 62 := by decide
    omega
  obtain ⟨ha1_b, ha1_m⟩ := mac61SeqMulStep_spec k1m 0#64 (mm.extractLsb' 48 16) hk1 (by decide)
  obtain ⟨ha2_b, ha2_m⟩ := mac61SeqMulStep_spec k1m a1   (mm.extractLsb' 32 16) hk1 (hlt62 _ ha1_b)
  obtain ⟨ha3_b, ha3_m⟩ := mac61SeqMulStep_spec k1m a2   (mm.extractLsb' 16 16) hk1 (hlt62 _ ha2_b)
  obtain ⟨ha4_b, ha4_m⟩ := mac61SeqMulStep_spec k1m a3   (mm.extractLsb' 0  16) hk1 (hlt62 _ ha3_b)
  have ha5_nat : a5.toNat = (a4.toNat + k2m.toNat) % P61 :=
    mac61SeqFinalStep_spec k2m a4 hk2 ha4_b
  let l3 := (mm.extractLsb' 48 16).toNat
  let l2 := (mm.extractLsb' 32 16).toNat
  let l1 := (mm.extractLsb' 16 16).toNat
  let l0 := (mm.extractLsb' 0  16).toNat
  have ha1_m' : a1.toNat % P61 = (k1m.toNat * l3) % P61 := by
    have h0 : (0#64).toNat * 2 ^ 16 = 0 := rfl
    show a1.toNat % P61 = (k1m.toNat * (mm.extractLsb' 48 16).toNat) % P61
    rw [ha1_m, h0, Nat.zero_add]
  have ha2_m' : a2.toNat % P61 = (k1m.toNat * (l3 * 2 ^ 16 + l2)) % P61 := by
    rw [ha2_m, Nat.add_mod, Nat.mul_mod, ha1_m', ← Nat.mul_mod, ← Nat.add_mod]
    congr 1
    rw [Nat.mul_add, Nat.mul_assoc]
  have ha3_m' : a3.toNat % P61 = (k1m.toNat * (l3 * 2 ^ 32 + l2 * 2 ^ 16 + l1)) % P61 := by
    rw [ha3_m, Nat.add_mod, Nat.mul_mod, ha2_m', ← Nat.mul_mod, ← Nat.add_mod]
    congr 1
    have hpow : 2 ^ 16 * 2 ^ 16 = 2 ^ 32 := by decide
    have halg : (k1m.toNat * (l3 * 2 ^ 16 + l2)) * 2 ^ 16 + k1m.toNat * l1 =
        k1m.toNat * (l3 * 2 ^ 32 + l2 * 2 ^ 16 + l1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, hpow,
          Nat.mul_assoc, Nat.mul_add, Nat.mul_add]
    exact halg
  have ha4_m' : a4.toNat % P61 = (k1m.toNat * mm.toNat) % P61 := by
    rw [ha4_m, Nat.add_mod, Nat.mul_mod, ha3_m', ← Nat.mul_mod, ← Nat.add_mod]
    congr 1
    have hdecomp : l3 * 2 ^ 48 + l2 * 2 ^ 32 + l1 * 2 ^ 16 + l0 = mm.toNat :=
      bv64_four_limb_decomp mm
    have hpow1 : 2 ^ 32 * 2 ^ 16 = 2 ^ 48 := by decide
    have hpow2 : 2 ^ 16 * 2 ^ 16 = 2 ^ 32 := by decide
    calc (k1m.toNat * (l3 * 2 ^ 32 + l2 * 2 ^ 16 + l1)) * 2 ^ 16 + k1m.toNat * l0
        = k1m.toNat * (l3 * 2 ^ 48 + l2 * 2 ^ 32 + l1 * 2 ^ 16 + l0) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul,
                Nat.mul_assoc, Nat.mul_assoc, hpow1,
                Nat.mul_assoc, Nat.mul_assoc, hpow2,
                Nat.mul_assoc, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      _ = k1m.toNat * mm.toNat := by rw [hdecomp]
  apply BitVec.eq_of_toNat_eq
  rw [ha5_nat, Nat.add_mod, ha4_m', ← Nat.add_mod, hwMac61_toNat_eq]

/-- **Multi-Cycle Crypto Refinement (`mac61_seq_eq_wcMac61`)**:
    For all keys and messages in `Fin P61`, the 6-clock multi-cycle MAC equals
    `PhysProofISA.ItsCrypto.wcMac61 k1 k2 msg`. -/
theorem mac61_seq_eq_wcMac61 (s0 : Mac61SeqState) (k1 k2 msg : Fin P61) :
    (mac61SeqRun s0 (BitVec.ofNat 64 k1.val) (BitVec.ofNat 64 k2.val) (BitVec.ofNat 64 msg.val)
      [true, false, false, false, false, false]).acc.toNat = (wcMac61 k1 k2 msg).val := by
  let bk1 := BitVec.ofNat 64 k1.val
  let bk2 := BitVec.ofNat 64 k2.val
  let bm  := BitVec.ofNat 64 msg.val
  have h := (mac61_seq_correct s0 bk1 bk2 bm).2.2.2.2.2.2.2
  change (mac61SeqStep (mac61SeqStep (mac61SeqStep (mac61SeqStep (mac61SeqStep
    (mac61SeqStep s0 true bk1 bk2 bm) false bk1 bk2 bm) false bk1 bk2 bm)
    false bk1 bk2 bm) false bk1 bk2 bm) false bk1 bk2 bm).acc.toNat = _
  rw [h, hwMac61_eq_wcMac61]

/-- Once idle (`step = 0`), holding `start = false` preserves `step = 0`, `acc`, and `done`
    for any number of subsequent clock cycles. -/
theorem mac61_seq_holds_idle (s : Mac61SeqState) (hs : s.step = 0#3)
    (k1 k2 msg : BitVec 64) :
    ∀ n : Nat, mac61SeqRun s k1 k2 msg (List.replicate n false) = s
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, mac61SeqRun]
    have hstep : mac61SeqStep s false k1 k2 msg = s := by
      cases s with
      | mk st ac dn =>
        simp only at hs
        subst hs
        rfl
    rw [hstep]
    exact mac61_seq_holds_idle s hs k1 k2 msg n

/-- **IR-Level Multi-Cycle Correctness (`ir_mac61_seq_correct`)**:
    Lifts `mac61_seq_correct` directly onto the emitted `mac61SeqModule` IR AST:
    starting from ANY state `s0`, 1 clock with `start = true` + 5 clocks with `start = false`
    keeps `busy = 1, done = 0` on steps 1..5 and produces `busy = 0, done = 1`,
    `tag_out = (hwMac61 k1 k2 msg).zeroExtend 128`, and
    `verify_ok = if hwMac61 k1 k2 msg = expectedTag then 1 else 0`. -/
theorem ir_mac61_seq_correct (s0 : Mac61SeqState) (k1 k2 msg expectedTag : BitVec 64) :
    let s1 := irMac61SeqStep s0 true  k1 k2 msg expectedTag
    let s2 := irMac61SeqStep s1 false k1 k2 msg expectedTag
    let s3 := irMac61SeqStep s2 false k1 k2 msg expectedTag
    let s4 := irMac61SeqStep s3 false k1 k2 msg expectedTag
    let s5 := irMac61SeqStep s4 false k1 k2 msg expectedTag
    let s6 := irMac61SeqStep s5 false k1 k2 msg expectedTag
    let o1 := evalWires (mkMac61SeqEnv s1 false k1 k2 msg expectedTag) mac61SeqModule.wires
    let o2 := evalWires (mkMac61SeqEnv s2 false k1 k2 msg expectedTag) mac61SeqModule.wires
    let o3 := evalWires (mkMac61SeqEnv s3 false k1 k2 msg expectedTag) mac61SeqModule.wires
    let o4 := evalWires (mkMac61SeqEnv s4 false k1 k2 msg expectedTag) mac61SeqModule.wires
    let o5 := evalWires (mkMac61SeqEnv s5 false k1 k2 msg expectedTag) mac61SeqModule.wires
    let o6 := evalWires (mkMac61SeqEnv s6 false k1 k2 msg expectedTag) mac61SeqModule.wires
    (o1 "busy" = 1#128 ∧ o1 "done" = 0#128) ∧
    (o2 "busy" = 1#128 ∧ o2 "done" = 0#128) ∧
    (o3 "busy" = 1#128 ∧ o3 "done" = 0#128) ∧
    (o4 "busy" = 1#128 ∧ o4 "done" = 0#128) ∧
    (o5 "busy" = 1#128 ∧ o5 "done" = 0#128) ∧
    (o6 "busy" = 0#128 ∧ o6 "done" = 1#128 ∧
     o6 "tag_out" = (hwMac61 k1 k2 msg).zeroExtend 128 ∧
     o6 "verify_ok" = if hwMac61 k1 k2 msg = expectedTag then 1#128 else 0#128) := by
  dsimp only
  simp only [ir_mac61_seq_step]
  have hc := mac61_seq_correct s0 k1 k2 msg
  rcases hc with ⟨⟨hb1, hd1⟩, ⟨hb2, hd2⟩, ⟨hb3, hd3⟩, ⟨hb4, hd4⟩, ⟨hb5, hd5⟩, ⟨hb6, hd6, hacc6⟩⟩
  have ho1 := ir_mac61_seq_outputs (mac61SeqStep s0 true k1 k2 msg) false k1 k2 msg expectedTag
  have ho2 := ir_mac61_seq_outputs (mac61SeqStep (mac61SeqStep s0 true k1 k2 msg) false k1 k2 msg) false k1 k2 msg expectedTag
  have ho3 := ir_mac61_seq_outputs (mac61SeqStep (mac61SeqStep (mac61SeqStep s0 true k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg expectedTag
  have ho4 := ir_mac61_seq_outputs (mac61SeqStep (mac61SeqStep (mac61SeqStep (mac61SeqStep s0 true k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg expectedTag
  have ho5 := ir_mac61_seq_outputs (mac61SeqStep (mac61SeqStep (mac61SeqStep (mac61SeqStep (mac61SeqStep s0 true k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg expectedTag
  have ho6 := ir_mac61_seq_outputs (mac61SeqStep (mac61SeqStep (mac61SeqStep (mac61SeqStep (mac61SeqStep (mac61SeqStep s0 true k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg) false k1 k2 msg expectedTag
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [ho1.1, hb1]; rfl
  · rw [ho1.2.1, hd1]; rfl
  · rw [ho2.1, hb2]; rfl
  · rw [ho2.2.1, hd2]; rfl
  · rw [ho3.1, hb3]; rfl
  · rw [ho3.2.1, hd3]; rfl
  · rw [ho4.1, hb4]; rfl
  · rw [ho4.2.1, hd4]; rfl
  · rw [ho5.1, hb5]; rfl
  · rw [ho5.2.1, hd5]; rfl
  · rw [ho6.1, hb6]; rfl
  · rw [ho6.2.1, hd6]; rfl
  · rw [ho6.2.2.1, hacc6]
  · rw [ho6.2.2.2]
    unfold mac61SeqVerifyOk
    rw [hd6, hacc6, Bool.true_and]
    by_cases heq : hwMac61 k1 k2 msg = expectedTag
    · subst heq; simp
    · rw [beq_false_of_ne heq]; simp [heq]

/-! ### Theorem 3: Constant-Time Data-Independent Latency -/

/-- **Single-Step Constant-Time Control Independence (`mac61_seq_latency_data_independent`)**:
    For ANY two states agreeing on `(step, done)` and ANY secret triples `(k1A, k2A, msgA)` vs
    `(k1B, k2B, msgB)`, the next `step`, `done`, and `busy` control signals are identical. -/
theorem mac61_seq_latency_data_independent (sA sB : Mac61SeqState)
    (hStep : sA.step = sB.step) (hDone : sA.done = sB.done)
    (start : Bool) (k1A k2A msgA k1B k2B msgB : BitVec 64) :
    let nA := mac61SeqStep sA start k1A k2A msgA
    let nB := mac61SeqStep sB start k1B k2B msgB
    nA.step = nB.step ∧ nA.done = nB.done ∧ mac61SeqBusy nA = mac61SeqBusy nB := by
  dsimp only
  unfold mac61SeqStep mac61SeqBusy
  cases start
  · simp only [Bool.false_eq_true, ↓reduceIte, hStep, hDone]
    cases mac61SeqIsMulStep sB.step
    · cases (sB.step == 5#3) <;> simp
    · simp
  · simp

/-- **Multi-Cycle Trace Constant-Time Independence (`mac61_seq_trace_data_independent`)**:
    Over ANY sequence of `start` strobes, the control trace `(step, done, busy)` is completely
    independent of `(k1, k2, msg)`. -/
theorem mac61_seq_trace_data_independent :
    ∀ (starts : List Bool) (sA sB : Mac61SeqState),
      sA.step = sB.step → sA.done = sB.done →
      ∀ (k1A k2A msgA k1B k2B msgB : BitVec 64),
        let rA := mac61SeqRun sA k1A k2A msgA starts
        let rB := mac61SeqRun sB k1B k2B msgB starts
        rA.step = rB.step ∧ rA.done = rB.done ∧ mac61SeqBusy rA = mac61SeqBusy rB
  | [], sA, sB, hStep, hDone, _, _, _, _, _, _ => by
    simp only [mac61SeqRun, mac61SeqBusy, hStep, hDone, and_self]
  | st :: rest, sA, sB, hStep, hDone, k1A, k2A, msgA, k1B, k2B, msgB => by
    simp only [mac61SeqRun]
    have h1 := mac61_seq_latency_data_independent sA sB hStep hDone st k1A k2A msgA k1B k2B msgB
    exact mac61_seq_trace_data_independent rest _ _ h1.1 h1.2.1 k1A k2A msgA k1B k2B msgB

/-- **IR-Level Constant-Time Control Independence (`ir_mac61_seq_control_data_independent`)**:
    In `mac61SeqModule`'s IR AST, the control outputs `busy` and `done` and next control registers
    `step` and `done_reg` are bit-identical across arbitrary secret `(k1, k2, msg)` inputs. -/
theorem ir_mac61_seq_control_data_independent (sA sB : Mac61SeqState)
    (hStep : sA.step = sB.step) (hDone : sA.done = sB.done)
    (start : Bool) (k1A k2A msgA expA k1B k2B msgB expB : BitVec 64) :
    let outA := evalWires (mkMac61SeqEnv sA start k1A k2A msgA expA) mac61SeqModule.wires
    let outB := evalWires (mkMac61SeqEnv sB start k1B k2B msgB expB) mac61SeqModule.wires
    let nA := irMac61SeqStep sA start k1A k2A msgA expA
    let nB := irMac61SeqStep sB start k1B k2B msgB expB
    outA "busy" = outB "busy" ∧
    outA "done" = outB "done" ∧
    nA.step = nB.step ∧
    nA.done = nB.done := by
  dsimp only
  have hoA := ir_mac61_seq_outputs sA start k1A k2A msgA expA
  have hoB := ir_mac61_seq_outputs sB start k1B k2B msgB expB
  have h1 := mac61_seq_latency_data_independent sA sB hStep hDone start k1A k2A msgA k1B k2B msgB
  rw [hoA.1, hoB.1, hoA.2.1, hoB.2.1, ir_mac61_seq_step, ir_mac61_seq_step]
  refine ⟨?_, ?_, h1.1, h1.2.1⟩
  · unfold mac61SeqBusy; rw [hStep]
  · rw [hDone]

/-! ### Positive Witness & Single-Bit Negative Control Mutant -/

/-- **Positive Witness (`mac61_seq_positive_witness`)**:
    Starting from a dirty mid-flight state `{ step := 3, acc := 0xDEADBEEF, done := true }`,
    `pp_mac61_seq` computes exact tags `307` for `(7, 13, 42)` and `1` for `(P61-1, 0, P61-1)`. -/
theorem mac61_seq_positive_witness :
    let dirty : Mac61SeqState := { step := 3#3, acc := 0xDEADBEEF#64, done := true }
    let r1 := mac61SeqRun dirty 7#64 13#64 42#64 [true, false, false, false, false, false]
    let r2 := mac61SeqRun dirty 0x1FFFFFFFFFFFFFFE#64 0#64 0x1FFFFFFFFFFFFFFE#64
                [true, false, false, false, false, false]
    r1.done = true ∧ r1.acc = 307#64 ∧ mac61SeqVerifyOk r1 307#64 = true ∧
    r2.done = true ∧ r2.acc = 1#64 ∧ mac61SeqVerifyOk r2 1#64 = true := by
  decide

/-- Single-bit mutant: drops bit 60 in `foldLo` (`extractLsb' 0 60` instead of `61`). -/
def mac61SeqMulStepMutant (k1_m acc : BitVec 64) (limb : BitVec 16) : BitVec 64 :=
  let raw : BitVec 80 := (acc.zeroExtend 80 <<< 16) + (k1_m.zeroExtend 80 * limb.zeroExtend 80)
  let foldLo : BitVec 64 := (raw.extractLsb' 0 60).zeroExtend 64 -- BUG: drops bit 60!
  let foldHi : BitVec 64 := (raw.extractLsb' 61 19).zeroExtend 64
  foldLo + foldHi

def mac61SeqStepMutant (s : Mac61SeqState) (start : Bool) (k1 k2 msg : BitVec 64) : Mac61SeqState :=
  let k1_m  := k1 &&& P61_BV64
  let k2_m  := k2 &&& P61_BV64
  let msg_m := msg &&& P61_BV64
  if start then
    { step := 1#3, acc := 0#64, done := false }
  else if mac61SeqIsMulStep s.step then
    { step := s.step + 1#3
    , acc  := mac61SeqMulStepMutant k1_m s.acc (mac61Limb msg_m s.step)
    , done := false }
  else if s.step == 5#3 then
    { step := 0#3
    , acc  := mac61SeqFinalStep k2_m s.acc
    , done := true }
  else
    { step := 0#3, acc := s.acc, done := s.done }

def mac61SeqRunMutant (s : Mac61SeqState) (k1 k2 msg : BitVec 64) : List Bool → Mac61SeqState
  | [] => s
  | st :: rest => mac61SeqRunMutant (mac61SeqStepMutant s st k1 k2 msg) k1 k2 msg rest

/-- **Negative Control Mutant (`mac61_seq_mutant_wrong`)**:
    Dropping a single bit (bit 60) in the Horner fold breaks exactness on `(1, 0, 2^60)`:
    the real design produces `2^60`, while the mutant produces `0`. -/
theorem mac61_seq_mutant_wrong :
    let rMut := mac61SeqRunMutant mac61SeqReset 1#64 0#64 (1#64 <<< 60)
                  [true, false, false, false, false, false]
    let rReal := mac61SeqRun mac61SeqReset 1#64 0#64 (1#64 <<< 60)
                   [true, false, false, false, false, false]
    rMut.acc ≠ hwMac61 1#64 0#64 (1#64 <<< 60) ∧
    rReal.acc = hwMac61 1#64 0#64 (1#64 <<< 60) := by
  decide

end PhysProofSoC.Mac61Seq
