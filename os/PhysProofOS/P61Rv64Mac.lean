import PhysProofISA.Rv64Isa
import PhysProofISA.Stage3Isa
import PhysProofISA.ExecView
import PhysProofISA.ItsCrypto

/-!
# PhysProofOS.P61Rv64Mac — Bare-Metal $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC in RV64GC

Mechanically verifies **pure, branchless, constant-time bare-metal RV64GC (RV64I + RV64M)** machine
code for Mersenne-prime field multiplication and Wegman–Carter information-theoretic authentication
over $\mathbb{F}_{2^{61}-1}$ (`P61 = 2^61 - 1`) executing directly on the `PhysProofISA.Stage3Isa`
hardware model (`Stage3State` / `stepStage3` / `runStage3`) with **0 `sorry`**, **0 `Lean.ofReduceBool`**,
and **0 custom axioms** (strictly `⊆ [propext, Classical.choice, Quot.sound]`):

## Register ABI (Standard RV64GC Calling Convention)
- Inputs:
  - `a0` (`x10`): operand `a` (for `p61MulRoutine`) or multiplicative key `k1` (`< P61`)
  - `a1` (`x11`): operand `b` (for `p61MulRoutine`) or message block `msg` (`< P61`)
  - `a2` (`x12`): one-time additive mask `k2` (`< P61`, for `wcMac61Routine` / `wcVerify61Routine`)
  - `a3` (`x13`): expected authentication tag `expectedTag` (for `wcVerify61Routine`)
- Scratch clobbered: `t0` (`x5`), `t1` (`x6`), `t2` (`x7`), `t3` (`x28`; holds `P61 = 0x1FFF_FFFF_FFFF_FFFF`)
- Preserved: `a1`, `a2`, `a3`, all callee-saved / other architectural GPRs, all memory & CSRs
- Output in `a0` (`x10`):
  - `p61MulRoutine` (16 insns / 64 B / 16 cycles): exact `(a * b) mod P61`
  - `wcMac61Routine` (21 insns / 84 B / 21 cycles): exact `(k1 * msg + k2) mod P61`
  - `wcVerify61Routine` (23 insns / 92 B / 23 cycles): constant-time `1#64` iff authentic, `0#64` iff tampered

## Universally Quantified Kernel-Verified Theorems
1. `p61Mul_math_exact`: For ALL `a b : BitVec 64` (`< P61`), the folded branchless Mersenne
   reduction computes exact `BitVec.ofNat 64 ((a.toNat * b.toNat) % P61)`.
2. `p61MulRoutine_exec_exact`: For ALL `a b < P61` and ANY M-mode ROM-ready `Stage3State`,
   `runStage3 16 st` lands at `st.pc + 64` with `a0 = fpMul P61 a b`.
3. `wcMac61Routine_exec_exact`: For ALL `k1 k2 msg < P61` and ANY M-mode ROM-ready `Stage3State`,
   `runStage3 21 st` lands at `st.pc + 84` with `a0 = wcMac61 k1 k2 msg`.
4. `wcVerify61Routine_accepts_authentic`: Authentic `(k1, k2, msg, tag)` ALWAYS returns `a0 = 1#64`.
5. `wcVerify61Routine_rejects_any_tamper`: Any distinct message `msg2 ≠ msg1` under nonzero `k1`
   ALWAYS returns `a0 = 0#64` (unconditional via `PhysProofISA.ItsCrypto.p61_prime`).
6. `wcVerify61Routine_rejects_single_bit_flip`: Flipping ANY bit `bit < 60` in any `< 2^60` message
   under `0 < k1 < P61` ALWAYS returns `a0 = 0#64`.
7. `wcMac61Routine_is_branchless`: Structural constant-time theorem — zero conditional branches
   (and zero jumps, divisions, or memory accesses) in `p61MulRoutine`, `wcMac61Routine`, and
   `wcVerify61Routine`.
-/

namespace PhysProofOS.P61Rv64Mac

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.ItsCrypto

/-! ### Part 1: Register ABI & Bare-Metal Branchless RV64GC Routines -/

/-- 64-bit bitvector representation of the Stage-1 Mersenne prime `P61 = 2^61 - 1`. -/
def P61_BV : BitVec 64 := 0x1FFFFFFFFFFFFFFF#64

-- RISC-V ABI register encodings used by the bare-metal MAC routines
def REG_X0 : BitVec 5 := 0#5
def REG_T0 : BitVec 5 := 5#5
def REG_T1 : BitVec 5 := 6#5
def REG_T2 : BitVec 5 := 7#5
def REG_A0 : BitVec 5 := 10#5
def REG_A1 : BitVec 5 := 11#5
def REG_A2 : BitVec 5 := 12#5
def REG_A3 : BitVec 5 := 13#5
def REG_T3 : BitVec 5 := 28#5

/-- Pure branchless RV64I+M Mersenne-prime field multiplication (`16` instructions, `64` bytes):
    computes `a0 := (a0 * a1) mod (2^61 - 1)` in constant time with zero branches, zero divisions,
    and zero memory accesses. Leaves `t3 = 0x1FFF_FFFF_FFFF_FFFF = P61`. -/
def p61MulRoutine : List (BitVec 32) :=
  [ encAddi  REG_T3 REG_X0 (-1#12)   -- 0:  t3 := 0xFFFF_FFFF_FFFF_FFFF
  , encSrli  REG_T3 REG_T3 3#6       -- 1:  t3 := 0x1FFF_FFFF_FFFF_FFFF (= P61 = 2^61 - 1)
  , encMul   REG_T0 REG_A0 REG_A1    -- 2:  t0 := lo = (a * b) mod 2^64
  , encMulhu REG_T1 REG_A0 REG_A1    -- 3:  t1 := hi = (a * b) >>> 64
  , encAnd   REG_T2 REG_T0 REG_T3    -- 4:  t2 := r0 = lo &&& P61 (< 2^61)
  , encSrli  REG_T0 REG_T0 61#6      -- 5:  t0 := lo >>> 61 (bits [63:61])
  , encSlli  REG_T1 REG_T1 3#6       -- 6:  t1 := hi <<< 3  (bits [121:64] << 3)
  , encOr    REG_T1 REG_T1 REG_T0    -- 7:  t1 := r1 = (hi <<< 3) ||| (lo >>> 61)
  , encAdd   REG_T0 REG_T2 REG_T1    -- 8:  t0 := s  = r0 + r1 (< 2^62)
  , encAnd   REG_T1 REG_T0 REG_T3    -- 9:  t1 := s &&& P61
  , encSrli  REG_T0 REG_T0 61#6      -- 10: t0 := s >>> 61 (∈ {0, 1})
  , encAdd   REG_A0 REG_T1 REG_T0    -- 11: a0 := t = (s &&& P61) + (s >>> 61) (≤ P61)
  , encSltu  REG_T0 REG_A0 REG_T3    -- 12: t0 := (a0 <u P61) ? 1 : 0
  , encAddi  REG_T0 REG_T0 (-1#12)   -- 13: t0 := (a0 <u P61) ? 0 : -1
  , encAnd   REG_T0 REG_T0 REG_T3    -- 14: t0 := (a0 <u P61) ? 0 : P61
  , encSub   REG_A0 REG_A0 REG_T0    -- 15: a0 := (a0 <u P61) ? a0 : a0 - P61
  ]

/-- Constant-time branchless modular addition tail (`5` instructions, `20` bytes):
    given `a0 < P61`, `a2 < P61`, and `t3 = P61`, computes `a0 := (a0 + a2) mod P61`. -/
def wcMac61AddTail : List (BitVec 32) :=
  [ encAdd   REG_A0 REG_A0 REG_A2    -- 16: a0 := a0 + k2 (< 2 * P61)
  , encSltu  REG_T0 REG_A0 REG_T3    -- 17: t0 := (a0 <u P61) ? 1 : 0
  , encAddi  REG_T0 REG_T0 (-1#12)   -- 18: t0 := (a0 <u P61) ? 0 : -1
  , encAnd   REG_T0 REG_T0 REG_T3    -- 19: t0 := (a0 <u P61) ? 0 : P61
  , encSub   REG_A0 REG_A0 REG_T0    -- 20: a0 := (a0 <u P61) ? a0 : a0 - P61
  ]

/-- Pure branchless RV64GC Wegman–Carter MAC routine over $\mathbb{F}_{2^{61}-1}$
    (`21` instructions, `84` bytes):
    inputs `a0 = k1`, `a1 = msg`, `a2 = k2` (all `< P61`);
    returns `a0 = (k1 * msg + k2) mod P61 = wcMac61 k1 k2 msg`. -/
def wcMac61Routine : List (BitVec 32) :=
  p61MulRoutine ++ wcMac61AddTail

/-- Constant-time tag-equality verification tail (`2` instructions, `8` bytes):
    computes `a0 := (a0 == a3) ? 1 : 0` with zero secret-dependent branches. -/
def wcVerify61CmpTail : List (BitVec 32) :=
  [ encXor   REG_T0 REG_A0 REG_A3    -- 21: t0 := computed_tag ^^^ expected_tag
  , encSltiu REG_A0 REG_T0 1#12      -- 22: a0 := (t0 <u 1) ? 1 : 0  (i.e. t0 == 0)
  ]

/-- Pure branchless RV64GC Wegman–Carter MAC verification routine (`23` instructions, `92` bytes):
    inputs `a0 = k1`, `a1 = msg`, `a2 = k2` (all `< P61`), `a3 = expectedTag`;
    returns `a0 = 1#64` iff `expectedTag = wcMac61 k1 k2 msg`, else `a0 = 0#64`. -/
def wcVerify61Routine : List (BitVec 32) :=
  wcMac61Routine ++ wcVerify61CmpTail

theorem p61MulRoutine_length     : p61MulRoutine.length     = 16 := rfl
theorem wcMac61Routine_length    : wcMac61Routine.length    = 21 := rfl
theorem wcVerify61Routine_length : wcVerify61Routine.length = 23 := rfl

/-! ### Part 2: Pure BitVec 64 Arithmetic Specification & `p61Mul_math_exact` -/

/-- Exact branchless conditional subtraction of `P61`: computes `x mod P61` for any `x < 2 * P61`. -/
def p61CondSub (x : BitVec 64) : BitVec 64 :=
  let lt   : BitVec 64 := if BitVec.ult x P61_BV then 1#64 else 0#64
  let mask : BitVec 64 := (lt + (-1#12).signExtend 64) &&& P61_BV
  x - mask

/-- Pure `BitVec 64` mirror of the 16-instruction `p61MulRoutine` arithmetic dataflow. -/
def p61MulBv (a b : BitVec 64) : BitVec 64 :=
  let p61 := ((-1#12).signExtend 64) >>> 3
  let lo  := a * b
  let hi  := BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)
  let r0  := lo &&& p61
  let r1  := (hi <<< 3) ||| (lo >>> 61)
  let s   := r0 + r1
  let t   := (s &&& p61) + (s >>> 61)
  let lt  : BitVec 64 := if BitVec.ult t p61 then 1#64 else 0#64
  let m   := (lt + (-1#12).signExtend 64) &&& p61
  t - m

/-- Pure `BitVec 64` mirror of `wcMac61Routine` arithmetic dataflow. -/
def wcMac61Bv (k1 msg k2 : BitVec 64) : BitVec 64 :=
  p61CondSub (p61MulBv k1 msg + k2)

/-- Pure `BitVec 64` mirror of `wcVerify61Routine` arithmetic dataflow. -/
def wcVerify61Bv (k1 msg k2 expectedTag : BitVec 64) : BitVec 64 :=
  if BitVec.ult (wcMac61Bv k1 msg k2 ^^^ expectedTag) ((1#12).signExtend 64) then 1#64 else 0#64

private theorem p61_const_eq : ((-1#12).signExtend 64 >>> 3) = P61_BV := by
  decide

private theorem p61_bv_toNat : P61_BV.toNat = P61 := by
  decide

private theorem p61_lt_2p64 : P61 < 2 ^ 64 := by
  decide

private theorem two_p61_lt_2p64 : 2 * P61 < 2 ^ 64 := by
  decide

private theorem p61_val : P61 = 2 ^ 61 - 1 := rfl

/-- Pure kernel proof: masking a 64-bit word with `P61_BV = 2^61 - 1` equals `x.toNat % 2^61`. -/
private theorem bv64_and_P61_toNat (x : BitVec 64) :
    (x &&& P61_BV).toNat = x.toNat % 2 ^ 61 := by
  rw [BitVec.toNat_and, p61_bv_toNat, p61_val]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < 61 <;> simp [hi]

/-- Pure kernel proof: for `r < 8`, `(q * 8) ||| r = q * 8 + r`. -/
private theorem nat_mul8_or_eq_add (q r : Nat) (hr : r < 8) :
    (q * 8) ||| r = q * 8 + r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 3
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
      have h1 : q * 8 % 2 = 0 := by omega
      have h2 : (q * 8 + r) % 2 = r % 2 := by omega
      simp [h1, h2]
    · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h1 : (q * 8) / 2 ^ 1 % 2 = 0 := by omega
      have h2 : (q * 8 + r) / 2 ^ 1 % 2 = r / 2 ^ 1 % 2 := by omega
      simp [h1, h2]
    · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h1 : (q * 8) / 2 ^ 2 % 2 = 0 := by omega
      have h2 : (q * 8 + r) / 2 ^ 2 % 2 = r / 2 ^ 2 % 2 := by omega
      simp [h1, h2]
  · have hge : 3 ≤ i := by omega
    have hrpow : r < 2 ^ i := by
      have hpow : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      omega
    have hrbit : r.testBit i = false := Nat.testBit_lt_two_pow hrpow
    rw [hrbit, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      have : i = 3 + (i - 3) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hdiv1 : (q * 8) / 8 = q := Nat.mul_div_cancel q (by decide : 0 < 8)
    have hdiv2 : (q * 8 + r) / 8 = q := by omega
    rw [hdiv1, hdiv2]

/-- Pure kernel proof: combining `(hi <<< 3) ||| lo3` when `hi < 2^58` and `lo3 < 8`
    yields exact `hi * 8 + lo3` with zero wraparound. -/
private theorem bv64_or_shift3_toNat (hi lo3 : BitVec 64)
    (hhi : hi.toNat < 2 ^ 58) (hlo : lo3.toNat < 8) :
    ((hi <<< 3) ||| lo3).toNat = hi.toNat * 8 + lo3.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft]
  have hsh : hi.toNat * 2 ^ 3 < 2 ^ 64 := by omega
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh]
  exact nat_mul8_or_eq_add hi.toNat lo3.toNat hlo

/-- Pure kernel proof of branchless conditional subtraction `p61CondSub`:
    for ANY `x : BitVec 64` with `x.toNat < 2 * P61`, `p61CondSub x = BitVec.ofNat 64 (x.toNat % P61)`. -/
theorem p61CondSub_exact (x : BitVec 64) (hx : x.toNat < 2 * P61) :
    p61CondSub x = BitVec.ofNat 64 (x.toNat % P61) := by
  unfold p61CondSub
  have hlt_iff : BitVec.ult x P61_BV = decide (x.toNat < P61) := rfl
  rw [hlt_iff]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : P61 < 2 ^ 64))]
  by_cases h : x.toNat < P61
  · simp only [h, decide_true, ite_true]
    have hm0 : ((1#64 + (-1#12).signExtend 64) &&& P61_BV) = 0#64 := by decide
    rw [hm0, BitVec.sub_zero, Nat.mod_eq_of_lt h]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have hm1 : ((0#64 + (-1#12).signExtend 64) &&& P61_BV) = P61_BV := by decide
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have hjlt : j < P61 := Nat.lt_of_add_lt_add_left (Nat.two_mul P61 ▸ hj ▸ hx)
    rw [hm1, BitVec.toNat_sub, show P61_BV.toNat = P61 from rfl, hj, ← Nat.add_assoc, show 2 ^ 64 - P61 + P61 = 2 ^ 64 from rfl,
      Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt (Nat.lt_trans hjlt (by decide))]

/-- Stronger helper: `p61MulBv` is bit-exact for ALL `a.toNat ≤ P61` and `b.toNat ≤ P61`. -/
theorem p61Mul_math_exact_le (a b : BitVec 64) (ha : a.toNat ≤ P61) (hb : b.toNat ≤ P61) :
    p61MulBv a b = BitVec.ofNat 64 ((a.toNat * b.toNat) % P61) := by
  unfold p61MulBv
  dsimp only
  rw [p61_const_eq]
  change p61CondSub _ = _
  let P : Nat := a.toNat * b.toNat
  let lo : BitVec 64 := a * b
  let hi : BitVec 64 := BitVec.ofNat 64 (P >>> 64)
  let r0 : BitVec 64 := lo &&& P61_BV
  let lo3 : BitVec 64 := lo >>> 61
  let r1 : BitVec 64 := (hi <<< 3) ||| lo3
  let s : BitVec 64 := r0 + r1
  let t : BitVec 64 := (s &&& P61_BV) + (s >>> 61)
  change p61CondSub t = BitVec.ofNat 64 (P % P61)
  have hP_le : P ≤ P61 * P61 := Nat.mul_le_mul ha hb
  have hP_lt122 : P < 2 ^ 122 := by
    have : P61 * P61 < 2 ^ 122 := by decide
    omega
  have hlo_toNat : lo.toNat = P % 2 ^ 64 := by
    show (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64
    exact BitVec.toNat_mul a b
  have hhi_lt58 : P / 2 ^ 64 < 2 ^ 58 := by
    have : 2 ^ 122 = 2 ^ 58 * 2 ^ 64 := by decide
    omega
  have hhi_toNat : hi.toNat = P / 2 ^ 64 := by
    show (BitVec.ofNat 64 (P >>> 64)).toNat = P / 2 ^ 64
    rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hlo3_toNat : lo3.toNat = lo.toNat / 2 ^ 61 := by
    show (lo >>> 61).toNat = lo.toNat / 2 ^ 61
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlo3_lt8 : lo3.toNat < 8 := by
    have : lo.toNat < 2 ^ 64 := lo.isLt
    omega
  have hr0_toNat : r0.toNat = lo.toNat % 2 ^ 61 := bv64_and_P61_toNat lo
  have hr1_toNat : r1.toNat = hi.toNat * 8 + lo3.toNat :=
    bv64_or_shift3_toNat hi lo3 (by omega) hlo3_lt8
  have hP_decomp : P = r1.toNat * 2 ^ 61 + r0.toNat := by
    have hdiv64 : P = (P / 2 ^ 64) * 2 ^ 64 + P % 2 ^ 64 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod P (2 ^ 64)).symm
    have hdiv61 : lo.toNat = (lo.toNat / 2 ^ 61) * 2 ^ 61 + lo.toNat % 2 ^ 61 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod lo.toNat (2 ^ 61)).symm
    have h64 : (2 : Nat) ^ 64 = 8 * 2 ^ 61 := by decide
    rw [hr1_toNat, hr0_toNat, hhi_toNat, hlo3_toNat, Nat.add_mul, Nat.mul_assoc, ← h64,
        Nat.add_assoc, ← hdiv61, hlo_toNat, ← hdiv64]
  have hr0_le : r0.toNat ≤ 2 ^ 61 - 1 := by
    have : lo.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    omega
  have hr1_le : r1.toNat ≤ 2 ^ 61 - 2 := by
    have hsq : P61 * P61 = (2 ^ 61 - 2) * 2 ^ 61 + 1 := by decide
    omega
  have hs_toNat : s.toNat = r0.toNat + r1.toNat := by
    show (r0 + r1).toNat = r0.toNat + r1.toNat
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hs_le : s.toNat ≤ 2 ^ 62 - 3 := by omega
  have ht_toNat : t.toNat = s.toNat % 2 ^ 61 + s.toNat / 2 ^ 61 := by
    show ((s &&& P61_BV) + (s >>> 61)).toNat = s.toNat % 2 ^ 61 + s.toNat / 2 ^ 61
    rw [BitVec.toNat_add, bv64_and_P61_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hmod_lt : s.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    have hdiv_le : s.toNat / 2 ^ 61 ≤ 1 := by omega
    exact Nat.mod_eq_of_lt (by omega)
  have ht_le_P61 : t.toNat ≤ P61 := by
    by_cases hlt : s.toNat < 2 ^ 61
    · have hdiv0 : s.toNat / 2 ^ 61 = 0 := Nat.div_eq_of_lt hlt
      have hmod0 : s.toNat % 2 ^ 61 = s.toNat := Nat.mod_eq_of_lt hlt
      rw [ht_toNat, hdiv0, hmod0, p61_val]; omega
    · have hdiv1 : s.toNat / 2 ^ 61 = 1 := by omega
      have hmod1 : s.toNat % 2 ^ 61 = s.toNat - 2 ^ 61 := by
        have : s.toNat = (s.toNat - 2 ^ 61) + 2 ^ 61 := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ht_toNat, hdiv1, hmod1, p61_val]; omega
  have hP_mod : P % P61 = t.toNat % P61 := by
    have h261 : 2 ^ 61 = P61 + 1 := by decide
    have hs_decomp : s.toNat = (s.toNat / 2 ^ 61) * 2 ^ 61 + s.toNat % 2 ^ 61 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod s.toNat (2 ^ 61)).symm
    have hP_eq : P = t.toNat + P61 * (r1.toNat + s.toNat / 2 ^ 61) := by
      rw [Nat.mul_add]
      have h1 : r1.toNat * 2 ^ 61 = r1.toNat * P61 + r1.toNat := by
        rw [h261, Nat.mul_add, Nat.mul_one]
      have h2 : (s.toNat / 2 ^ 61) * 2 ^ 61 = (s.toNat / 2 ^ 61) * P61 + s.toNat / 2 ^ 61 := by
        rw [h261, Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_comm P61 r1.toNat, Nat.mul_comm P61 (s.toNat / 2 ^ 61)]
      omega
    rw [hP_eq, Nat.add_mul_mod_self_left]
  have hP61_pos : 0 < P61 := by decide
  rw [p61CondSub_exact t (by omega), ← hP_mod]

/-- **Headline Pure Arithmetic Theorem (`p61Mul_math_exact`)**:
    For ALL `a b : BitVec 64` with `a.toNat < P61` and `b.toNat < P61`, the branchless
    RV64GC Mersenne-folded product `p61MulBv a b` equals `BitVec.ofNat 64 ((a.toNat * b.toNat) % P61)`. -/
theorem p61Mul_math_exact (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    p61MulBv a b = BitVec.ofNat 64 ((a.toNat * b.toNat) % P61) :=
  p61Mul_math_exact_le a b (Nat.le_of_lt ha) (Nat.le_of_lt hb)

/-- Exact arithmetic theorem for `wcMac61Bv`: matches `PhysProofISA.ItsCrypto.wcMac61` for ALL `k1, k2, msg < P61`. -/
theorem wcMac61_math_exact (k1 k2 msg : BitVec 64)
    (hk1 : k1.toNat < P61) (hk2 : k2.toNat < P61) (hmsg : msg.toNat < P61) :
    wcMac61Bv k1 msg k2 =
      BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg.toNat, hmsg⟩).val := by
  unfold wcMac61Bv
  rw [p61Mul_math_exact k1 msg hk1 hmsg]
  have hprod_lt : (k1.toNat * msg.toNat) % P61 < P61 := Nat.mod_lt _ (by decide)
  have h2p61 := two_p61_lt_2p64
  have hsum_toNat : (BitVec.ofNat 64 ((k1.toNat * msg.toNat) % P61) + k2).toNat =
                    (k1.toNat * msg.toNat) % P61 + k2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (k1.toNat * msg.toNat) % P61 < 2 ^ 64 := Nat.lt_trans hprod_lt p61_lt_2p64
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [p61CondSub_exact _ (by omega), hsum_toNat]
  rfl

/-- Constant-time XOR + `sltiu 1` equality check helper. -/
theorem ct_eq_check_exact (x y : BitVec 64) :
    (if BitVec.ult (x ^^^ y) ((1#12).signExtend 64) then 1#64 else 0#64) =
      (if x == y then 1#64 else 0#64) := by
  have h1 : ((1#12).signExtend 64) = 1#64 := by decide
  rw [h1]
  by_cases h : x = y
  · subst h
    rw [show x ^^^ x = 0#64 from BitVec.eq_of_toNat_eq (Nat.xor_self _), beq_self_eq_true]
    rfl
  · have hne : x ^^^ y ≠ 0#64 := fun hz => h <| BitVec.eq_of_toNat_eq <| by
      rw [← Nat.xor_zero x.toNat, ← Nat.xor_self y.toNat, ← Nat.xor_assoc, ← BitVec.toNat_xor, hz]
      exact Nat.zero_xor _
    have hpos : 0 < (x ^^^ y).toNat := by
      cases hz : (x ^^^ y).toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq hz) hne
      | succ _ => exact Nat.succ_pos _
    have hult : BitVec.ult (x ^^^ y) 1#64 = false := by
      exact decide_eq_false (Nat.not_lt.mpr hpos)
    have hbeq : (x == y) = false := beq_false_of_ne h
    rw [hult, hbeq]

/-! ### Part 3: Structural Constant-Time & Branchless Verification -/

/-- Returns `true` iff a decoded Stage-3 RV64GC instruction is a conditional branch
    (`beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu`). -/
def isBranchInstr (i : Stage3Instr) : Bool :=
  match i with
  | .base (.beq _ _ _)  => true
  | .base (.bne _ _ _)  => true
  | .base (.blt _ _ _)  => true
  | .base (.bge _ _ _)  => true
  | .base (.bltu _ _ _) => true
  | .base (.bgeu _ _ _) => true
  | _ => false

/-- Returns `true` for `mul`, `mulhu` and the register and immediate ALU instructions of RV64I.
    They are constant-time (zero branches, zero jumps, zero divisions, zero memory ops). Every other
    instruction gives `false`, also the other multiplications and the 32-bit forms. -/
def isConstantTimeAluInstr (i : Stage3Instr) : Bool :=
  match i with
  | .mul _ _ _           => true
  | .mulhu _ _ _         => true
  | .base (.addi _ _ _)  => true
  | .base (.slti _ _ _)  => true
  | .base (.sltiu _ _ _) => true
  | .base (.xori _ _ _)  => true
  | .base (.ori _ _ _)   => true
  | .base (.andi _ _ _)  => true
  | .base (.slli _ _ _)  => true
  | .base (.srli _ _ _)  => true
  | .base (.srai _ _ _)  => true
  | .base (.add _ _ _)   => true
  | .base (.sub _ _ _)   => true
  | .base (.sll _ _ _)   => true
  | .base (.slt _ _ _)   => true
  | .base (.sltu _ _ _)  => true
  | .base (.xor _ _ _)   => true
  | .base (.srl _ _ _)   => true
  | .base (.sra _ _ _)   => true
  | .base (.or _ _ _)    => true
  | .base (.and _ _ _)   => true
  | _ => false

/-- **Structural Constant-Time Security Theorem (`wcMac61Routine_is_branchless`)**:
    NO instruction in `wcMac61Routine` or `wcVerify61Routine` (nor `p61MulRoutine`) is a
    conditional branch (`beq`/`bne`/`blt`/`bge`/`bltu`/`bgeu`) — eliminating secret-dependent
    control-flow timing channels at the machine-word level. -/
theorem wcMac61Routine_is_branchless :
    (∀ w ∈ wcMac61Routine, isBranchInstr (decodeStage3 w) = false) ∧
    (∀ w ∈ wcVerify61Routine, isBranchInstr (decodeStage3 w) = false) := by
  constructor
  · have hall : wcMac61Routine.all (fun w => !isBranchInstr (decodeStage3 w)) = true := by decide
    intro w hw
    have h1 := List.all_eq_true.mp hall w hw
    simpa using h1
  · have hall : wcVerify61Routine.all (fun w => !isBranchInstr (decodeStage3 w)) = true := by decide
    intro w hw
    have h1 := List.all_eq_true.mp hall w hw
    simpa using h1

/-- Stronger structural timing-safety audit: EVERY machine word in `p61MulRoutine`,
    `wcMac61Routine`, and `wcVerify61Routine` decodes to a pure constant-time ALU/M-ext
    register instruction (zero branches, zero jumps, zero divisions, zero loads/stores). -/
theorem routines_are_pure_constant_time_alu :
    (∀ w ∈ p61MulRoutine, isConstantTimeAluInstr (decodeStage3 w) = true) ∧
    (∀ w ∈ wcMac61Routine, isConstantTimeAluInstr (decodeStage3 w) = true) ∧
    (∀ w ∈ wcVerify61Routine, isConstantTimeAluInstr (decodeStage3 w) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · have hall : p61MulRoutine.all (fun w => isConstantTimeAluInstr (decodeStage3 w)) = true := by decide
    exact fun w hw => List.all_eq_true.mp hall w hw
  · have hall : wcMac61Routine.all (fun w => isConstantTimeAluInstr (decodeStage3 w)) = true := by decide
    exact fun w hw => List.all_eq_true.mp hall w hw
  · have hall : wcVerify61Routine.all (fun w => isConstantTimeAluInstr (decodeStage3 w)) = true := by decide
    exact fun w hw => List.all_eq_true.mp hall w hw

/-! ### Part 4: M-Mode ROM Execution Infrastructure on `Stage3State` -/

/-- Little-endian 32-bit instruction sequence `words` is loaded contiguously in `mem` starting at `base`. -/
def codeLoadedAt (mem : BitVec 64 → BitVec 8) (base : BitVec 64) (words : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (w : BitVec 32), words[i]? = some w →
    readU32 mem (base + BitVec.ofNat 64 (4 * i)) = w

/-- Precondition for deterministic M-mode ROM execution of `words` at `st.pc` inside
    the 4 KB M-mode ROM (`0x8000_0000..0x8000_0FFF`). -/
def MModeRomExecReady (st : Stage3State) (words : List (BitVec 32)) : Prop :=
  st.privMode = PRIV_M ∧
  st.halted = false ∧
  st.trapped = false ∧
  0x80000000 ≤ st.pc.toNat ∧
  st.pc.toNat + 4 * words.length ≤ 0x80001000 ∧
  (∀ a, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true) ∧
  codeLoadedAt st.mem st.pc words

/-- Under `stage3PmpActive`, M-mode has full execute permission across M-mode ROM (`pmp0` has `L=0`). -/
theorem pmpAllowsMModeRom_of_stage3PmpActive (st : Stage3State) (hPmp : stage3PmpActive st) :
    ∀ a, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  intro a ha
  unfold pmpAllow8 pmpAllow8Raw
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  dsimp only
  have hm0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = inMModeRom a := by
    change napotMatch STAGE1_PMPADDR0 a = inMModeRom a
    exact stage1_napot0_iff a
  rw [hm0, ha]
  simp only [ite_true]
  decide

/-- When PMP is disabled (`pmpcfg0 = 0`, e.g., at hardware reset / `mkStage3State`), M-mode
    has full execute permission across M-mode ROM. -/
theorem pmpAllowsMModeRom_of_pmpOff (st : Stage3State) (hOff : st.pmpcfg0 = 0#64) :
    ∀ a, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true := by
  intro a _
  unfold pmpAllow8
  rw [hOff]
  rfl

/-- When the low `n` bits of the left operand are zero, `|||` is addition. -/
private theorem mul_two_pow_or_eq_add (a : Nat) {b n : Nat} (hb : b < 2 ^ n) : a * 2 ^ n ||| b = a * 2 ^ n + b := by
  rw [← Nat.div_add_mod (a * 2 ^ n ||| b) (2 ^ n), Nat.or_div_two_pow, Nat.or_mod_two_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hb, Nat.or_zero, Nat.mul_mod_left, Nat.zero_or,
    Nat.mod_eq_of_lt hb, Nat.mul_comm]

/-- Reassembling the 4 little-endian bytes of a 32-bit word recovers the exact word. -/
private theorem byte_pack32 (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  have h : ∀ s, (w.toNat >>> (s + 8)) <<< 8 ||| w.toNat >>> s % 2 ^ 8 = w.toNat >>> s := fun s => by
    rw [Nat.shiftRight_add, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow _ 8,
      mul_two_pow_or_eq_add _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod']
  have h24 : w.toNat >>> 24 % 2 ^ 8 = w.toNat >>> 24 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr w.isLt)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, h24, h 16, h 8]
  exact h 0

/-- `initStage3Mem` loads `mRom` contiguously at `MROM_BASE = 0x8000_0000`. -/
theorem codeLoadedAt_initStage3Mem (mRom domACode domBCode : List (BitVec 32))
    (hlen : 4 * mRom.length ≤ 0x1000) :
    codeLoadedAt (initStage3Mem mRom domACode domBCode) MROM_BASE mRom := by
  intro i w hw
  have hi_lt : i < mRom.length := Nat.lt_of_not_le fun hge => by
    rw [List.getElem?_eq_none hge] at hw; cases hw
  have hbyte : ∀ k : Nat, k < 4 →
      initStage3Mem mRom domACode domBCode
        (MROM_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) =
      w.extractLsb' (k * 8) 8 := by
    intro k hk
    have hoff : 4 * i + k < 0x1000 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (4 * i)) (Nat.le_trans (Nat.mul_le_mul_left 4 hi_lt) hlen)
    have hoffN : (BitVec.ofNat 64 (4 * i + k)).toNat = 4 * i + k :=
      BitVec.toNat_ofNat _ _ ▸ Nat.mod_eq_of_lt (Nat.lt_trans hoff (by decide))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have haddr : (MROM_BASE + BitVec.ofNat 64 (4 * i + k)).toNat = 0x80000000 + (4 * i + k) := by
      rw [BitVec.toNat_add, hoffN]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hoff _) (by decide))
    have hnotlt : ¬ (MROM_BASE + BitVec.ofNat 64 (4 * i + k) < MROM_BASE) := by
      rw [BitVec.lt_def, haddr]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hdelta : (MROM_BASE + BitVec.ofNat 64 (4 * i + k) - MROM_BASE).toNat = 4 * i + k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, hoffN]
    have hdiv : (4 * i + k) / 4 = i := by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : (4 * i + k) % 4 = k := by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]
    unfold initStage3Mem loadWordListByte
    simp only [hnotlt, ↓reduceIte, hdelta, hdiv, hmod, hw]
  unfold readU32
  have hb0 := hbyte 0 (by decide)
  rw [BitVec.add_zero] at hb0
  rw [hb0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]
  exact byte_pack32 w

/-- `mkStage3State` immediately satisfies `MModeRomExecReady` for any M-mode ROM fitting in 4 KB. -/
theorem mmodeRomExecReady_mkStage3State (mRom domACode domBCode : List (BitVec 32))
    (hlen : 4 * mRom.length ≤ 0x1000) :
    MModeRomExecReady (mkStage3State mRom domACode domBCode) mRom := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, codeLoadedAt_initStage3Mem mRom domACode domBCode hlen⟩
  · simp [mkStage3State, RESET_PC]
  · simp [mkStage3State, RESET_PC]; omega
  · exact pmpAllowsMModeRom_of_pmpOff _ rfl

private theorem inMModeRom_of_bounds (a : BitVec 64)
    (hlo : 0x80000000 ≤ a.toNat) (hhi : a.toNat ≤ 0x80000FFF) :
    inMModeRom a = true := by
  unfold inMModeRom
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]
  omega

private theorem inDram_of_inMModeRom (a : BitVec 64) (h : inMModeRom a = true) :
    inDram a = true := by
  unfold inMModeRom at h
  unfold inDram DRAM_BASE RESET_PC DRAM_SIZE
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def,
             BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- Pure kernel helper: in M-mode, `translateStage3` bypasses Sv39 and checks only `pmpAllow8Range`.
    Instruction fetch uses it. Loads and stores use it on `dataView`, which is in M-mode if `MPRV = 0`. -/
private theorem translateStage3_privM (st : Stage3State) (va : BitVec 64) (width : Nat)
    (acc : MemAccess) (hPriv : st.privMode = PRIV_M) :
    translateStage3 st va width acc =
      if pmpAllow8Range st PRIV_M va width (accessToPmpMask acc) then .ok va else .accessFault := by
  cases st with
  | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped aux =>
    simp only at hPriv
    subst hPriv
    rfl

private theorem stepStage3_fetch_ok (st : Stage3State)
    (hPriv : st.privMode = PRIV_M)
    (hPcLo : 0x80000000 ≤ st.pc.toNat) (hPcHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true) :
    bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } ∧
    translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc ∧
    inDramRange st.pc 4 = true := by
  have hbump : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk
    simp [hPriv]
  have hbyteRom : ∀ k : Nat, k < 4 → inMModeRom (st.pc + BitVec.ofNat 64 k) = true := by
    intro k hk
    apply inMModeRom_of_bounds
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hr0 : inMModeRom st.pc = true := by simpa using hbyteRom 0 (by omega)
  have hr1 : inMModeRom (st.pc + 1#64) = true := hbyteRom 1 (by omega)
  have hr2 : inMModeRom (st.pc + 2#64) = true := hbyteRom 2 (by omega)
  have hr3 : inMModeRom (st.pc + 3#64) = true := hbyteRom 3 (by omega)
  have hpmp4 : pmpAllow8Range { st with mcycle := st.mcycle + 1 } PRIV_M st.pc 4 PMP_X = true := by
    unfold pmpAllow8Range
    have heq : ∀ a, pmpAllow8 { st with mcycle := st.mcycle + 1 } PRIV_M a PMP_X =
                    pmpAllow8 st PRIV_M a PMP_X := fun _ => rfl
    simp only [heq, hPmp _ hr0, hPmp _ hr1, hPmp _ hr2, hPmp _ hr3, Bool.and_self]
  have hdram4 : inDramRange st.pc 4 = true := by
    unfold inDramRange
    simp only [inDram_of_inMModeRom _ hr0, inDram_of_inMModeRom _ hr1,
               inDram_of_inMModeRom _ hr2, inDram_of_inMModeRom _ hr3, Bool.and_self]
  have htrans : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc := by
    rw [translateStage3_privM { st with mcycle := st.mcycle + 1 } st.pc 4 .exec hPriv]
    change (if pmpAllow8Range { st with mcycle := st.mcycle + 1 } PRIV_M st.pc 4 PMP_X
            then TransResult.ok st.pc else TransResult.accessFault) = TransResult.ok st.pc
    rw [hpmp4]
    rfl
  exact ⟨hbump, htrans, hdram4⟩

/-- Pure register-file read matching `readReg3`. -/
private def regGet (regs : BitVec 5 → BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else regs r

/-- Pure register-file write matching `writeReg3`. -/
private def regSet (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64) :
    BitVec 5 → BitVec 64 :=
  if rd == 0#5 then regs else fun k => if k == rd then v else regs k

/-- Pure single-instruction ALU/M-ext register transformer for straight-line RV64GC code. -/
def stepAluWord (w : BitVec 32) (regs : BitVec 5 → BitVec 64) :
    Option (BitVec 5 → BitVec 64) :=
  match decodeStage3 w with
  | .mul rd rs1 rs2 =>
    some (regSet regs rd (regGet regs rs1 * regGet regs rs2))
  | .mulhu rd rs1 rs2 =>
    some (regSet regs rd (BitVec.ofNat 64 (((regGet regs rs1).toNat * (regGet regs rs2).toNat) >>> 64)))
  | .base (.addi rd rs1 imm12) =>
    some (regSet regs rd (regGet regs rs1 + imm12.signExtend 64))
  | .base (.sltiu rd rs1 imm12) =>
    some (regSet regs rd (if BitVec.ult (regGet regs rs1) (imm12.signExtend 64) then 1#64 else 0#64))
  | .base (.slli rd rs1 shamt) =>
    some (regSet regs rd (regGet regs rs1 <<< shamt.toNat))
  | .base (.srli rd rs1 shamt) =>
    some (regSet regs rd (regGet regs rs1 >>> shamt.toNat))
  | .base (.add rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 + regGet regs rs2))
  | .base (.sub rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 - regGet regs rs2))
  | .base (.sltu rd rs1 rs2) =>
    some (regSet regs rd (if BitVec.ult (regGet regs rs1) (regGet regs rs2) then 1#64 else 0#64))
  | .base (.xor rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 ^^^ regGet regs rs2))
  | .base (.or rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 ||| regGet regs rs2))
  | .base (.and rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 &&& regGet regs rs2))
  | _ => none

/-- Sequential composition of `stepAluWord` over a straight-line instruction list. -/
private def runAluWords : List (BitVec 32) → (BitVec 5 → BitVec 64) → Option (BitVec 5 → BitVec 64)
  | [], regs => some regs
  | w :: ws, regs =>
    match stepAluWord w regs with
    | none => none
    | some regs' => runAluWords ws regs'

private theorem writeReg3_eq_regSet (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    { writeReg3 st rd v with pc := st.pc + 4#64 } =
      { st with regs := regSet st.regs rd v, pc := st.pc + 4#64 } := by
  unfold writeReg3 regSet
  by_cases h : rd == 0#5 <;> simp [h]

private def AluWordOk (st stf : Stage3State) (w : BitVec 32) (ins : Stage3Instr) (o : Option (BitVec 5 → BitVec 64)) : Prop :=
  ∀ regs', o = some regs' → s3ExecBody st stf w ins = { stf with pc := stf.pc + 4#64, regs := regs' }

private theorem aluWordOk_some {st stf : Stage3State} {w : BitVec 32} {ins : Stage3Instr} (rd : BitVec 5) (v : BitVec 64)
    (k : s3ExecBody st stf w ins = { writeReg3 stf rd v with pc := stf.pc + 4#64 }) :
    AluWordOk st stf w ins (some (regSet stf.regs rd v)) := by
  intro r h
  cases h
  exact k.trans (writeReg3_eq_regSet stf rd v)

private theorem aluWordOk_none {st stf : Stage3State} {w : BitVec 32} {ins : Stage3Instr} : AluWordOk st stf w ins none :=
  fun _ h => nomatch h

private def aluInsn (regs : BitVec 5 → BitVec 64) :
    Stage3Instr → Option (BitVec 5 → BitVec 64)
  | .mul rd rs1 rs2 =>
    some (regSet regs rd (regGet regs rs1 * regGet regs rs2))
  | .mulhu rd rs1 rs2 =>
    some (regSet regs rd (BitVec.ofNat 64 (((regGet regs rs1).toNat * (regGet regs rs2).toNat) >>> 64)))
  | .base (.addi rd rs1 imm12) =>
    some (regSet regs rd (regGet regs rs1 + imm12.signExtend 64))
  | .base (.sltiu rd rs1 imm12) =>
    some (regSet regs rd (if BitVec.ult (regGet regs rs1) (imm12.signExtend 64) then 1#64 else 0#64))
  | .base (.slli rd rs1 shamt) =>
    some (regSet regs rd (regGet regs rs1 <<< shamt.toNat))
  | .base (.srli rd rs1 shamt) =>
    some (regSet regs rd (regGet regs rs1 >>> shamt.toNat))
  | .base (.add rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 + regGet regs rs2))
  | .base (.sub rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 - regGet regs rs2))
  | .base (.sltu rd rs1 rs2) =>
    some (regSet regs rd (if BitVec.ult (regGet regs rs1) (regGet regs rs2) then 1#64 else 0#64))
  | .base (.xor rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 ^^^ regGet regs rs2))
  | .base (.or rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 ||| regGet regs rs2))
  | .base (.and rd rs1 rs2) =>
    some (regSet regs rd (regGet regs rs1 &&& regGet regs rs2))
  | _ => none

private theorem aluInsn_ok (st stf : Stage3State) (hPc : st.pc = stf.pc) (w : BitVec 32) (ins : Stage3Instr) :
    AluWordOk st stf w ins (aluInsn stf.regs ins) := by
  have hP : ∀ x : Stage3State, { x with pc := st.pc + 4#64 } = { x with pc := stf.pc + 4#64 } := fun x => by rw [hPc]
  cases ins with
  | base b => cases b <;> first | exact aluWordOk_none | exact aluWordOk_some _ _ (hP _)
  | _ => first | exact aluWordOk_none | exact aluWordOk_some _ _ (hP _)

theorem stepStage3_eq_of_stepAluWord (st : Stage3State) (w : BitVec 32)
    (regs' : BitVec 5 → BitVec 64)
    (hPriv : st.privMode = PRIV_M)
    (hHalted : st.halted = false)
    (hPcLo : 0x80000000 ≤ st.pc.toNat) (hPcHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hWord : readU32 st.mem st.pc = w)
    (hAlu : stepAluWord w st.regs = some regs') :
    stepStage3 st = { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := regs' } :=
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_ok st hPriv hPcLo hPcHi hPmp
  (stepStage3_eq_execBody st _ _ w hHalted hb ht hd hWord).trans
    (aluInsn_ok st { st with mcycle := st.mcycle + 1 } rfl w (decodeStage3 w) regs' hAlu)

private theorem pc_add4_add_ofNat (pc : BitVec 64) (n : Nat) :
    pc + 4#64 + BitVec.ofNat 64 (4 * n) = pc + BitVec.ofNat 64 (4 * (n + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * n) = BitVec.ofNat 64 (4 * (n + 1))
  rw [← BitVec.ofNat_add]
  congr 1
  omega

/-- General symbolic execution theorem for ANY straight-line RV64I+M ALU routine in M-mode ROM. -/
private theorem runStage3_aluWords (words : List (BitVec 32)) (st : Stage3State)
    (regs' : BitVec 5 → BitVec 64)
    (hReady : MModeRomExecReady st words)
    (hAlu : runAluWords words st.regs = some regs') :
    runStage3 words.length st =
      { st with
          mcycle := st.mcycle + words.length
          pc     := st.pc + BitVec.ofNat 64 (4 * words.length)
          regs   := regs' } := by
  induction words generalizing st with
  | nil =>
    simp only [runAluWords, Option.some.injEq] at hAlu
    subst hAlu
    simp [runStage3]
  | cons w ws ih =>
    rcases hReady with ⟨hPriv, hHalted, hTrapped, hPcLo, hPcHi, hPmp, hMem⟩
    simp only [List.length_cons] at hPcHi ⊢
    unfold runAluWords at hAlu
    cases hstep : stepAluWord w st.regs with
    | none => rw [hstep] at hAlu; cases hAlu
    | some regs1 =>
      rw [hstep] at hAlu
      have hw0 : readU32 st.mem st.pc = w := by
        have h := hMem 0 w rfl
        simpa using h
      have hst1 : stepStage3 st = { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := regs1 } :=
        stepStage3_eq_of_stepAluWord st w regs1 hPriv hHalted hPcLo (by omega) hPmp hw0 hstep
      have hpc1_toNat : (st.pc + 4#64).toNat = st.pc.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hReady1 : MModeRomExecReady (stepStage3 st) ws := by
        rw [hst1]
        refine ⟨hPriv, hHalted, hTrapped, ?_, ?_, hPmp, ?_⟩
        · dsimp only; omega
        · dsimp only; omega
        · intro i wi hwi
          dsimp only
          rw [pc_add4_add_ofNat st.pc i]
          exact hMem (i + 1) wi hwi
      have hrec := ih (stepStage3 st) hReady1 (by rw [hst1]; exact hAlu)
      unfold runStage3
      rw [hrec, hst1]
      dsimp only
      have hcyc : st.mcycle + 1 + ws.length = st.mcycle + (ws.length + 1) := by omega
      rw [hcyc, pc_add4_add_ofNat st.pc ws.length]

private theorem runAluWords_append (xs ys : List (BitVec 32))
    (regs regs1 regs2 : BitVec 5 → BitVec 64)
    (hx : runAluWords xs regs = some regs1)
    (hy : runAluWords ys regs1 = some regs2) :
    runAluWords (xs ++ ys) regs = some regs2 := by
  induction xs generalizing regs with
  | nil =>
    simp only [runAluWords, Option.some.injEq] at hx
    subst hx
    simpa using hy
  | cons w ws ih =>
    simp only [List.cons_append, runAluWords] at hx ⊢
    cases hstep : stepAluWord w regs with
    | none => rw [hstep] at hx; cases hx
    | some r' =>
      rw [hstep] at hx
      exact ih r' hx

/-! ### Part 5: Linear-Size Symbolic Evaluation of `p61MulRoutine`, `wcMac61Routine`, `wcVerify61Routine` -/

private theorem regGet_regSet_eq (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64)
    (hrd : rd ≠ 0#5) : regGet (regSet regs rd v) rd = v := by
  unfold regGet regSet
  have h0 : (rd == 0#5) = false := beq_false_of_ne hrd
  simp [h0]

private theorem regGet_regSet_ne (regs : BitVec 5 → BitVec 64) (rd r : BitVec 5) (v : BitVec 64)
    (hne : r ≠ rd) : regGet (regSet regs rd v) r = regGet regs r := by
  unfold regGet regSet
  by_cases h0 : rd == 0#5
  · simp [h0]
  · have hneq : (r == rd) = false := beq_false_of_ne hne
    simp [h0, hneq]

private theorem regGet_x0 (regs : BitVec 5 → BitVec 64) : regGet regs REG_X0 = 0#64 := rfl

private theorem runAluWords_cons_of_step {w : BitVec 32} {ws : List (BitVec 32)}
    {regs regs1 regs2 : BitVec 5 → BitVec 64}
    (h1 : stepAluWord w regs = some regs1)
    (h2 : runAluWords ws regs1 = some regs2) :
    runAluWords (w :: ws) regs = some regs2 := by
  simp only [runAluWords, h1]
  exact h2

private theorem runAluWords_p61Mul (regs : BitVec 5 → BitVec 64) :
    ∃ regs', runAluWords p61MulRoutine regs = some regs' ∧
      regGet regs' REG_A0 = p61MulBv (regGet regs REG_A0) (regGet regs REG_A1) ∧
      regGet regs' REG_T3 = P61_BV ∧
      ∀ r, r ≠ REG_T0 → r ≠ REG_T1 → r ≠ REG_T2 → r ≠ REG_A0 → r ≠ REG_T3 →
        regGet regs' r = regGet regs r := by
  -- Pre-decode the 16 concrete instruction words via kernel `decide`
  have d0  : decodeStage3 (encAddi  REG_T3 REG_X0 (-1#12)) = .base (.addi REG_T3 REG_X0 (-1#12)) := rfl
  have d1  : decodeStage3 (encSrli  REG_T3 REG_T3 3#6)     = .base (.srli REG_T3 REG_T3 3#6)     := rfl
  have d2  : decodeStage3 (encMul   REG_T0 REG_A0 REG_A1)  = .mul REG_T0 REG_A0 REG_A1           := rfl
  have d3  : decodeStage3 (encMulhu REG_T1 REG_A0 REG_A1)  = .mulhu REG_T1 REG_A0 REG_A1         := rfl
  have d4  : decodeStage3 (encAnd   REG_T2 REG_T0 REG_T3)  = .base (.and REG_T2 REG_T0 REG_T3)   := rfl
  have d5  : decodeStage3 (encSrli  REG_T0 REG_T0 61#6)    = .base (.srli REG_T0 REG_T0 61#6)    := rfl
  have d6  : decodeStage3 (encSlli  REG_T1 REG_T1 3#6)     = .base (.slli REG_T1 REG_T1 3#6)     := rfl
  have d7  : decodeStage3 (encOr    REG_T1 REG_T1 REG_T0)  = .base (.or REG_T1 REG_T1 REG_T0)    := rfl
  have d8  : decodeStage3 (encAdd   REG_T0 REG_T2 REG_T1)  = .base (.add REG_T0 REG_T2 REG_T1)   := rfl
  have d9  : decodeStage3 (encAnd   REG_T1 REG_T0 REG_T3)  = .base (.and REG_T1 REG_T0 REG_T3)   := rfl
  have d10 : decodeStage3 (encAdd   REG_A0 REG_T1 REG_T0)  = .base (.add REG_A0 REG_T1 REG_T0)   := rfl
  have d11 : decodeStage3 (encSltu  REG_T0 REG_A0 REG_T3)  = .base (.sltu REG_T0 REG_A0 REG_T3)  := rfl
  have d12 : decodeStage3 (encAddi  REG_T0 REG_T0 (-1#12)) = .base (.addi REG_T0 REG_T0 (-1#12)) := rfl
  have d13 : decodeStage3 (encAnd   REG_T0 REG_T0 REG_T3)  = .base (.and REG_T0 REG_T0 REG_T3)   := rfl
  have d14 : decodeStage3 (encSub   REG_A0 REG_A0 REG_T0)  = .base (.sub REG_A0 REG_A0 REG_T0)   := rfl
  -- Name the intermediate values linearly (O(16) term size — never unfolds regSet!)
  let a    : BitVec 64 := regGet regs REG_A0
  let b    : BitVec 64 := regGet regs REG_A1
  let all1 : BitVec 64 := (-1#12).signExtend 64
  let p61  : BitVec 64 := all1 >>> 3
  let lo   : BitVec 64 := a * b
  let hi   : BitVec 64 := BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)
  let r0   : BitVec 64 := lo &&& p61
  let lo3  : BitVec 64 := lo >>> 61
  let hi3  : BitVec 64 := hi <<< 3
  let r1   : BitVec 64 := hi3 ||| lo3
  let s    : BitVec 64 := r0 + r1
  let s0   : BitVec 64 := s &&& p61
  let s1   : BitVec 64 := s >>> 61
  let t    : BitVec 64 := s0 + s1
  let lt   : BitVec 64 := if BitVec.ult t p61 then 1#64 else 0#64
  let m0   : BitVec 64 := lt + all1
  let m    : BitVec 64 := m0 &&& p61
  let res  : BitVec 64 := t - m
  -- Build the 16 consecutive register-file states without unfolding `regSet`
  let st1  := regSet regs REG_T3 all1
  let st2  := regSet st1  REG_T3 p61
  let st3  := regSet st2  REG_T0 lo
  let st4  := regSet st3  REG_T1 hi
  let st5  := regSet st4  REG_T2 r0
  let st6  := regSet st5  REG_T0 lo3
  let st7  := regSet st6  REG_T1 hi3
  let st8  := regSet st7  REG_T1 r1
  let st9  := regSet st8  REG_T0 s
  let st10 := regSet st9  REG_T1 s0
  let st11 := regSet st10 REG_T0 s1
  let st12 := regSet st11 REG_A0 t
  let st13 := regSet st12 REG_T0 lt
  let st14 := regSet st13 REG_T0 m0
  let st15 := regSet st14 REG_T0 m
  let st16 := regSet st15 REG_A0 res
  -- Track only the live register values across steps via O(1) `regGet_regSet_{eq,ne}`
  have ht3_1  : regGet st1  REG_T3 = all1 := regGet_regSet_eq _ _ _ (by decide)
  have ht3_2  : regGet st2  REG_T3 = p61  := regGet_regSet_eq _ _ _ (by decide)
  have ha0_2  : regGet st2  REG_A0 = a    := by
    rw [regGet_regSet_ne _ _ _ _ (by decide), regGet_regSet_ne _ _ _ _ (by decide)]
  have ha1_2  : regGet st2  REG_A1 = b    := by
    rw [regGet_regSet_ne _ _ _ _ (by decide), regGet_regSet_ne _ _ _ _ (by decide)]
  have ht0_3  : regGet st3  REG_T0 = lo   := regGet_regSet_eq _ _ _ (by decide)
  have ha0_3  : regGet st3  REG_A0 = a    := by rw [regGet_regSet_ne _ _ _ _ (by decide), ha0_2]
  have ha1_3  : regGet st3  REG_A1 = b    := by rw [regGet_regSet_ne _ _ _ _ (by decide), ha1_2]
  have ht3_3  : regGet st3  REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_2]
  have ht1_4  : regGet st4  REG_T1 = hi   := regGet_regSet_eq _ _ _ (by decide)
  have ht0_4  : regGet st4  REG_T0 = lo   := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht0_3]
  have ht3_4  : regGet st4  REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_3]
  have ht2_5  : regGet st5  REG_T2 = r0   := regGet_regSet_eq _ _ _ (by decide)
  have ht0_5  : regGet st5  REG_T0 = lo   := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht0_4]
  have ht1_5  : regGet st5  REG_T1 = hi   := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht1_4]
  have ht3_5  : regGet st5  REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_4]
  have ht0_6  : regGet st6  REG_T0 = lo3  := regGet_regSet_eq _ _ _ (by decide)
  have ht1_6  : regGet st6  REG_T1 = hi   := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht1_5]
  have ht2_6  : regGet st6  REG_T2 = r0   := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht2_5]
  have ht3_6  : regGet st6  REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_5]
  have ht1_7  : regGet st7  REG_T1 = hi3  := regGet_regSet_eq _ _ _ (by decide)
  have ht0_7  : regGet st7  REG_T0 = lo3  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht0_6]
  have ht2_7  : regGet st7  REG_T2 = r0   := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht2_6]
  have ht3_7  : regGet st7  REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_6]
  have ht1_8  : regGet st8  REG_T1 = r1   := regGet_regSet_eq _ _ _ (by decide)
  have ht2_8  : regGet st8  REG_T2 = r0   := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht2_7]
  have ht3_8  : regGet st8  REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_7]
  have ht0_9  : regGet st9  REG_T0 = s    := regGet_regSet_eq _ _ _ (by decide)
  have ht3_9  : regGet st9  REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_8]
  have ht1_10 : regGet st10 REG_T1 = s0   := regGet_regSet_eq _ _ _ (by decide)
  have ht0_10 : regGet st10 REG_T0 = s    := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht0_9]
  have ht3_10 : regGet st10 REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_9]
  have ht0_11 : regGet st11 REG_T0 = s1   := regGet_regSet_eq _ _ _ (by decide)
  have ht1_11 : regGet st11 REG_T1 = s0   := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht1_10]
  have ht3_11 : regGet st11 REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_10]
  have ha0_12 : regGet st12 REG_A0 = t    := regGet_regSet_eq _ _ _ (by decide)
  have ht3_12 : regGet st12 REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_11]
  have ht0_13 : regGet st13 REG_T0 = lt   := regGet_regSet_eq _ _ _ (by decide)
  have ha0_13 : regGet st13 REG_A0 = t    := by rw [regGet_regSet_ne _ _ _ _ (by decide), ha0_12]
  have ht3_13 : regGet st13 REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_12]
  have ht0_14 : regGet st14 REG_T0 = m0   := regGet_regSet_eq _ _ _ (by decide)
  have ha0_14 : regGet st14 REG_A0 = t    := by rw [regGet_regSet_ne _ _ _ _ (by decide), ha0_13]
  have ht3_14 : regGet st14 REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_13]
  have ht0_15 : regGet st15 REG_T0 = m    := regGet_regSet_eq _ _ _ (by decide)
  have ha0_15 : regGet st15 REG_A0 = t    := by rw [regGet_regSet_ne _ _ _ _ (by decide), ha0_14]
  have ht3_15 : regGet st15 REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_14]
  have ha0_16 : regGet st16 REG_A0 = res  := regGet_regSet_eq _ _ _ (by decide)
  have ht3_16 : regGet st16 REG_T3 = p61  := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_15]
  -- Verify each single step in O(1)
  have hs0  : stepAluWord (encAddi  REG_T3 REG_X0 (-1#12)) regs = some st1 := by
    simp only [stepAluWord, d0, regGet_x0, BitVec.zero_add]; rfl
  have hs1  : stepAluWord (encSrli  REG_T3 REG_T3 3#6) st1 = some st2 := by
    simp only [stepAluWord, d1, ht3_1]; rfl
  have hs2  : stepAluWord (encMul   REG_T0 REG_A0 REG_A1) st2 = some st3 := by
    simp only [stepAluWord, d2, ha0_2, ha1_2]; rfl
  have hs3  : stepAluWord (encMulhu REG_T1 REG_A0 REG_A1) st3 = some st4 := by
    simp only [stepAluWord, d3, ha0_3, ha1_3]; rfl
  have hs4  : stepAluWord (encAnd   REG_T2 REG_T0 REG_T3) st4 = some st5 := by
    simp only [stepAluWord, d4, ht0_4, ht3_4]; rfl
  have hs5  : stepAluWord (encSrli  REG_T0 REG_T0 61#6) st5 = some st6 := by
    simp only [stepAluWord, d5, ht0_5]; rfl
  have hs6  : stepAluWord (encSlli  REG_T1 REG_T1 3#6) st6 = some st7 := by
    simp only [stepAluWord, d6, ht1_6]; rfl
  have hs7  : stepAluWord (encOr    REG_T1 REG_T1 REG_T0) st7 = some st8 := by
    simp only [stepAluWord, d7, ht1_7, ht0_7]; rfl
  have hs8  : stepAluWord (encAdd   REG_T0 REG_T2 REG_T1) st8 = some st9 := by
    simp only [stepAluWord, d8, ht2_8, ht1_8]; rfl
  have hs9  : stepAluWord (encAnd   REG_T1 REG_T0 REG_T3) st9 = some st10 := by
    simp only [stepAluWord, d9, ht0_9, ht3_9]; rfl
  have hs10 : stepAluWord (encSrli  REG_T0 REG_T0 61#6) st10 = some st11 := by
    simp only [stepAluWord, d5, ht0_10]; rfl
  have hs11 : stepAluWord (encAdd   REG_A0 REG_T1 REG_T0) st11 = some st12 := by
    simp only [stepAluWord, d10, ht1_11, ht0_11]; rfl
  have hs12 : stepAluWord (encSltu  REG_T0 REG_A0 REG_T3) st12 = some st13 := by
    simp only [stepAluWord, d11, ha0_12, ht3_12]; rfl
  have hs13 : stepAluWord (encAddi  REG_T0 REG_T0 (-1#12)) st13 = some st14 := by
    simp only [stepAluWord, d12, ht0_13]; rfl
  have hs14 : stepAluWord (encAnd   REG_T0 REG_T0 REG_T3) st14 = some st15 := by
    simp only [stepAluWord, d13, ht0_14, ht3_14]; rfl
  have hs15 : stepAluWord (encSub   REG_A0 REG_A0 REG_T0) st15 = some st16 := by
    simp only [stepAluWord, d14, ha0_15, ht0_15]; rfl
  -- Chain all 16 steps cleanly
  refine ⟨st16, ?_, ?_, ?_, ?_⟩
  · unfold p61MulRoutine
    exact runAluWords_cons_of_step hs0 <|
          runAluWords_cons_of_step hs1 <|
          runAluWords_cons_of_step hs2 <|
          runAluWords_cons_of_step hs3 <|
          runAluWords_cons_of_step hs4 <|
          runAluWords_cons_of_step hs5 <|
          runAluWords_cons_of_step hs6 <|
          runAluWords_cons_of_step hs7 <|
          runAluWords_cons_of_step hs8 <|
          runAluWords_cons_of_step hs9 <|
          runAluWords_cons_of_step hs10 <|
          runAluWords_cons_of_step hs11 <|
          runAluWords_cons_of_step hs12 <|
          runAluWords_cons_of_step hs13 <|
          runAluWords_cons_of_step hs14 <|
          runAluWords_cons_of_step hs15 rfl
  · exact ha0_16
  · rw [ht3_16]; exact p61_const_eq
  · intro r ht0 ht1 ht2 ha0 ht3
    rw [regGet_regSet_ne _ _ _ _ ha0,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ha0,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ht1,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ht1,
        regGet_regSet_ne _ _ _ _ ht1,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ht2,
        regGet_regSet_ne _ _ _ _ ht1,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ht3,
        regGet_regSet_ne _ _ _ _ ht3]

private theorem runAluWords_wcMac61AddTail (regs : BitVec 5 → BitVec 64)
    (ht3 : regGet regs REG_T3 = P61_BV) :
    ∃ regs', runAluWords wcMac61AddTail regs = some regs' ∧
      regGet regs' REG_A0 = p61CondSub (regGet regs REG_A0 + regGet regs REG_A2) ∧
      ∀ r, r ≠ REG_T0 → r ≠ REG_A0 → regGet regs' r = regGet regs r := by
  have d0 : decodeStage3 (encAdd  REG_A0 REG_A0 REG_A2)  = .base (.add REG_A0 REG_A0 REG_A2)   := rfl
  have d1 : decodeStage3 (encSltu REG_T0 REG_A0 REG_T3)  = .base (.sltu REG_T0 REG_A0 REG_T3)  := rfl
  have d2 : decodeStage3 (encAddi REG_T0 REG_T0 (-1#12)) = .base (.addi REG_T0 REG_T0 (-1#12)) := rfl
  have d3 : decodeStage3 (encAnd  REG_T0 REG_T0 REG_T3)  = .base (.and REG_T0 REG_T0 REG_T3)   := rfl
  have d4 : decodeStage3 (encSub  REG_A0 REG_A0 REG_T0)  = .base (.sub REG_A0 REG_A0 REG_T0)   := rfl
  let u    : BitVec 64 := regGet regs REG_A0 + regGet regs REG_A2
  let lt   : BitVec 64 := if BitVec.ult u P61_BV then 1#64 else 0#64
  let m0   : BitVec 64 := lt + (-1#12).signExtend 64
  let m    : BitVec 64 := m0 &&& P61_BV
  let res  : BitVec 64 := u - m
  let st1 := regSet regs REG_A0 u
  let st2 := regSet st1  REG_T0 lt
  let st3 := regSet st2  REG_T0 m0
  let st4 := regSet st3  REG_T0 m
  let st5 := regSet st4  REG_A0 res
  have ha0_1 : regGet st1 REG_A0 = u      := regGet_regSet_eq _ _ _ (by decide)
  have ht3_1 : regGet st1 REG_T3 = P61_BV := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3]
  have ht0_2 : regGet st2 REG_T0 = lt     := regGet_regSet_eq _ _ _ (by decide)
  have ha0_2 : regGet st2 REG_A0 = u      := by rw [regGet_regSet_ne _ _ _ _ (by decide), ha0_1]
  have ht3_2 : regGet st2 REG_T3 = P61_BV := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_1]
  have ht0_3 : regGet st3 REG_T0 = m0     := regGet_regSet_eq _ _ _ (by decide)
  have ha0_3 : regGet st3 REG_A0 = u      := by rw [regGet_regSet_ne _ _ _ _ (by decide), ha0_2]
  have ht3_3 : regGet st3 REG_T3 = P61_BV := by rw [regGet_regSet_ne _ _ _ _ (by decide), ht3_2]
  have ht0_4 : regGet st4 REG_T0 = m      := regGet_regSet_eq _ _ _ (by decide)
  have ha0_4 : regGet st4 REG_A0 = u      := by rw [regGet_regSet_ne _ _ _ _ (by decide), ha0_3]
  have ha0_5 : regGet st5 REG_A0 = res    := regGet_regSet_eq _ _ _ (by decide)
  have hs0 : stepAluWord (encAdd  REG_A0 REG_A0 REG_A2)  regs = some st1 := by simp only [stepAluWord, d0]; rfl
  have hs1 : stepAluWord (encSltu REG_T0 REG_A0 REG_T3)  st1  = some st2 := by simp only [stepAluWord, d1, ha0_1, ht3_1]; rfl
  have hs2 : stepAluWord (encAddi REG_T0 REG_T0 (-1#12)) st2  = some st3 := by simp only [stepAluWord, d2, ht0_2]; rfl
  have hs3 : stepAluWord (encAnd  REG_T0 REG_T0 REG_T3)  st3  = some st4 := by simp only [stepAluWord, d3, ht0_3, ht3_3]; rfl
  have hs4 : stepAluWord (encSub  REG_A0 REG_A0 REG_T0)  st4  = some st5 := by simp only [stepAluWord, d4, ha0_4, ht0_4]; rfl
  refine ⟨st5, ?_, ha0_5, ?_⟩
  · unfold wcMac61AddTail
    exact runAluWords_cons_of_step hs0 <|
          runAluWords_cons_of_step hs1 <|
          runAluWords_cons_of_step hs2 <|
          runAluWords_cons_of_step hs3 <|
          runAluWords_cons_of_step hs4 rfl
  · intro r ht0 ha0
    rw [regGet_regSet_ne _ _ _ _ ha0,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ht0,
        regGet_regSet_ne _ _ _ _ ha0]

private theorem runAluWords_wcVerify61CmpTail (regs : BitVec 5 → BitVec 64) :
    ∃ regs', runAluWords wcVerify61CmpTail regs = some regs' ∧
      regGet regs' REG_A0 =
        (if BitVec.ult (regGet regs REG_A0 ^^^ regGet regs REG_A3) ((1#12).signExtend 64)
         then 1#64 else 0#64) ∧
      ∀ r, r ≠ REG_T0 → r ≠ REG_A0 → regGet regs' r = regGet regs r := by
  have d0 : decodeStage3 (encXor   REG_T0 REG_A0 REG_A3) = .base (.xor REG_T0 REG_A0 REG_A3) := rfl
  have d1 : decodeStage3 (encSltiu REG_A0 REG_T0 1#12)   = .base (.sltiu REG_A0 REG_T0 1#12) := rfl
  let diff : BitVec 64 := regGet regs REG_A0 ^^^ regGet regs REG_A3
  let ok   : BitVec 64 := if BitVec.ult diff ((1#12).signExtend 64) then 1#64 else 0#64
  let st1 := regSet regs REG_T0 diff
  let st2 := regSet st1  REG_A0 ok
  have ht0_1 : regGet st1 REG_T0 = diff := regGet_regSet_eq _ _ _ (by decide)
  have ha0_2 : regGet st2 REG_A0 = ok   := regGet_regSet_eq _ _ _ (by decide)
  have hs0 : stepAluWord (encXor   REG_T0 REG_A0 REG_A3) regs = some st1 := by simp only [stepAluWord, d0]; rfl
  have hs1 : stepAluWord (encSltiu REG_A0 REG_T0 1#12)   st1  = some st2 := by simp only [stepAluWord, d1, ht0_1]; rfl
  refine ⟨st2, ?_, ha0_2, ?_⟩
  · unfold wcVerify61CmpTail
    exact runAluWords_cons_of_step hs0 <| runAluWords_cons_of_step hs1 rfl
  · intro r ht0 ha0
    rw [regGet_regSet_ne _ _ _ _ ha0, regGet_regSet_ne _ _ _ _ ht0]

/-! ### Part 6: Universally Quantified Bare-Metal Execution & Unconditional Forgery Rejection -/

/-- **Bare-Metal RV64GC Field Multiplication Exactness (`p61MulRoutine_exec_exact`)**:
    For ALL `a b : BitVec 64` with `a.toNat < P61` and `b.toNat < P61`, and ANY M-mode
    `Stage3State` whose ROM at `st.pc` (`0x8000_0000..0x8000_0FFF`, `pc + 64 ≤ 0x8000_1000`)
    contains `p61MulRoutine` with `a0 = a` and `a1 = b`, running `runStage3 p61MulRoutine.length st`
    advances `pc` by `4 * 16 = 64` bytes in exactly `16` cycles and places the exact Mersenne
    prime-field product `fpMul P61 ⟨a, ha⟩ ⟨b, hb⟩` into `a0` (`10#5`), leaving memory, CSRs,
    privilege mode, and all non-scratch registers untouched. -/
theorem p61MulRoutine_exec_exact (st : Stage3State) (a b : BitVec 64)
    (ha : a.toNat < P61) (hb : b.toNat < P61)
    (hReady : MModeRomExecReady st p61MulRoutine)
    (ha0 : readReg3 st 10#5 = a) (ha1 : readReg3 st 11#5 = b) :
    let st' := runStage3 p61MulRoutine.length st
    st'.pc = st.pc + BitVec.ofNat 64 (4 * p61MulRoutine.length) ∧
    st'.mcycle = st.mcycle + p61MulRoutine.length ∧
    st'.privMode = PRIV_M ∧
    st'.halted = false ∧
    st'.trapped = false ∧
    st'.mem = st.mem ∧
    readReg3 st' 10#5 = BitVec.ofNat 64 (PhysProofISA.ItsCrypto.fpMul P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).val ∧
    readReg3 st' 28#5 = P61_BV ∧
    ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 28#5 → readReg3 st' r = readReg3 st r := by
  rcases runAluWords_p61Mul st.regs with ⟨regs', hrun, ha0', ht3', hframe⟩
  have hexec := runStage3_aluWords p61MulRoutine st regs' hReady hrun
  rcases hReady with ⟨hPriv, hHalted, hTrapped, _, _, _, _⟩
  dsimp only
  rw [hexec]
  refine ⟨rfl, rfl, hPriv, hHalted, hTrapped, rfl, ?_, ?_, ?_⟩
  · change regGet regs' REG_A0 = _
    rw [ha0']
    have ha' : regGet st.regs REG_A0 = a := ha0
    have hb' : regGet st.regs REG_A1 = b := ha1
    rw [ha', hb', p61Mul_math_exact a b ha hb]
    rfl
  · exact ht3'
  · intro r h5 h6 h7 h10 h28
    exact hframe r h5 h6 h7 h10 h28

/-- **Bare-Metal RV64GC Wegman–Carter MAC Exactness (`wcMac61Routine_exec_exact`)**:
    For ALL `k1 k2 msg : BitVec 64` (`< P61`) and ANY M-mode ROM-ready `Stage3State` with
    `a0 = k1`, `a1 = msg`, `a2 = k2`, executing `wcMac61Routine` (`21` cycles, `84` bytes)
    advances `pc` by `84` bytes and computes the exact information-theoretic tag
    `PhysProofISA.ItsCrypto.wcMac61 ⟨k1, hk1⟩ ⟨k2, hk2⟩ ⟨msg, hmsg⟩` in `a0` (`10#5`). -/
theorem wcMac61Routine_exec_exact (st : Stage3State) (k1 k2 msg : BitVec 64)
    (hk1 : k1.toNat < P61) (hk2 : k2.toNat < P61) (hmsg : msg.toNat < P61)
    (hReady : MModeRomExecReady st wcMac61Routine)
    (ha0 : readReg3 st 10#5 = k1) (ha1 : readReg3 st 11#5 = msg) (ha2 : readReg3 st 12#5 = k2) :
    let st' := runStage3 wcMac61Routine.length st
    st'.pc = st.pc + BitVec.ofNat 64 (4 * wcMac61Routine.length) ∧
    st'.mcycle = st.mcycle + wcMac61Routine.length ∧
    st'.privMode = PRIV_M ∧
    st'.halted = false ∧
    st'.trapped = false ∧
    st'.mem = st.mem ∧
    readReg3 st' 10#5 =
      BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg.toNat, hmsg⟩).val ∧
    ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 28#5 → readReg3 st' r = readReg3 st r := by
  rcases runAluWords_p61Mul st.regs with ⟨regs1, hrun1, ha0_1, ht3_1, hframe1⟩
  rcases runAluWords_wcMac61AddTail regs1 ht3_1 with ⟨regs2, hrun2, ha0_2, hframe2⟩
  have hrun : runAluWords wcMac61Routine st.regs = some regs2 :=
    runAluWords_append p61MulRoutine wcMac61AddTail st.regs regs1 regs2 hrun1 hrun2
  have hexec := runStage3_aluWords wcMac61Routine st regs2 hReady hrun
  rcases hReady with ⟨hPriv, hHalted, hTrapped, _, _, _, _⟩
  dsimp only
  rw [hexec]
  refine ⟨rfl, rfl, hPriv, hHalted, hTrapped, rfl, ?_, ?_⟩
  · change regGet regs2 REG_A0 = _
    have ha2_1 : regGet regs1 REG_A2 = k2 := by
      rw [hframe1 REG_A2 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact ha2
    have ha0' : regGet st.regs REG_A0 = k1 := ha0
    have ha1' : regGet st.regs REG_A1 = msg := ha1
    rw [ha0_2, ha0_1, ha2_1, ha0', ha1']
    exact wcMac61_math_exact k1 k2 msg hk1 hk2 hmsg
  · intro r h5 h6 h7 h10 h28
    change regGet regs2 r = regGet st.regs r
    rw [hframe2 r h5 h10, hframe1 r h5 h6 h7 h10 h28]

/-- **Bare-Metal RV64GC Constant-Time MAC Verification Exactness (`wcVerify61Routine_exec_exact`)**:
    For ALL `k1 k2 msg expectedTag : BitVec 64` with `k1, k2, msg < P61`, running `wcVerify61Routine`
    (`23` cycles, `92` bytes) computes `1#64` in `a0` iff `expectedTag` equals the exact
    `wcMac61` tag, and `0#64` otherwise — in constant time with zero secret-dependent branches. -/
theorem wcVerify61Routine_exec_exact (st : Stage3State) (k1 k2 msg expectedTag : BitVec 64)
    (hk1 : k1.toNat < P61) (hk2 : k2.toNat < P61) (hmsg : msg.toNat < P61)
    (hReady : MModeRomExecReady st wcVerify61Routine)
    (ha0 : readReg3 st 10#5 = k1) (ha1 : readReg3 st 11#5 = msg)
    (ha2 : readReg3 st 12#5 = k2) (ha3 : readReg3 st 13#5 = expectedTag) :
    let st' := runStage3 wcVerify61Routine.length st
    st'.pc = st.pc + BitVec.ofNat 64 (4 * wcVerify61Routine.length) ∧
    st'.mcycle = st.mcycle + wcVerify61Routine.length ∧
    st'.privMode = PRIV_M ∧
    st'.halted = false ∧
    st'.trapped = false ∧
    st'.mem = st.mem ∧
    readReg3 st' 10#5 =
      (if BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg.toNat, hmsg⟩).val ==
            expectedTag
       then 1#64 else 0#64) ∧
    ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 28#5 → readReg3 st' r = readReg3 st r := by
  rcases runAluWords_p61Mul st.regs with ⟨regs1, hrun1, ha0_1, ht3_1, hframe1⟩
  rcases runAluWords_wcMac61AddTail regs1 ht3_1 with ⟨regs2, hrun2, ha0_2, hframe2⟩
  rcases runAluWords_wcVerify61CmpTail regs2 with ⟨regs3, hrun3, ha0_3, hframe3⟩
  have hrun12 : runAluWords wcMac61Routine st.regs = some regs2 :=
    runAluWords_append p61MulRoutine wcMac61AddTail st.regs regs1 regs2 hrun1 hrun2
  have hrun : runAluWords wcVerify61Routine st.regs = some regs3 :=
    runAluWords_append wcMac61Routine wcVerify61CmpTail st.regs regs2 regs3 hrun12 hrun3
  have hexec := runStage3_aluWords wcVerify61Routine st regs3 hReady hrun
  rcases hReady with ⟨hPriv, hHalted, hTrapped, _, _, _, _⟩
  dsimp only
  rw [hexec]
  refine ⟨rfl, rfl, hPriv, hHalted, hTrapped, rfl, ?_, ?_⟩
  · change regGet regs3 REG_A0 = _
    have ha2_1 : regGet regs1 REG_A2 = k2 := by
      rw [hframe1 REG_A2 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact ha2
    have ha3_2 : regGet regs2 REG_A3 = expectedTag := by
      rw [hframe2 REG_A3 (by decide) (by decide),
          hframe1 REG_A3 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact ha3
    have ha0' : regGet st.regs REG_A0 = k1 := ha0
    have ha1' : regGet st.regs REG_A1 = msg := ha1
    have htag : regGet regs2 REG_A0 =
        BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg.toNat, hmsg⟩).val := by
      rw [ha0_2, ha0_1, ha2_1, ha0', ha1']
      exact wcMac61_math_exact k1 k2 msg hk1 hk2 hmsg
    rw [ha0_3, htag, ha3_2]
    exact ct_eq_check_exact _ expectedTag
  · intro r h5 h6 h7 h10 h28
    change regGet regs3 r = regGet st.regs r
    rw [hframe3 r h5 h10, hframe2 r h5 h10, hframe1 r h5 h6 h7 h10 h28]

/-- **Authentic Tag Acceptance (`wcVerify61Routine_accepts_authentic`)**:
    For ALL `k1 k2 msg : BitVec 64` (`< P61`), passing the true Wegman–Carter tag into `a3`
    ALWAYS returns `a0 = 1#64` after executing `wcVerify61Routine`. -/
theorem wcVerify61Routine_accepts_authentic (st : Stage3State) (k1 k2 msg : BitVec 64)
    (hk1 : k1.toNat < P61) (hk2 : k2.toNat < P61) (hmsg : msg.toNat < P61)
    (hReady : MModeRomExecReady st wcVerify61Routine)
    (ha0 : readReg3 st 10#5 = k1) (ha1 : readReg3 st 11#5 = msg) (ha2 : readReg3 st 12#5 = k2)
    (ha3 : readReg3 st 13#5 =
      BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg.toNat, hmsg⟩).val) :
    readReg3 (runStage3 wcVerify61Routine.length st) 10#5 = 1#64 := by
  have hexec := wcVerify61Routine_exec_exact st k1 k2 msg _ hk1 hk2 hmsg hReady ha0 ha1 ha2 ha3
  rw [hexec.2.2.2.2.2.2.1]
  simp

/-- Prime-field cancellation lemma over $\mathbb{F}_{2^{61}-1}$ via `PhysProofISA.ItsCrypto.p61_prime`:
    for any nonzero `k1 < P61`, the map `m ↦ wcMac61 k1 k2 m` is strictly injective on `Fin P61`. -/
theorem wcMac61_injective_in_msg {k1 k2 m1 m2 : Fin P61} (hk1 : k1.val ≠ 0)
    (heq : PhysProofISA.ItsCrypto.wcMac61 k1 k2 m1 = PhysProofISA.ItsCrypto.wcMac61 k1 k2 m2) :
    m1 = m2 := by
  have hval : ((k1.val * m1.val) % P61 + k2.val) % P61 =
              ((k1.val * m2.val) % P61 + k2.val) % P61 := congrArg Fin.val heq
  -- Cancel additive mask k2 mod P61
  have hmul_mod : (k1.val * m1.val) % P61 = (k1.val * m2.val) % P61 := by
    have hadd : (((k1.val * m1.val) % P61 + k2.val) + (P61 - k2.val)) % P61 =
                (((k1.val * m2.val) % P61 + k2.val) + (P61 - k2.val)) % P61 := by
      rw [Nat.add_mod ((k1.val * m1.val) % P61 + k2.val), hval,
          ← Nat.add_mod ((k1.val * m2.val) % P61 + k2.val)]
    have hlt1 : (k1.val * m1.val) % P61 < P61 := Nat.mod_lt _ (by decide)
    have hlt2 : (k1.val * m2.val) % P61 < P61 := Nat.mod_lt _ (by decide)
    have hk2lt : k2.val < P61 := k2.isLt
    have hlhs : ((k1.val * m1.val) % P61 + k2.val) + (P61 - k2.val) =
                (k1.val * m1.val) % P61 + P61 := by omega
    have hrhs : ((k1.val * m2.val) % P61 + k2.val) + (P61 - k2.val) =
                (k1.val * m2.val) % P61 + P61 := by omega
    rw [hlhs, hrhs, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hadd
    exact hadd
  -- Use prime integral domain property (`p61_prime`) on `k1 * |m1 - m2| ≡ 0 (mod P61)`
  have hcancel_lt : ∀ x y : Fin P61, x.val < y.val →
      (k1.val * x.val) % P61 = (k1.val * y.val) % P61 → False := by
    intro x y hxy hmod
    have hle : k1.val * x.val ≤ k1.val * y.val := Nat.mul_le_mul_left k1.val (Nat.le_of_lt hxy)
    have hsub_mod : (k1.val * (y.val - x.val)) % P61 = 0 := by
      rw [Nat.mul_sub]
      have hx_div := (Nat.div_add_mod (k1.val * x.val) P61).symm
      have hy_div := (Nat.div_add_mod (k1.val * y.val) P61).symm
      have hdiff : k1.val * y.val - k1.val * x.val =
                   P61 * (k1.val * y.val / P61 - k1.val * x.val / P61) := by
        rw [Nat.mul_sub]
        omega
      rw [hdiff, Nat.mul_mod_right]
    rcases (PhysProofISA.ItsCrypto.mul_mod_prime_eq_zero_iff PhysProofISA.ItsCrypto.p61_prime k1.val (y.val - x.val)).mp hsub_mod with hk | hd
    · rw [Nat.mod_eq_of_lt k1.isLt] at hk
      exact hk1 hk
    · have hylt : y.val < P61 := y.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hd
      omega
  apply Fin.ext
  by_cases h1 : m1.val < m2.val
  · exact False.elim (hcancel_lt m1 m2 h1 hmul_mod)
  · by_cases h2 : m2.val < m1.val
    · exact False.elim (hcancel_lt m2 m1 h2 hmul_mod.symm)
    · omega

/-- **Unconditional Tamper Rejection (`wcVerify61Routine_rejects_any_tamper`)**:
    For ALL `k1 k2 msg1 msg2 : BitVec 64` (`< P61`) with `k1.toNat ≠ 0` and `msg1 ≠ msg2`,
    executing `wcVerify61Routine` on tampered message `msg2` against `msg1`'s authentic tag
    ALWAYS returns `a0 = 0#64` — unconditionally via `PhysProofISA.ItsCrypto.p61_prime`, with zero
    computational hardness assumptions. -/
theorem wcVerify61Routine_rejects_any_tamper (st : Stage3State) (k1 k2 msg1 msg2 : BitVec 64)
    (hk1 : k1.toNat < P61) (hk1_nz : k1.toNat ≠ 0)
    (hk2 : k2.toNat < P61) (hmsg1 : msg1.toNat < P61) (hmsg2 : msg2.toNat < P61)
    (hne : msg1 ≠ msg2)
    (hReady : MModeRomExecReady st wcVerify61Routine)
    (ha0 : readReg3 st 10#5 = k1) (ha1 : readReg3 st 11#5 = msg2) (ha2 : readReg3 st 12#5 = k2)
    (ha3 : readReg3 st 13#5 =
      BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg1.toNat, hmsg1⟩).val) :
    readReg3 (runStage3 wcVerify61Routine.length st) 10#5 = 0#64 := by
  have hexec := wcVerify61Routine_exec_exact st k1 k2 msg2 _ hk1 hk2 hmsg2 hReady ha0 ha1 ha2 ha3
  rw [hexec.2.2.2.2.2.2.1]
  let t1 := PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg1.toNat, hmsg1⟩
  let t2 := PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg2.toNat, hmsg2⟩
  have htag_ne : BitVec.ofNat 64 t2.val ≠ BitVec.ofNat 64 t1.val := by
    intro hbv
    have hnat : t2.val = t1.val := by
      have h := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (Nat.lt_trans t2.isLt p61_lt_2p64),
          Nat.mod_eq_of_lt (Nat.lt_trans t1.isLt p61_lt_2p64)] at h
      exact h
    have hfin : (⟨msg2.toNat, hmsg2⟩ : Fin P61) = ⟨msg1.toNat, hmsg1⟩ :=
      wcMac61_injective_in_msg hk1_nz (Fin.ext hnat)
    exact hne (BitVec.eq_of_toNat_eq (congrArg Fin.val hfin).symm)
  have hbeq : (BitVec.ofNat 64 t2.val == BitVec.ofNat 64 t1.val) = false := beq_false_of_ne htag_ne
  change (if (BitVec.ofNat 64 t2.val == BitVec.ofNat 64 t1.val) = true then 1#64 else 0#64) = 0#64
  rw [hbeq]
  rfl

/-- Pure kernel helper: flipping any bit `bit < 60` in a `< 2^60` word stays strictly below `2^60`
    and produces a strictly distinct `BitVec 64`. -/
private theorem bit_flip_lt60_props (msg : BitVec 64) (bit : Nat)
    (hmsg : msg.toNat < 2 ^ 60) (hbit : bit < 60) :
    (msg ^^^ (1#64 <<< bit)).toNat < 2 ^ 60 ∧ msg ≠ (msg ^^^ (1#64 <<< bit)) := by
  have hmask_toNat : (1#64 <<< bit).toNat = 2 ^ bit := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hpow : 2 ^ bit < 2 ^ 60 := Nat.pow_lt_pow_right (by omega) hbit
    have h260 : 2 ^ 60 < 2 ^ 64 := by decide
    have h1 : 1 % 2 ^ 64 = 1 := by decide
    rw [h1, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hmask_lt60 : (1#64 <<< bit).toNat < 2 ^ 60 := by
    rw [hmask_toNat]
    exact Nat.pow_lt_pow_right (by omega) hbit
  constructor
  · rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow hmsg hmask_lt60
  · intro heq
    have hxor : msg ^^^ msg = msg ^^^ (msg ^^^ (1#64 <<< bit)) := congrArg (msg ^^^ ·) heq
    rw [BitVec.xor_self, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hxor
    have hnat := congrArg BitVec.toNat hxor
    rw [hmask_toNat] at hnat
    have hpos : 0 < 2 ^ bit := Nat.pow_pos (by omega)
    simp only [BitVec.toNat_ofNat] at hnat
    omega

/-- **Unconditional Single-Bit-Flip Tamper Rejection (`wcVerify61Routine_rejects_single_bit_flip`)**:
    For ALL `k1 k2 msg : BitVec 64` with `0 < k1.toNat < P61`, `k2.toNat < P61`, `msg.toNat < 2^60`,
    and ANY bit index `bit < 60`, flipping bit `bit` (`msg ^^^ (1#64 <<< bit)`) ALWAYS causes
    `wcVerify61Routine` to return `a0 = 0#64`. -/
theorem wcVerify61Routine_rejects_single_bit_flip (st : Stage3State) (k1 k2 msg : BitVec 64)
    (bit : Nat)
    (hk1_pos : 0 < k1.toNat) (hk1_lt : k1.toNat < P61) (hk2 : k2.toNat < P61)
    (hmsg : msg.toNat < 2 ^ 60) (hbit : bit < 60)
    (hReady : MModeRomExecReady st wcVerify61Routine)
    (ha0 : readReg3 st 10#5 = k1)
    (ha1 : readReg3 st 11#5 = msg ^^^ (1#64 <<< bit))
    (ha2 : readReg3 st 12#5 = k2)
    (ha3 : readReg3 st 13#5 =
      BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1_lt⟩ ⟨k2.toNat, hk2⟩
        ⟨msg.toNat, Nat.lt_trans hmsg (by decide : 2 ^ 60 < P61)⟩).val) :
    readReg3 (runStage3 wcVerify61Routine.length st) 10#5 = 0#64 := by
  have ⟨hflip_lt60, hne⟩ := bit_flip_lt60_props msg bit hmsg hbit
  have h260_lt : 2 ^ 60 < P61 := by decide
  have hmsg_lt : msg.toNat < P61 := Nat.lt_trans hmsg h260_lt
  have hflip_lt : (msg ^^^ (1#64 <<< bit)).toNat < P61 := Nat.lt_trans hflip_lt60 h260_lt
  exact wcVerify61Routine_rejects_any_tamper st k1 k2 msg (msg ^^^ (1#64 <<< bit))
    hk1_lt (by omega) hk2 hmsg_lt hflip_lt hne hReady ha0 ha1 ha2 ha3

/-- **Bare-Metal RV64GC Strongly Universal₂ Key-Uniqueness Lift (`wcMac61Routine_universal_unique_key`)**:
    Lifts `PhysProofISA.ItsCrypto.wcMac61_universal_unique_key` directly to bare-metal `Stage3State`
    execution of `wcMac61Routine`: for ANY two distinct messages `m1 ≠ m2 : Fin P61` and ANY
    target tags `t1 t2 : Fin P61`, there exists a **UNIQUE** key pair `(k1, k2) : Fin P61 × Fin P61`
    under which `wcMac61Routine` produces `BitVec.ofNat 64 t1.val` on `m1` and
    `BitVec.ofNat 64 t2.val` on `m2` — establishing exact $1 / (2^{61} - 1)$ information-theoretic
    forgery probability at the RV64GC machine-code boundary. -/
theorem wcMac61Routine_universal_unique_key (m1 m2 t1 t2 : Fin P61) (hne : m1 ≠ m2) :
    ∃ k : Fin P61 × Fin P61,
      (∀ st1 st2 : Stage3State,
        MModeRomExecReady st1 wcMac61Routine →
        MModeRomExecReady st2 wcMac61Routine →
        readReg3 st1 10#5 = BitVec.ofNat 64 k.1.val →
        readReg3 st1 11#5 = BitVec.ofNat 64 m1.val →
        readReg3 st1 12#5 = BitVec.ofNat 64 k.2.val →
        readReg3 st2 10#5 = BitVec.ofNat 64 k.1.val →
        readReg3 st2 11#5 = BitVec.ofNat 64 m2.val →
        readReg3 st2 12#5 = BitVec.ofNat 64 k.2.val →
        readReg3 (runStage3 wcMac61Routine.length st1) 10#5 = BitVec.ofNat 64 t1.val ∧
        readReg3 (runStage3 wcMac61Routine.length st2) 10#5 = BitVec.ofNat 64 t2.val) ∧
      ∀ k' : Fin P61 × Fin P61,
        (∀ st1 st2 : Stage3State,
          MModeRomExecReady st1 wcMac61Routine →
          MModeRomExecReady st2 wcMac61Routine →
          readReg3 st1 10#5 = BitVec.ofNat 64 k'.1.val →
          readReg3 st1 11#5 = BitVec.ofNat 64 m1.val →
          readReg3 st1 12#5 = BitVec.ofNat 64 k'.2.val →
          readReg3 st2 10#5 = BitVec.ofNat 64 k'.1.val →
          readReg3 st2 11#5 = BitVec.ofNat 64 m2.val →
          readReg3 st2 12#5 = BitVec.ofNat 64 k'.2.val →
          readReg3 (runStage3 wcMac61Routine.length st1) 10#5 = BitVec.ofNat 64 t1.val ∧
          readReg3 (runStage3 wcMac61Routine.length st2) 10#5 = BitVec.ofNat 64 t2.val) →
        k' = k := by
  rcases PhysProofISA.ItsCrypto.wcMac61_universal_unique_key m1 m2 t1 t2 hne with ⟨k, ⟨hk1_eq, hk2_eq⟩, huniq⟩
  have finBvToNat : ∀ x : Fin P61, (BitVec.ofNat 64 x.val).toNat = x.val := fun x => by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt p61_lt_2p64)
  refine ⟨k, ?_, ?_⟩
  · intro st1 st2 hR1 hR2 h1a0 h1a1 h1a2 h2a0 h2a1 h2a2
    have hk1_lt : (BitVec.ofNat 64 k.1.val).toNat < P61 := by rw [finBvToNat]; exact k.1.isLt
    have hk2_lt : (BitVec.ofNat 64 k.2.val).toNat < P61 := by rw [finBvToNat]; exact k.2.isLt
    have hm1_lt : (BitVec.ofNat 64 m1.val).toNat < P61 := by rw [finBvToNat]; exact m1.isLt
    have hm2_lt : (BitVec.ofNat 64 m2.val).toNat < P61 := by rw [finBvToNat]; exact m2.isLt
    have he1 := wcMac61Routine_exec_exact st1 _ _ _ hk1_lt hk2_lt hm1_lt hR1 h1a0 h1a1 h1a2
    have he2 := wcMac61Routine_exec_exact st2 _ _ _ hk1_lt hk2_lt hm2_lt hR2 h2a0 h2a1 h2a2
    have hfk1 : (⟨(BitVec.ofNat 64 k.1.val).toNat, hk1_lt⟩ : Fin P61) = k.1 := Fin.ext (finBvToNat k.1)
    have hfk2 : (⟨(BitVec.ofNat 64 k.2.val).toNat, hk2_lt⟩ : Fin P61) = k.2 := Fin.ext (finBvToNat k.2)
    have hfm1 : (⟨(BitVec.ofNat 64 m1.val).toNat, hm1_lt⟩ : Fin P61) = m1 := Fin.ext (finBvToNat m1)
    have hfm2 : (⟨(BitVec.ofNat 64 m2.val).toNat, hm2_lt⟩ : Fin P61) = m2 := Fin.ext (finBvToNat m2)
    constructor
    · rw [he1.2.2.2.2.2.2.1, hfk1, hfk2, hfm1, hk1_eq]
    · rw [he2.2.2.2.2.2.2.1, hfk1, hfk2, hfm2, hk2_eq]
  · intro k' hall
    let baseSt := mkStage3State wcMac61Routine [] []
    let st1 : Stage3State :=
      { baseSt with regs := fun r =>
          if r == 10#5 then BitVec.ofNat 64 k'.1.val
          else if r == 11#5 then BitVec.ofNat 64 m1.val
          else if r == 12#5 then BitVec.ofNat 64 k'.2.val
          else 0#64 }
    let st2 : Stage3State :=
      { baseSt with regs := fun r =>
          if r == 10#5 then BitVec.ofNat 64 k'.1.val
          else if r == 11#5 then BitVec.ofNat 64 m2.val
          else if r == 12#5 then BitVec.ofNat 64 k'.2.val
          else 0#64 }
    have hRbase : MModeRomExecReady baseSt wcMac61Routine :=
      mmodeRomExecReady_mkStage3State wcMac61Routine [] [] (by decide)
    have hR1 : MModeRomExecReady st1 wcMac61Routine := hRbase
    have hR2 : MModeRomExecReady st2 wcMac61Routine := hRbase
    have ⟨ht1_eq, ht2_eq⟩ := hall st1 st2 hR1 hR2 rfl rfl rfl rfl rfl rfl
    have hk1_lt : (BitVec.ofNat 64 k'.1.val).toNat < P61 := by rw [finBvToNat]; exact k'.1.isLt
    have hk2_lt : (BitVec.ofNat 64 k'.2.val).toNat < P61 := by rw [finBvToNat]; exact k'.2.isLt
    have hm1_lt : (BitVec.ofNat 64 m1.val).toNat < P61 := by rw [finBvToNat]; exact m1.isLt
    have hm2_lt : (BitVec.ofNat 64 m2.val).toNat < P61 := by rw [finBvToNat]; exact m2.isLt
    have he1 := wcMac61Routine_exec_exact st1 _ _ _ hk1_lt hk2_lt hm1_lt hR1 rfl rfl rfl
    have he2 := wcMac61Routine_exec_exact st2 _ _ _ hk1_lt hk2_lt hm2_lt hR2 rfl rfl rfl
    have hfk1 : (⟨(BitVec.ofNat 64 k'.1.val).toNat, hk1_lt⟩ : Fin P61) = k'.1 := Fin.ext (finBvToNat k'.1)
    have hfk2 : (⟨(BitVec.ofNat 64 k'.2.val).toNat, hk2_lt⟩ : Fin P61) = k'.2 := Fin.ext (finBvToNat k'.2)
    have hfm1 : (⟨(BitVec.ofNat 64 m1.val).toNat, hm1_lt⟩ : Fin P61) = m1 := Fin.ext (finBvToNat m1)
    have hfm2 : (⟨(BitVec.ofNat 64 m2.val).toNat, hm2_lt⟩ : Fin P61) = m2 := Fin.ext (finBvToNat m2)
    have hbv1 : BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 k'.1 k'.2 m1).val = BitVec.ofNat 64 t1.val := by
      have h := he1.2.2.2.2.2.2.1.symm.trans ht1_eq
      rwa [hfk1, hfk2, hfm1] at h
    have hbv2 : BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 k'.1 k'.2 m2).val = BitVec.ofNat 64 t2.val := by
      have h := he2.2.2.2.2.2.2.1.symm.trans ht2_eq
      rwa [hfk1, hfk2, hfm2] at h
    have heq1 : PhysProofISA.ItsCrypto.wcMac61 k'.1 k'.2 m1 = t1 := by
      apply Fin.ext
      have h := congrArg BitVec.toNat hbv1
      rwa [finBvToNat, finBvToNat] at h
    have heq2 : PhysProofISA.ItsCrypto.wcMac61 k'.1 k'.2 m2 = t2 := by
      apply Fin.ext
      have h := congrArg BitVec.toNat hbv2
      rwa [finBvToNat, finBvToNat] at h
    exact huniq k' ⟨heq1, heq2⟩

/-! ### Part 6: 244-Bit Independent Dual-`P61` RV64GC Verification (`< 1.881 × 10⁻³⁷`) -/

/-- Branchless constant-time dual-`P61` tag verification (`1#64` iff BOTH independent lanes match). -/
def dualWcVerify61Bv (k1A k2A k1B k2B msg tagA tagB : BitVec 64) : BitVec 64 :=
  wcVerify61Bv k1A msg k2A tagA &&& wcVerify61Bv k1B msg k2B tagB

/-- Constant-time dual-`P61` verifier returns `1#64` iff BOTH lane A and lane B tags match. -/
theorem dualWcVerify61Bv_eq_one_iff (k1A k2A k1B k2B msg tagA tagB : BitVec 64) :
    dualWcVerify61Bv k1A k2A k1B k2B msg tagA tagB = 1#64 ↔
      wcVerify61Bv k1A msg k2A tagA = 1#64 ∧ wcVerify61Bv k1B msg k2B tagB = 1#64 := by
  unfold dualWcVerify61Bv wcVerify61Bv
  by_cases hA : (wcMac61Bv k1A msg k2A ^^^ tagA).ult 1#64 = true <;>
    by_cases hB : (wcMac61Bv k1B msg k2B ^^^ tagB).ult 1#64 = true <;>
    simp [hA, hB]

/-- Dual-lane bare-metal RV64GC verification accepts authentic 122-bit tags on BOTH independent
    lanes via `wcVerify61Routine`, returning `1#64 &&& 1#64 = 1#64`. -/
theorem dualWcVerify61Routine_accepts_authentic
    (stA stB : Stage3State) (k1A k2A k1B k2B msg1 : BitVec 64)
    (hk1A_lt : k1A.toNat < P61) (hk2A : k2A.toNat < P61)
    (hk1B_lt : k1B.toNat < P61) (hk2B : k2B.toNat < P61)
    (hm1 : msg1.toNat < P61)
    (hRA : MModeRomExecReady stA wcVerify61Routine)
    (hRB : MModeRomExecReady stB wcVerify61Routine)
    (hAa0 : readReg3 stA 10#5 = k1A) (hAa1 : readReg3 stA 11#5 = msg1)
    (hAa2 : readReg3 stA 12#5 = k2A) (hAa3 : readReg3 stA 13#5 = wcMac61Bv k1A msg1 k2A)
    (hBa0 : readReg3 stB 10#5 = k1B) (hBa1 : readReg3 stB 11#5 = msg1)
    (hBa2 : readReg3 stB 12#5 = k2B) (hBa3 : readReg3 stB 13#5 = wcMac61Bv k1B msg1 k2B) :
    (readReg3 (runStage3 wcVerify61Routine.length stA) 10#5 &&&
      readReg3 (runStage3 wcVerify61Routine.length stB) 10#5) = 1#64 := by
  have hAccA := wcVerify61Routine_accepts_authentic stA k1A k2A msg1
    hk1A_lt hk2A hm1 hRA hAa0 hAa1 hAa2 (hAa3.trans (wcMac61_math_exact k1A k2A msg1 hk1A_lt hk2A hm1))
  have hAccB := wcVerify61Routine_accepts_authentic stB k1B k2B msg1
    hk1B_lt hk2B hm1 hRB hBa0 hBa1 hBa2 (hBa3.trans (wcMac61_math_exact k1B k2B msg1 hk1B_lt hk2B hm1))
  rw [hAccA, hAccB]
  decide

/-- Dual-lane bare-metal RV64GC verification rejects any tampered message `msg2 ≠ msg1` on BOTH
    independent lanes via `wcVerify61Routine`, returning `0#64 &&& 0#64 = 0#64`. -/
theorem dualWcVerify61Routine_rejects_tamper
    (stA stB : Stage3State) (k1A k2A k1B k2B msg1 msg2 : BitVec 64)
    (hk1A_lt : k1A.toNat < P61) (hk1A_pos : 0 < k1A.toNat) (hk2A : k2A.toNat < P61)
    (hk1B_lt : k1B.toNat < P61) (hk1B_pos : 0 < k1B.toNat) (hk2B : k2B.toNat < P61)
    (hm1 : msg1.toNat < P61) (hm2 : msg2.toNat < P61) (hne : msg2 ≠ msg1)
    (hRA : MModeRomExecReady stA wcVerify61Routine)
    (hRB : MModeRomExecReady stB wcVerify61Routine)
    (hAa0 : readReg3 stA 10#5 = k1A) (hAa1 : readReg3 stA 11#5 = msg2)
    (hAa2 : readReg3 stA 12#5 = k2A) (hAa3 : readReg3 stA 13#5 = wcMac61Bv k1A msg1 k2A)
    (hBa0 : readReg3 stB 10#5 = k1B) (hBa1 : readReg3 stB 11#5 = msg2)
    (hBa2 : readReg3 stB 12#5 = k2B) (hBa3 : readReg3 stB 13#5 = wcMac61Bv k1B msg1 k2B) :
    (readReg3 (runStage3 wcVerify61Routine.length stA) 10#5 &&&
      readReg3 (runStage3 wcVerify61Routine.length stB) 10#5) = 0#64 := by
  have hRejA := wcVerify61Routine_rejects_any_tamper stA k1A k2A msg1 msg2
    hk1A_lt (Nat.ne_of_gt hk1A_pos) hk2A hm1 hm2 hne.symm hRA hAa0 hAa1 hAa2
    (hAa3.trans (wcMac61_math_exact k1A k2A msg1 hk1A_lt hk2A hm1))
  have hRejB := wcVerify61Routine_rejects_any_tamper stB k1B k2B msg1 msg2
    hk1B_lt (Nat.ne_of_gt hk1B_pos) hk2B hm1 hm2 hne.symm hRB hBa0 hBa1 hBa2
    (hBa3.trans (wcMac61_math_exact k1B k2B msg1 hk1B_lt hk2B hm1))
  rw [hRejA, hRejB]
  decide

/-- Combined non-vacuity theorem: dual-lane bare-metal RV64GC verification BOTH accepts authentic
    122-bit tags (`= 1#64`) AND unconditionally rejects tampered messages (`= 0#64`). -/
theorem dualWcVerify61Routine_accepts_and_rejects_tamper
    (stAuthA stAuthB stTampA stTampB : Stage3State) (k1A k2A k1B k2B msg1 msg2 : BitVec 64)
    (hk1A_lt : k1A.toNat < P61) (hk1A_pos : 0 < k1A.toNat) (hk2A : k2A.toNat < P61)
    (hk1B_lt : k1B.toNat < P61) (hk1B_pos : 0 < k1B.toNat) (hk2B : k2B.toNat < P61)
    (hm1 : msg1.toNat < P61) (hm2 : msg2.toNat < P61) (hne : msg2 ≠ msg1)
    (hRAuthA : MModeRomExecReady stAuthA wcVerify61Routine)
    (hRAuthB : MModeRomExecReady stAuthB wcVerify61Routine)
    (hRTampA : MModeRomExecReady stTampA wcVerify61Routine)
    (hRTampB : MModeRomExecReady stTampB wcVerify61Routine)
    (hAuthAa0 : readReg3 stAuthA 10#5 = k1A) (hAuthAa1 : readReg3 stAuthA 11#5 = msg1)
    (hAuthAa2 : readReg3 stAuthA 12#5 = k2A) (hAuthAa3 : readReg3 stAuthA 13#5 = wcMac61Bv k1A msg1 k2A)
    (hAuthBa0 : readReg3 stAuthB 10#5 = k1B) (hAuthBa1 : readReg3 stAuthB 11#5 = msg1)
    (hAuthBa2 : readReg3 stAuthB 12#5 = k2B) (hAuthBa3 : readReg3 stAuthB 13#5 = wcMac61Bv k1B msg1 k2B)
    (hTampAa0 : readReg3 stTampA 10#5 = k1A) (hTampAa1 : readReg3 stTampA 11#5 = msg2)
    (hTampAa2 : readReg3 stTampA 12#5 = k2A) (hTampAa3 : readReg3 stTampA 13#5 = wcMac61Bv k1A msg1 k2A)
    (hTampBa0 : readReg3 stTampB 10#5 = k1B) (hTampBa1 : readReg3 stTampB 11#5 = msg2)
    (hTampBa2 : readReg3 stTampB 12#5 = k2B) (hTampBa3 : readReg3 stTampB 13#5 = wcMac61Bv k1B msg1 k2B) :
    (readReg3 (runStage3 wcVerify61Routine.length stAuthA) 10#5 &&&
      readReg3 (runStage3 wcVerify61Routine.length stAuthB) 10#5) = 1#64 ∧
    (readReg3 (runStage3 wcVerify61Routine.length stTampA) 10#5 &&&
      readReg3 (runStage3 wcVerify61Routine.length stTampB) 10#5) = 0#64 :=
  ⟨dualWcVerify61Routine_accepts_authentic stAuthA stAuthB k1A k2A k1B k2B msg1
      hk1A_lt hk2A hk1B_lt hk2B hm1 hRAuthA hRAuthB
      hAuthAa0 hAuthAa1 hAuthAa2 hAuthAa3 hAuthBa0 hAuthBa1 hAuthBa2 hAuthBa3,
   dualWcVerify61Routine_rejects_tamper stTampA stTampB k1A k2A k1B k2B msg1 msg2
      hk1A_lt hk1A_pos hk2A hk1B_lt hk1B_pos hk2B hm1 hm2 hne hRTampA hRTampB
      hTampAa0 hTampAa1 hTampAa2 hTampAa3 hTampBa0 hTampBa1 hTampBa2 hTampBa3⟩

/-- Full bare-metal RV64GC execution uniqueness for single-block 244-bit dual-`P61` MAC:
    lifts `dualWcMac61_universal_unique_key` directly to `Stage3State` execution of
    `wcMac61Routine` across lanes A and B (`1 / P61^2 < 1.881 × 10^-37`). -/
theorem dualWcMac61Routine_exec_and_unique_key (m1 m2 : Fin P61) (t1 t2 : DualMac61Tag) (hne : m1 ≠ m2) :
    ∃ k : DualMac61Key,
      (∀ st1A st1B st2A st2B : Stage3State,
        MModeRomExecReady st1A wcMac61Routine →
        MModeRomExecReady st1B wcMac61Routine →
        MModeRomExecReady st2A wcMac61Routine →
        MModeRomExecReady st2B wcMac61Routine →
        readReg3 st1A 10#5 = BitVec.ofNat 64 k.1.1.val →
        readReg3 st1A 11#5 = BitVec.ofNat 64 m1.val →
        readReg3 st1A 12#5 = BitVec.ofNat 64 k.1.2.val →
        readReg3 st1B 10#5 = BitVec.ofNat 64 k.2.1.val →
        readReg3 st1B 11#5 = BitVec.ofNat 64 m1.val →
        readReg3 st1B 12#5 = BitVec.ofNat 64 k.2.2.val →
        readReg3 st2A 10#5 = BitVec.ofNat 64 k.1.1.val →
        readReg3 st2A 11#5 = BitVec.ofNat 64 m2.val →
        readReg3 st2A 12#5 = BitVec.ofNat 64 k.1.2.val →
        readReg3 st2B 10#5 = BitVec.ofNat 64 k.2.1.val →
        readReg3 st2B 11#5 = BitVec.ofNat 64 m2.val →
        readReg3 st2B 12#5 = BitVec.ofNat 64 k.2.2.val →
        readReg3 (runStage3 wcMac61Routine.length st1A) 10#5 = BitVec.ofNat 64 t1.1.val ∧
        readReg3 (runStage3 wcMac61Routine.length st1B) 10#5 = BitVec.ofNat 64 t1.2.val ∧
        readReg3 (runStage3 wcMac61Routine.length st2A) 10#5 = BitVec.ofNat 64 t2.1.val ∧
        readReg3 (runStage3 wcMac61Routine.length st2B) 10#5 = BitVec.ofNat 64 t2.2.val) ∧
      ∀ k' : DualMac61Key,
        (∀ st1A st1B st2A st2B : Stage3State,
          MModeRomExecReady st1A wcMac61Routine →
          MModeRomExecReady st1B wcMac61Routine →
          MModeRomExecReady st2A wcMac61Routine →
          MModeRomExecReady st2B wcMac61Routine →
          readReg3 st1A 10#5 = BitVec.ofNat 64 k'.1.1.val →
          readReg3 st1A 11#5 = BitVec.ofNat 64 m1.val →
          readReg3 st1A 12#5 = BitVec.ofNat 64 k'.1.2.val →
          readReg3 st1B 10#5 = BitVec.ofNat 64 k'.2.1.val →
          readReg3 st1B 11#5 = BitVec.ofNat 64 m1.val →
          readReg3 st1B 12#5 = BitVec.ofNat 64 k'.2.2.val →
          readReg3 st2A 10#5 = BitVec.ofNat 64 k'.1.1.val →
          readReg3 st2A 11#5 = BitVec.ofNat 64 m2.val →
          readReg3 st2A 12#5 = BitVec.ofNat 64 k'.1.2.val →
          readReg3 st2B 10#5 = BitVec.ofNat 64 k'.2.1.val →
          readReg3 st2B 11#5 = BitVec.ofNat 64 m2.val →
          readReg3 st2B 12#5 = BitVec.ofNat 64 k'.2.2.val →
          readReg3 (runStage3 wcMac61Routine.length st1A) 10#5 = BitVec.ofNat 64 t1.1.val ∧
          readReg3 (runStage3 wcMac61Routine.length st1B) 10#5 = BitVec.ofNat 64 t1.2.val ∧
          readReg3 (runStage3 wcMac61Routine.length st2A) 10#5 = BitVec.ofNat 64 t2.1.val ∧
          readReg3 (runStage3 wcMac61Routine.length st2B) 10#5 = BitVec.ofNat 64 t2.2.val) →
        k' = k := by
  rcases wcMac61Routine_universal_unique_key m1 m2 t1.1 t2.1 hne with ⟨kA, hAexec, hAuniq⟩
  rcases wcMac61Routine_universal_unique_key m1 m2 t1.2 t2.2 hne with ⟨kB, hBexec, hBuniq⟩
  refine ⟨(kA, kB), ?_, ?_⟩
  · intro st1A st1B st2A st2B hR1A hR1B hR2A hR2B h1Aa0 h1Aa1 h1Aa2 h1Ba0 h1Ba1 h1Ba2 h2Aa0 h2Aa1 h2Aa2 h2Ba0 h2Ba1 h2Ba2
    have ⟨r1A, r2A⟩ := hAexec st1A st2A hR1A hR2A h1Aa0 h1Aa1 h1Aa2 h2Aa0 h2Aa1 h2Aa2
    have ⟨r1B, r2B⟩ := hBexec st1B st2B hR1B hR2B h1Ba0 h1Ba1 h1Ba2 h2Ba0 h2Ba1 h2Ba2
    exact ⟨r1A, r1B, r2A, r2B⟩
  · rintro ⟨kA', kB'⟩ hall
    let baseSt := mkStage3State wcMac61Routine [] []
    have hRb : MModeRomExecReady baseSt wcMac61Routine :=
      mmodeRomExecReady_mkStage3State wcMac61Routine [] [] (by decide)
    have hkA : kA' = kA := by
      apply hAuniq kA'
      intro st1A st2A hR1A hR2A h1Aa0 h1Aa1 h1Aa2 h2Aa0 h2Aa1 h2Aa2
      let st1B : Stage3State :=
        { baseSt with regs := fun r =>
            if r == 10#5 then BitVec.ofNat 64 kB'.1.val
            else if r == 11#5 then BitVec.ofNat 64 m1.val
            else if r == 12#5 then BitVec.ofNat 64 kB'.2.val
            else 0#64 }
      let st2B : Stage3State :=
        { baseSt with regs := fun r =>
            if r == 10#5 then BitVec.ofNat 64 kB'.1.val
            else if r == 11#5 then BitVec.ofNat 64 m2.val
            else if r == 12#5 then BitVec.ofNat 64 kB'.2.val
            else 0#64 }
      have ⟨r1A, _, r2A, _⟩ := hall st1A st1B st2A st2B hR1A hRb hR2A hRb
        h1Aa0 h1Aa1 h1Aa2 rfl rfl rfl h2Aa0 h2Aa1 h2Aa2 rfl rfl rfl
      exact ⟨r1A, r2A⟩
    have hkB : kB' = kB := by
      apply hBuniq kB'
      intro st1B st2B hR1B hR2B h1Ba0 h1Ba1 h1Ba2 h2Ba0 h2Ba1 h2Ba2
      let st1A : Stage3State :=
        { baseSt with regs := fun r =>
            if r == 10#5 then BitVec.ofNat 64 kA'.1.val
            else if r == 11#5 then BitVec.ofNat 64 m1.val
            else if r == 12#5 then BitVec.ofNat 64 kA'.2.val
            else 0#64 }
      let st2A : Stage3State :=
        { baseSt with regs := fun r =>
            if r == 10#5 then BitVec.ofNat 64 kA'.1.val
            else if r == 11#5 then BitVec.ofNat 64 m2.val
            else if r == 12#5 then BitVec.ofNat 64 kA'.2.val
            else 0#64 }
      have ⟨_, r1B, _, r2B⟩ := hall st1A st1B st2A st2B hRb hR1B hRb hR2B
        rfl rfl rfl h1Ba0 h1Ba1 h1Ba2 rfl rfl rfl h2Ba0 h2Ba1 h2Ba2
      exact ⟨r1B, r2B⟩
    exact Prod.ext hkA hkB

end PhysProofOS.P61Rv64Mac
