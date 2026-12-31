/-
Closed-loop safety of a bit-exact standalone copy of the shipped 4 -> 8 -> 1 Q4.11 CartPole
integer controller (with Euclidean floor rounding and ±4 output clamp) on the idealised
damped nonlinear discrete-time CartPole ZOH model (`h = 1/32 s`, semi-implicit Euler with
Q20-quantized constants, cubic sin, quadratic cos, constant upright inertia denominator, and
linear viscous damping), proved via `Lifted.safe_of_check` with zero Mathlib (`import Init`).

Model limits (explicit): idealised discrete-time ZOH plant using cubic sin, quadratic cos,
constant upright inertia denominator, and linear viscous damping; ideal Q20 quantized sensors
(|x_j * 2^-20 - s_j| <= 2^-20); ideal motor; exact discrete time steps (h = 1/32 s); no
inter-sample motion, delays, dry/unmodelled friction, rail stops, or unmodelled external forces.

Provenance: copied verbatim (zero logic changes) from `physproof-forge`
`forge/cic0/lean/CartPoleClosedLoop.lean` at commit `e220d4b`.
-/
import Init

namespace Lifted

structure CSemi : Type 1 where
  car : Type
  zero : car
  one : car
  add : car → car → car
  mul : car → car → car
  ofNat : Nat → car
  add_assoc : ∀ (a b c : car), add (add a b) c = add a (add b c)
  add_comm : ∀ (a b : car), add a b = add b a
  zero_add : ∀ (a : car), add zero a = a
  mul_assoc : ∀ (a b c : car), mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ (a b : car), mul a b = mul b a
  one_mul : ∀ (a : car), mul one a = a
  mul_add : ∀ (a b c : car), mul a (add b c) = add (mul a b) (mul a c)
  mul_zero : ∀ (a : car), mul a zero = zero
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ (n : Nat), ofNat (Nat.succ n) = add (ofNat n) one

structure OrdRing : Type 1 where
  toCSemi : CSemi
  neg : toCSemi.car → toCSemi.car
  half : toCSemi.car
  le : toCSemi.car → toCSemi.car → Prop
  relu : toCSemi.car → toCSemi.car
  add_neg : ∀ (a : toCSemi.car), toCSemi.add a (neg a) = toCSemi.zero
  half_add : toCSemi.add half half = toCSemi.one
  le_refl : ∀ (a : toCSemi.car), le a a
  le_trans : ∀ (a b c : toCSemi.car), le a b → le b c → le a c
  add_le_add : ∀ (a b c : toCSemi.car), le a b → le (toCSemi.add a c) (toCSemi.add b c)
  mul_nonneg : ∀ (a b : toCSemi.car), le toCSemi.zero a → le toCSemi.zero b → le toCSemi.zero (toCSemi.mul a b)
  sq_nonneg : ∀ (a : toCSemi.car), le toCSemi.zero (toCSemi.mul a a)
  relu_nonneg : ∀ (a : toCSemi.car), le toCSemi.zero (relu a)
  le_relu : ∀ (a : toCSemi.car), le a (relu a)
  relu_or : ∀ (a : toCSemi.car), relu a = toCSemi.zero ∨ relu a = a

def rpow (R : OrdRing) (x : R.toCSemi.car) : Nat → R.toCSemi.car
  | 0 => R.toCSemi.one
  | k + 1 => R.toCSemi.mul (rpow R x k) x

/-! ### Semiring and ordered-ring algebra helpers -/

@[reducible] private def natSemi : CSemi where
  car := Nat
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  ofNat n := n
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  one_mul := Nat.one_mul
  mul_add := Nat.mul_add
  mul_zero := Nat.mul_zero
  ofNat_zero := rfl
  ofNat_succ _ := rfl

theorem add_zero (S : CSemi) (a : S.car) : S.add a S.zero = a :=
  (S.add_comm a S.zero).trans (S.zero_add a)

theorem mul_one (S : CSemi) (a : S.car) : S.mul a S.one = a :=
  (S.mul_comm a S.one).trans (S.one_mul a)

theorem zero_mul (S : CSemi) (a : S.car) : S.mul S.zero a = S.zero :=
  (S.mul_comm S.zero a).trans (S.mul_zero a)

theorem add_mul (S : CSemi) (a b c : S.car) : S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm (S.add a b) c, S.mul_add, S.mul_comm c a, S.mul_comm c b]

theorem add_left_comm (S : CSemi) (a b c : S.car) : S.add a (S.add b c) = S.add b (S.add a c) := by
  rw [← S.add_assoc, S.add_comm a b, S.add_assoc]

theorem add_right_comm (S : CSemi) (a b c : S.car) : S.add (S.add a b) c = S.add (S.add a c) b := by
  rw [S.add_assoc, S.add_comm b c, ← S.add_assoc]

theorem mul_left_comm (S : CSemi) (a b c : S.car) : S.mul a (S.mul b c) = S.mul b (S.mul a c) := by
  rw [← S.mul_assoc, S.mul_comm a b, S.mul_assoc]

theorem mul_right_comm (S : CSemi) (a b c : S.car) : S.mul (S.mul a b) c = S.mul (S.mul a c) b := by
  rw [S.mul_assoc, S.mul_comm b c, ← S.mul_assoc]

theorem add_add_add_comm (S : CSemi) (a b c d : S.car) :
    S.add (S.add a b) (S.add c d) = S.add (S.add a c) (S.add b d) := by
  rw [S.add_assoc, add_left_comm S b c d, ← S.add_assoc]

theorem ofNat_one (S : CSemi) : S.ofNat 1 = S.one := by
  rw [S.ofNat_succ 0, S.ofNat_zero, S.zero_add]

theorem ofNat_two (S : CSemi) : S.ofNat 2 = S.add S.one S.one := by
  rw [S.ofNat_succ 1, ofNat_one S]

theorem ofNat_add (S : CSemi) (m n : Nat) : S.ofNat (m + n) = S.add (S.ofNat m) (S.ofNat n) := by
  induction n with
  | zero => rw [Nat.add_zero, S.ofNat_zero, add_zero S]
  | succ k ih => rw [Nat.add_succ, S.ofNat_succ, S.ofNat_succ, ih, S.add_assoc]

theorem ofNat_mul (S : CSemi) (m n : Nat) : S.ofNat (m * n) = S.mul (S.ofNat m) (S.ofNat n) := by
  induction n with
  | zero => rw [Nat.mul_zero, S.ofNat_zero, S.mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add S, S.ofNat_succ, S.mul_add, mul_one S, ih]

def rsub (R : OrdRing) (a b : R.toCSemi.car) : R.toCSemi.car := R.toCSemi.add a (R.neg b)

theorem neg_add (R : OrdRing) (a : R.toCSemi.car) : R.toCSemi.add (R.neg a) a = R.toCSemi.zero :=
  (R.toCSemi.add_comm (R.neg a) a).trans (R.add_neg a)

theorem neg_unique (R : OrdRing) {a b : R.toCSemi.car} (h : R.toCSemi.add a b = R.toCSemi.zero) : R.neg a = b := by
  have h1 : R.neg a = R.toCSemi.add (R.neg a) R.toCSemi.zero := (add_zero R.toCSemi (R.neg a)).symm
  rw [h1, ← h, ← R.toCSemi.add_assoc, neg_add R, R.toCSemi.zero_add]

theorem neg_zero (R : OrdRing) : R.neg R.toCSemi.zero = R.toCSemi.zero :=
  neg_unique R (R.toCSemi.zero_add R.toCSemi.zero)

theorem neg_neg (R : OrdRing) (a : R.toCSemi.car) : R.neg (R.neg a) = a :=
  neg_unique R (neg_add R a)

theorem neg_add_dist (R : OrdRing) (a b : R.toCSemi.car) :
    R.neg (R.toCSemi.add a b) = R.toCSemi.add (R.neg a) (R.neg b) := by
  apply neg_unique R
  rw [add_add_add_comm R.toCSemi, R.add_neg, R.add_neg, R.toCSemi.zero_add]

theorem neg_mul (R : OrdRing) (a b : R.toCSemi.car) : R.toCSemi.mul (R.neg a) b = R.neg (R.toCSemi.mul a b) := by
  symm; apply neg_unique R
  rw [← add_mul R.toCSemi, R.add_neg, zero_mul R.toCSemi]

theorem mul_neg (R : OrdRing) (a b : R.toCSemi.car) : R.toCSemi.mul a (R.neg b) = R.neg (R.toCSemi.mul a b) := by
  rw [R.toCSemi.mul_comm a (R.neg b), neg_mul R, R.toCSemi.mul_comm]

theorem neg_mul_neg (R : OrdRing) (a b : R.toCSemi.car) :
    R.toCSemi.mul (R.neg a) (R.neg b) = R.toCSemi.mul a b := by
  rw [neg_mul R, mul_neg R, neg_neg R]

theorem mul_rsub (R : OrdRing) (a b c : R.toCSemi.car) :
    R.toCSemi.mul a (rsub R b c) = rsub R (R.toCSemi.mul a b) (R.toCSemi.mul a c) := by
  unfold rsub; rw [R.toCSemi.mul_add, mul_neg R]

theorem rsub_mul (R : OrdRing) (a b c : R.toCSemi.car) :
    R.toCSemi.mul (rsub R a b) c = rsub R (R.toCSemi.mul a c) (R.toCSemi.mul b c) := by
  unfold rsub; rw [add_mul R.toCSemi, neg_mul R]

theorem rsub_self (R : OrdRing) (a : R.toCSemi.car) : rsub R a a = R.toCSemi.zero := R.add_neg a

theorem rsub_zero (R : OrdRing) (a : R.toCSemi.car) : rsub R a R.toCSemi.zero = a := by
  unfold rsub; rw [neg_zero R, add_zero R.toCSemi]

theorem rsub_add_cancel (R : OrdRing) (a b : R.toCSemi.car) : R.toCSemi.add (rsub R a b) b = a := by
  unfold rsub; rw [R.toCSemi.add_assoc, neg_add R, add_zero R.toCSemi]

theorem add_rsub_cancel (R : OrdRing) (a b : R.toCSemi.car) : rsub R (R.toCSemi.add a b) b = a := by
  unfold rsub; rw [R.toCSemi.add_assoc, R.add_neg, add_zero R.toCSemi]

theorem rsub_add_rsub (R : OrdRing) (a b c d : R.toCSemi.car) :
    R.toCSemi.add (rsub R a b) (rsub R c d) = rsub R (R.toCSemi.add a c) (R.toCSemi.add b d) := by
  unfold rsub; rw [add_add_add_comm R.toCSemi, neg_add_dist R]

theorem le_of_sub (R : OrdRing) {a b : R.toCSemi.car} (h : R.le R.toCSemi.zero (rsub R b a)) : R.le a b := by
  have g := R.add_le_add R.toCSemi.zero (rsub R b a) a h
  rw [R.toCSemi.zero_add, rsub_add_cancel R] at g
  exact g

theorem sub_nonneg (R : OrdRing) {a b : R.toCSemi.car} (h : R.le a b) : R.le R.toCSemi.zero (rsub R b a) := by
  have g := R.add_le_add a b (R.neg a) h
  rw [R.add_neg] at g
  exact g

theorem nn_add (R : OrdRing) {a b : R.toCSemi.car} (ha : R.le R.toCSemi.zero a) (hb : R.le R.toCSemi.zero b) :
    R.le R.toCSemi.zero (R.toCSemi.add a b) := by
  have g := R.add_le_add R.toCSemi.zero a b ha
  rw [R.toCSemi.zero_add] at g
  exact R.le_trans R.toCSemi.zero b (R.toCSemi.add a b) hb g

theorem nn_one (R : OrdRing) : R.le R.toCSemi.zero R.toCSemi.one := by
  have h := R.sq_nonneg R.toCSemi.one
  rw [R.toCSemi.one_mul] at h
  exact h

theorem nn_half (R : OrdRing) : R.le R.toCSemi.zero R.half := by
  have h1 : R.half = R.toCSemi.add (R.toCSemi.mul R.half R.half) (R.toCSemi.mul R.half R.half) := by
    calc R.half = R.toCSemi.mul R.toCSemi.one R.half := (R.toCSemi.one_mul R.half).symm
    _ = R.toCSemi.mul (R.toCSemi.add R.half R.half) R.half := by rw [R.half_add]
    _ = R.toCSemi.add (R.toCSemi.mul R.half R.half) (R.toCSemi.mul R.half R.half) := add_mul R.toCSemi _ _ _
  rw [h1]
  exact nn_add R (R.sq_nonneg R.half) (R.sq_nonneg R.half)

theorem nn_ofNat (R : OrdRing) (n : Nat) : R.le R.toCSemi.zero (R.toCSemi.ofNat n) := by
  induction n with
  | zero => rw [R.toCSemi.ofNat_zero]; exact R.le_refl _
  | succ k ih => rw [R.toCSemi.ofNat_succ]; exact nn_add R ih (nn_one R)

theorem nn_rpow (R : OrdRing) {x : R.toCSemi.car} (hx : R.le R.toCSemi.zero x) (k : Nat) :
    R.le R.toCSemi.zero (rpow R x k) := by
  induction k with
  | zero => exact nn_one R
  | succ j ih => exact R.mul_nonneg _ _ ih hx

theorem pow_half (R : OrdRing) (k : Nat) :
    R.toCSemi.mul (R.toCSemi.ofNat (2 ^ k)) (rpow R R.half k) = R.toCSemi.one := by
  induction k with
  | zero =>
    change R.toCSemi.mul (R.toCSemi.ofNat 1) R.toCSemi.one = R.toCSemi.one
    rw [ofNat_one R.toCSemi, R.toCSemi.one_mul]
  | succ j ih =>
    change R.toCSemi.mul (R.toCSemi.ofNat (2 ^ j * 2)) (R.toCSemi.mul (rpow R R.half j) R.half) = R.toCSemi.one
    rw [ofNat_mul R.toCSemi, ofNat_two R.toCSemi]
    calc R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ j)) (R.toCSemi.add R.toCSemi.one R.toCSemi.one))
            (R.toCSemi.mul (rpow R R.half j) R.half)
        = R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ j)) (rpow R R.half j))
            (R.toCSemi.mul (R.toCSemi.add R.toCSemi.one R.toCSemi.one) R.half) := by
          rw [R.toCSemi.mul_assoc, mul_left_comm R.toCSemi (R.toCSemi.add R.toCSemi.one R.toCSemi.one) (rpow R R.half j) R.half, ← R.toCSemi.mul_assoc]
      _ = R.toCSemi.mul R.toCSemi.one (R.toCSemi.add R.half R.half) := by
          rw [ih, add_mul R.toCSemi, R.toCSemi.one_mul, R.toCSemi.one_mul, R.toCSemi.one_mul]
      _ = R.toCSemi.one := by rw [R.half_add, R.toCSemi.one_mul]

theorem unscale (R : OrdRing) (k : Nat) {x : R.toCSemi.car}
    (h : R.le R.toCSemi.zero (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ k)) x)) :
    R.le R.toCSemi.zero x := by
  have hm := R.mul_nonneg _ _ h (nn_rpow R (nn_half R) k)
  have heq : R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ k)) x) (rpow R R.half k) = x := by
    rw [mul_right_comm R.toCSemi, pow_half R k, R.toCSemi.one_mul]
  rw [heq] at hm
  exact hm

theorem undouble (R : OrdRing) {x : R.toCSemi.car} (h : R.le R.toCSemi.zero (R.toCSemi.add x x)) :
    R.le R.toCSemi.zero x := by
  have hm := R.mul_nonneg _ _ (nn_half R) h
  have heq : R.toCSemi.mul R.half (R.toCSemi.add x x) = x := by
    rw [R.toCSemi.mul_add, ← add_mul R.toCSemi, R.half_add, R.toCSemi.one_mul]
  rw [heq] at hm
  exact hm

theorem ofNat_le (R : OrdRing) {a b : Nat} (h : a ≤ b) : R.le (R.toCSemi.ofNat a) (R.toCSemi.ofNat b) := by
  have hk : a + (b - a) = b := Nat.add_sub_of_le h
  rw [← hk, ofNat_add R.toCSemi]
  apply le_of_sub R
  rw [R.toCSemi.add_comm, add_rsub_cancel R]
  exact nn_ofNat R (b - a)

/-! ### Lifted circuit syntax & semantics (exact mirror of `forge/cic0/theory/system.cic0`) -/

inductive Row : Type
  | nil : Row
  | cons (i p n : Nat) (t : Row) : Row

def lin (R : OrdRing) : Row → (Nat → R.toCSemi.car) → R.toCSemi.car
  | .nil, _ => R.toCSemi.zero
  | .cons i p n t, z =>
      R.toCSemi.add (R.toCSemi.mul (rsub R (R.toCSemi.ofNat p) (R.toCSemi.ofNat n)) (z i)) (lin R t z)

inductive Rows : Type
  | nil : Rows
  | cons (a : Row) (t : Rows) : Rows

def nth : Rows → Nat → Row
  | .nil, _ => .nil
  | .cons a _, 0 => a
  | .cons _ t, j + 1 => nth t j

inductive Op : Type
  | relu (a : Row) : Op
  | mul (a b : Row) : Op
  | inp (lp ln hp hn : Nat) : Op

inductive Ops : Type
  | nil : Ops
  | cons (o : Op) (t : Ops) : Ops

def opval (R : OrdRing) (d : R.toCSemi.car) (o : Op) (z : Nat → R.toCSemi.car) (w : R.toCSemi.car) :
    R.toCSemi.car :=
  match o with
  | .relu a => R.relu (R.toCSemi.mul d (lin R a z))
  | .mul a b => R.toCSemi.mul (R.toCSemi.mul d (lin R a z)) (R.toCSemi.mul d (lin R b z))
  | .inp _ _ _ _ => w

def upd (R : OrdRing) (z : Nat → R.toCSemi.car) (r : Nat) (v : R.toCSemi.car) : Nat → R.toCSemi.car :=
  fun i => if Nat.beq i r then v else z i

def run (R : OrdRing) (d : R.toCSemi.car) :
    Ops → (Nat → R.toCSemi.car) → Nat → (Nat → R.toCSemi.car) → Nat → R.toCSemi.car
  | .nil, z, _, _ => z
  | .cons o t, z, r, w => run R d t (upd R z r (opval R d o z (w r))) (r + 1) w

def opAdm (R : OrdRing) (d : R.toCSemi.car) (o : Op) (v : R.toCSemi.car) : Prop :=
  match o with
  | .relu _ => True
  | .mul _ _ => True
  | .inp lp ln hp hn =>
      R.le (R.toCSemi.mul (rsub R (R.toCSemi.ofNat lp) (R.toCSemi.ofNat ln)) d) v ∧
      R.le v (R.toCSemi.mul (rsub R (R.toCSemi.ofNat hp) (R.toCSemi.ofNat hn)) d)

def adm (R : OrdRing) (d : R.toCSemi.car) : Ops → Nat → (Nat → R.toCSemi.car) → Prop
  | .nil, _, _ => True
  | .cons o t, r, w => opAdm R d o (w r) ∧ adm R d t (r + 1) w

def quad (R : OrdRing) (g : Nat → R.toCSemi.car) : Rows → Nat → R.toCSemi.car
  | .nil, _ => R.toCSemi.zero
  | .cons a t, i => R.toCSemi.add (R.toCSemi.mul (g i) (lin R a g)) (quad R g t (i + 1))

structure Sys : Type where
  n : Nat
  e : Nat
  ops : Ops
  next : Rows
  P : Rows
  c : Nat
  eps : Nat
  rn : Nat
  m : Nat
  safe : Rows

def scale (S : Sys) (R : OrdRing) : R.toCSemi.car := rpow R R.half S.e

def env (S : Sys) (R : OrdRing) (s : Nat → R.toCSemi.car) (w : Nat → R.toCSemi.car) :
    Nat → R.toCSemi.car :=
  run R (scale S R) S.ops (upd R s S.n R.toCSemi.one) (S.n + 1) w

def step (S : Sys) (R : OrdRing) (s : Nat → R.toCSemi.car) (w : Nat → R.toCSemi.car) :
    Nat → R.toCSemi.car :=
  fun i => R.toCSemi.mul (scale S R) (lin R (nth S.next i) (env S R s w))

def traj (S : Sys) (R : OrdRing) (s : Nat → R.toCSemi.car) (W : Nat → Nat → R.toCSemi.car) :
    Nat → Nat → R.toCSemi.car
  | 0 => s
  | k + 1 => step S R (traj S R s W k) (W k)

def energy (S : Sys) (R : OrdRing) (s : Nat → R.toCSemi.car) : R.toCSemi.car := quad R s S.P 0

def rate (S : Sys) (R : OrdRing) : R.toCSemi.car :=
  R.toCSemi.mul (R.toCSemi.ofNat S.rn) (rpow R R.half S.m)

def Claim (S : Sys) : Prop :=
  ∀ (R : OrdRing) (s : Nat → R.toCSemi.car) (W : Nat → Nat → R.toCSemi.car),
    (∀ (k : Nat), adm R (scale S R) S.ops (S.n + 1) (W k)) →
    R.le (energy S R s) (R.toCSemi.ofNat S.c) →
    ∀ (k : Nat),
      R.le (energy S R (traj S R s W k)) (R.toCSemi.ofNat S.c) ∧
      R.le (energy S R (traj S R s W k))
        (R.toCSemi.add (R.toCSemi.ofNat S.eps)
          (R.toCSemi.mul (rpow R (rate S R) k) (rsub R (energy S R s) (R.toCSemi.ofNat S.eps)))) ∧
      (∀ (i : Nat), R.le R.toCSemi.zero (lin R (nth S.safe i) (env S R (traj S R s W k) (W k))))

/-! ### Quadratic forms & packed-integer zero test (`forms.cic0`) -/

def rv (S : CSemi) : Row → (Nat → S.car) → Bool → S.car
  | .nil, _, _ => S.zero
  | .cons i p n t, u, s => S.add (S.mul (S.ofNat (if s then p else n)) (u i)) (rv S t u s)

theorem lin_rv (R : OrdRing) (a : Row) (z : Nat → R.toCSemi.car) :
    lin R a z = rsub R (rv R.toCSemi a z true) (rv R.toCSemi a z false) := by
  induction a with
  | nil => exact (rsub_self R R.toCSemi.zero).symm
  | cons i p n t ih =>
    change R.toCSemi.add (R.toCSemi.mul (rsub R (R.toCSemi.ofNat p) (R.toCSemi.ofNat n)) (z i)) (lin R t z)
      = rsub R (R.toCSemi.add (R.toCSemi.mul (R.toCSemi.ofNat p) (z i)) (rv R.toCSemi t z true))
               (R.toCSemi.add (R.toCSemi.mul (R.toCSemi.ofNat n) (z i)) (rv R.toCSemi t z false))
    rw [ih, rsub_mul R, rsub_add_rsub R]

inductive Form : Type
  | zero : Form
  | out (a b : Row) : Form
  | smul (p n : Nat) (q : Form) : Form
  | add (q r : Form) : Form

def fv (S : CSemi) : Form → (Nat → S.car) → (Nat → S.car) → Bool → S.car
  | .zero, _, _, _ => S.zero
  | .out a b, u, v, s =>
      if s then
        S.add (S.mul (rv S a u true) (rv S b v true)) (S.mul (rv S a u false) (rv S b v false))
      else
        S.add (S.mul (rv S a u false) (rv S b v true)) (S.mul (rv S a u true) (rv S b v false))
  | .smul p n q, u, v, s =>
      if s then
        S.add (S.mul (S.ofNat p) (fv S q u v true)) (S.mul (S.ofNat n) (fv S q u v false))
      else
        S.add (S.mul (S.ofNat p) (fv S q u v false)) (S.mul (S.ofNat n) (fv S q u v true))
  | .add q r, u, v, s => S.add (fv S q u v s) (fv S r u v s)

def sem (R : OrdRing) (q : Form) (z : Nat → R.toCSemi.car) : R.toCSemi.car :=
  rsub R (fv R.toCSemi q z z true) (fv R.toCSemi q z z false)

theorem sem_zero (R : OrdRing) (z : Nat → R.toCSemi.car) : sem R .zero z = R.toCSemi.zero :=
  rsub_self R R.toCSemi.zero

theorem sem_add (R : OrdRing) (q r : Form) (z : Nat → R.toCSemi.car) :
    sem R (.add q r) z = R.toCSemi.add (sem R q z) (sem R r z) :=
  (rsub_add_rsub R _ _ _ _).symm

theorem sem_out (R : OrdRing) (a b : Row) (z : Nat → R.toCSemi.car) :
    sem R (.out a b) z = R.toCSemi.mul (lin R a z) (lin R b z) := by
  rw [lin_rv R a z, lin_rv R b z]
  let ap := rv R.toCSemi a z true
  let an := rv R.toCSemi a z false
  let bp := rv R.toCSemi b z true
  let bn := rv R.toCSemi b z false
  change rsub R (R.toCSemi.add (R.toCSemi.mul ap bp) (R.toCSemi.mul an bn))
                (R.toCSemi.add (R.toCSemi.mul an bp) (R.toCSemi.mul ap bn))
       = R.toCSemi.mul (rsub R ap an) (rsub R bp bn)
  rw [rsub_mul R, mul_rsub R, mul_rsub R]
  unfold rsub
  rw [neg_add_dist R, neg_add_dist R, neg_neg R, add_add_add_comm R.toCSemi]
  rw [R.toCSemi.add_comm (R.neg (R.toCSemi.mul an bp)) (R.toCSemi.mul an bn)]
  rw [add_add_add_comm R.toCSemi (R.toCSemi.mul ap bp) (R.neg (R.toCSemi.mul ap bn)) (R.toCSemi.mul an bn) (R.neg (R.toCSemi.mul an bp))]
  rw [R.toCSemi.add_comm (R.neg (R.toCSemi.mul ap bn)) (R.neg (R.toCSemi.mul an bp))]
  rw [add_add_add_comm R.toCSemi]

theorem sem_smul (R : OrdRing) (p n : Nat) (q : Form) (z : Nat → R.toCSemi.car) :
    sem R (.smul p n q) z = R.toCSemi.mul (rsub R (R.toCSemi.ofNat p) (R.toCSemi.ofNat n)) (sem R q z) := by
  let qp := fv R.toCSemi q z z true
  let qn := fv R.toCSemi q z z false
  let P := R.toCSemi.ofNat p
  let N := R.toCSemi.ofNat n
  change rsub R (R.toCSemi.add (R.toCSemi.mul P qp) (R.toCSemi.mul N qn))
                (R.toCSemi.add (R.toCSemi.mul P qn) (R.toCSemi.mul N qp))
       = R.toCSemi.mul (rsub R P N) (rsub R qp qn)
  rw [rsub_mul R, mul_rsub R, mul_rsub R]
  unfold rsub
  rw [neg_add_dist R, neg_add_dist R, neg_neg R, add_add_add_comm R.toCSemi]
  rw [R.toCSemi.add_comm (R.neg (R.toCSemi.mul N qp)) (R.toCSemi.mul N qn)]

def rval : Row → Nat → Bool → Nat
  | .nil, _, _ => 0
  | .cons i p n t, x, s => (if s then p else n) * x ^ i + rval t x s

def fval : Form → Nat → Nat → Bool → Nat
  | .zero, _, _, _ => 0
  | .out a b, x, y, s =>
      if s then rval a x true * rval b y true + rval a x false * rval b y false
      else rval a x false * rval b y true + rval a x true * rval b y false
  | .smul p n q, x, y, s =>
      if s then p * fval q x y true + n * fval q x y false
      else p * fval q x y false + n * fval q x y true
  | .add q r, x, y, s => fval q x y s + fval r x y s

def pw (x : Nat) : Nat → Nat := fun i => x ^ i

theorem rval_eq (a : Row) (x : Nat) (s : Bool) : rval a x s = rv natSemi a (pw x) s := by
  induction a with
  | nil => rfl
  | cons i p n t ih => exact congrArg (fun k => (if s then p else n) * x ^ i + k) ih

private theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h; rfl

private theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h; rfl

private theorem nat_beq_refl : ∀ (r : Nat), Nat.beq r r = true
  | 0 => rfl
  | k + 1 => nat_beq_refl k

private theorem nat_beq_false_of_lt {i r : Nat} (h : i < r) : Nat.beq i r = false := by
  cases he : Nat.beq i r
  · rfl
  · exact False.elim (Nat.ne_of_lt h (Nat.eq_of_beq_eq_true he))

theorem fval_eq (q : Form) (x y : Nat) (s : Bool) : fval q x y s = fv natSemi q (pw x) (pw y) s := by
  induction q generalizing s with
  | zero => rfl
  | out a b =>
    cases s
    · change rval a x false * rval b y true + rval a x true * rval b y false =
             rv natSemi a (pw x) false * rv natSemi b (pw y) true + rv natSemi a (pw x) true * rv natSemi b (pw y) false
      rw [rval_eq, rval_eq, rval_eq, rval_eq]
    · change rval a x true * rval b y true + rval a x false * rval b y false =
             rv natSemi a (pw x) true * rv natSemi b (pw y) true + rv natSemi a (pw x) false * rv natSemi b (pw y) false
      rw [rval_eq, rval_eq, rval_eq, rval_eq]
  | smul p n q ih =>
    cases s
    · change p * fval q x y false + n * fval q x y true =
             p * fv natSemi q (pw x) (pw y) false + n * fv natSemi q (pw x) (pw y) true
      rw [ih false, ih true]
    · change p * fval q x y true + n * fval q x y false =
             p * fv natSemi q (pw x) (pw y) true + n * fv natSemi q (pw x) (pw y) false
      rw [ih true, ih false]
  | add q r iq ir =>
    change fval q x y s + fval r x y s = fv natSemi q (pw x) (pw y) s + fv natSemi r (pw x) (pw y) s
    rw [iq s, ir s]

private inductive Vec : Type
  | nil : Vec
  | cons (a : Nat) (t : Vec) : Vec

private def ev (S : CSemi) : Vec → (Nat → S.car) → Nat → S.car
  | .nil, _, _ => S.zero
  | .cons c t, u, k => S.add (S.mul (S.ofNat c) (u k)) (ev S t u (k + 1))

private def vadd : Vec → Vec → Vec
  | .nil, b => b
  | .cons x t, .nil => .cons x t
  | .cons x t, .cons y v => .cons (x + y) (vadd t v)

private theorem ev_vadd (S : CSemi) (u : Nat → S.car) (a : Vec) :
    ∀ (b : Vec) (k : Nat), ev S (vadd a b) u k = S.add (ev S a u k) (ev S b u k) := by
  induction a with
  | nil => intro b k; exact (S.zero_add _).symm
  | cons x t ih =>
    intro b k
    cases b with
    | nil => exact (add_zero S _).symm
    | cons y v =>
      change S.add (S.mul (S.ofNat (x + y)) (u k)) (ev S (vadd t v) u (k + 1)) = _
      rw [ofNat_add S, add_mul S, ih v (k + 1), add_add_add_comm S]; rfl

private def vunit : Nat → Nat → Vec
  | 0, c => .cons c .nil
  | j + 1, c => .cons 0 (vunit j c)

private theorem ev_vunit (S : CSemi) (u : Nat → S.car) (c i : Nat) :
    ∀ (k : Nat), ev S (vunit i c) u k = S.mul (S.ofNat c) (u (i + k)) := by
  induction i with
  | zero => intro k; change S.add (S.mul (S.ofNat c) (u k)) S.zero = _; rw [add_zero S, Nat.zero_add]
  | succ j ih =>
    intro k
    change S.add (S.mul (S.ofNat 0) (u k)) (ev S (vunit j c) u (k + 1)) = _
    rw [S.ofNat_zero, zero_mul S, S.zero_add, ih (k + 1), Nat.succ_add, Nat.add_succ]

private def vscale (c : Nat) : Vec → Vec
  | .nil => .nil
  | .cons x t => .cons (c * x) (vscale c t)

private theorem ev_vscale (S : CSemi) (u : Nat → S.car) (c : Nat) (a : Vec) :
    ∀ (k : Nat), ev S (vscale c a) u k = S.mul (S.ofNat c) (ev S a u k) := by
  induction a with
  | nil => intro k; exact (S.mul_zero _).symm
  | cons x t ih =>
    intro k
    change S.add (S.mul (S.ofNat (c * x)) (u k)) (ev S (vscale c t) u (k + 1)) = _
    rw [ofNat_mul S, S.mul_assoc, ih (k + 1), ← S.mul_add]; rfl

private inductive Mat : Type
  | nil : Mat
  | cons (a : Vec) (t : Mat) : Mat

private def ev2 (S : CSemi) : Mat → (Nat → S.car) → (Nat → S.car) → Nat → S.car
  | .nil, _, _, _ => S.zero
  | .cons a t, u, v, k => S.add (S.mul (ev S a u 0) (v k)) (ev2 S t u v (k + 1))

private def madd : Mat → Mat → Mat
  | .nil, N => N
  | .cons a t, .nil => .cons a t
  | .cons a t, .cons b w => .cons (vadd a b) (madd t w)

private theorem ev2_madd (S : CSemi) (u v : Nat → S.car) (M : Mat) :
    ∀ (N : Mat) (k : Nat), ev2 S (madd M N) u v k = S.add (ev2 S M u v k) (ev2 S N u v k) := by
  induction M with
  | nil => intro N k; exact (S.zero_add _).symm
  | cons a t ih =>
    intro N k
    cases N with
    | nil => exact (add_zero S _).symm
    | cons b w =>
      change S.add (S.mul (ev S (vadd a b) u 0) (v k)) (ev2 S (madd t w) u v (k + 1)) = _
      rw [ev_vadd S, add_mul S, ih w (k + 1), add_add_add_comm S]; rfl

private def munit : Nat → Vec → Mat
  | 0, a => .cons a .nil
  | j + 1, a => .cons .nil (munit j a)

private theorem ev2_munit (S : CSemi) (u v : Nat → S.car) (a : Vec) (i : Nat) :
    ∀ (k : Nat), ev2 S (munit i a) u v k = S.mul (ev S a u 0) (v (i + k)) := by
  induction i with
  | zero => intro k; change S.add (S.mul (ev S a u 0) (v k)) S.zero = _; rw [add_zero S, Nat.zero_add]
  | succ j ih =>
    intro k
    change S.add (S.mul S.zero (v k)) (ev2 S (munit j a) u v (k + 1)) = _
    rw [zero_mul S, S.zero_add, ih (k + 1), Nat.succ_add, Nat.add_succ]

private def mscale (c : Nat) : Mat → Mat
  | .nil => .nil
  | .cons a t => .cons (vscale c a) (mscale c t)

private theorem ev2_mscale (S : CSemi) (u v : Nat → S.car) (c : Nat) (M : Mat) :
    ∀ (k : Nat), ev2 S (mscale c M) u v k = S.mul (S.ofNat c) (ev2 S M u v k) := by
  induction M with
  | nil => intro k; exact (S.mul_zero _).symm
  | cons a t ih =>
    intro k
    change S.add (S.mul (ev S (vscale c a) u 0) (v k)) (ev2 S (mscale c t) u v (k + 1)) = _
    rw [ev_vscale S, S.mul_assoc, ih (k + 1), ← S.mul_add]; rfl

private def rvec : Row → Bool → Vec
  | .nil, _ => .nil
  | .cons i p n t, s => vadd (vunit i (if s then p else n)) (rvec t s)

private theorem ev_rvec (S : CSemi) (u : Nat → S.car) (s : Bool) (a : Row) :
    ev S (rvec a s) u 0 = rv S a u s := by
  induction a with
  | nil => rfl
  | cons i p n t ih =>
    change ev S (vadd (vunit i (if s then p else n)) (rvec t s)) u 0 = _
    rw [ev_vadd S, ev_vunit S, Nat.add_zero, ih]; rfl

private def outm (a : Vec) : Row → Bool → Mat
  | .nil, _ => .nil
  | .cons j p n t, s => madd (munit j (vscale (if s then p else n) a)) (outm a t s)

private theorem ev2_outm (S : CSemi) (u v : Nat → S.car) (a : Vec) (s : Bool) (b : Row) :
    ev2 S (outm a b s) u v 0 = S.mul (ev S a u 0) (rv S b v s) := by
  induction b with
  | nil => exact (S.mul_zero _).symm
  | cons j p n t ih =>
    change ev2 S (madd (munit j (vscale (if s then p else n) a)) (outm a t s)) u v 0 = _
    rw [ev2_madd S, ev2_munit S, Nat.add_zero, ev_vscale S, ih]
    change S.add (S.mul (S.mul (S.ofNat (if s then p else n)) (ev S a u 0)) (v j))
                 (S.mul (ev S a u 0) (rv S t v s))
         = S.mul (ev S a u 0) (S.add (S.mul (S.ofNat (if s then p else n)) (v j)) (rv S t v s))
    rw [S.mul_add, mul_left_comm S (ev S a u 0), S.mul_assoc]

private def fmat : Form → Bool → Mat
  | .zero, _ => .nil
  | .out a b, s =>
      if s then madd (outm (rvec a true) b true) (outm (rvec a false) b false)
      else madd (outm (rvec a false) b true) (outm (rvec a true) b false)
  | .smul p n q, s =>
      if s then madd (mscale p (fmat q true)) (mscale n (fmat q false))
      else madd (mscale p (fmat q false)) (mscale n (fmat q true))
  | .add q r, s => madd (fmat q s) (fmat r s)

private theorem ev2_fmat (S : CSemi) (u v : Nat → S.car) (q : Form) (s : Bool) :
    ev2 S (fmat q s) u v 0 = fv S q u v s := by
  induction q generalizing s with
  | zero => rfl
  | out a b =>
    cases s
    · change ev2 S (madd (outm (rvec a false) b true) (outm (rvec a true) b false)) u v 0 =
             S.add (S.mul (rv S a u false) (rv S b v true)) (S.mul (rv S a u true) (rv S b v false))
      rw [ev2_madd, ev2_outm, ev2_outm, ev_rvec, ev_rvec]
    · change ev2 S (madd (outm (rvec a true) b true) (outm (rvec a false) b false)) u v 0 =
             S.add (S.mul (rv S a u true) (rv S b v true)) (S.mul (rv S a u false) (rv S b v false))
      rw [ev2_madd, ev2_outm, ev2_outm, ev_rvec, ev_rvec]
  | smul p n q ih =>
    cases s
    · change ev2 S (madd (mscale p (fmat q false)) (mscale n (fmat q true))) u v 0 =
             S.add (S.mul (S.ofNat p) (fv S q u v false)) (S.mul (S.ofNat n) (fv S q u v true))
      rw [ev2_madd, ev2_mscale, ev2_mscale, ih false, ih true]
    · change ev2 S (madd (mscale p (fmat q true)) (mscale n (fmat q false))) u v 0 =
             S.add (S.mul (S.ofNat p) (fv S q u v true)) (S.mul (S.ofNat n) (fv S q u v false))
      rw [ev2_madd, ev2_mscale, ev2_mscale, ih true, ih false]
  | add q r iq ir =>
    change ev2 S (madd (fmat q s) (fmat r s)) u v 0 = S.add (fv S q u v s) (fv S r u v s)
    rw [ev2_madd, iq s, ir s]

private theorem digit_unique (B a b x y : Nat) (ha : a < B) (hb : b < B)
    (h : a + B * x = b + B * y) : a = b ∧ x = y := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hx : (a + B * x) / B = x := by
    rw [Nat.add_mul_div_left a x hB, Nat.div_eq_of_lt ha, Nat.zero_add]
  have hy : (b + B * y) / B = y := by
    rw [Nat.add_mul_div_left b y hB, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hxy : x = y := hx.symm.trans ((congrArg (· / B) h).trans hy)
  rw [hxy] at h
  exact ⟨Nat.add_right_cancel h, hxy⟩

private def vhd : Vec → Nat
  | .nil => 0
  | .cons c _ => c

private def vtl : Vec → Vec
  | .nil => .nil
  | .cons _ t => t

private theorem ev_split (S : CSemi) (u : Nat → S.car) (a : Vec) (k : Nat) :
    ev S a u k = S.add (S.mul (S.ofNat (vhd a)) (u k)) (ev S (vtl a) u (k + 1)) := by
  cases a with
  | nil => change S.zero = S.add (S.mul (S.ofNat 0) (u k)) S.zero; rw [S.ofNat_zero, zero_mul S, S.zero_add]
  | cons _ _ => rfl

private theorem ev_shift (B : Nat) (a : Vec) :
    ∀ (k : Nat), ev natSemi a (pw B) (k + 1) = B * ev natSemi a (pw B) k := by
  induction a with
  | nil => intro k; exact (Nat.mul_zero B).symm
  | cons c t ih =>
    intro k
    change c * (B ^ k * B) + ev natSemi t (pw B) (k + 2) = B * (c * B ^ k + ev natSemi t (pw B) (k + 1))
    rw [ih (k + 1), Nat.mul_add, Nat.mul_comm B (c * B ^ k), Nat.mul_assoc]

private theorem ev_digits (B : Nat) (a : Vec) :
    ev natSemi a (pw B) 0 = vhd a + B * ev natSemi (vtl a) (pw B) 0 := by
  rw [ev_split natSemi (pw B) a 0, ev_shift B (vtl a) 0]
  change vhd a * 1 + B * ev natSemi (vtl a) (pw B) 0 = _
  rw [Nat.mul_one]

private def Agree (B : Nat) (a b : Vec) : Prop :=
  ev natSemi a (pw B) 0 = ev natSemi b (pw B) 0 →
  ev natSemi a (pw 1) 0 < B → ev natSemi b (pw 1) 0 < B →
  ∀ (S : CSemi) (u : Nat → S.car) (k : Nat), ev S a u k = ev S b u k

private theorem vbounds (a : Vec) (B : Nat) (h : ev natSemi a (pw 1) 0 < B) :
    vhd a < B ∧ ev natSemi (vtl a) (pw 1) 0 < B := by
  rw [ev_digits 1 a, Nat.one_mul] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h⟩

private theorem agree_step (B : Nat) (a b : Vec) (ih : Agree B (vtl a) (vtl b)) : Agree B a b := by
  intro h ha hb S u k
  have hba := vbounds a B ha
  have hbb := vbounds b B hb
  have hd : vhd a + B * ev natSemi (vtl a) (pw B) 0 = vhd b + B * ev natSemi (vtl b) (pw B) 0 :=
    (ev_digits B a).symm.trans (h.trans (ev_digits B b))
  have g := digit_unique B _ _ _ _ hba.1 hbb.1 hd
  rw [ev_split S u a k, ev_split S u b k, g.1, ih g.2 hba.2 hbb.2 S u (k + 1)]

private theorem agree (B : Nat) (a : Vec) : ∀ (b : Vec), Agree B a b := by
  induction a with
  | nil =>
    intro b
    induction b with
    | nil => intro _ _ _ _ _ _; rfl
    | cons c t ih => exact agree_step B .nil (.cons c t) ih
  | cons c t ih =>
    intro b
    exact agree_step B (.cons c t) b (ih (vtl b))

private def mhd : Mat → Vec
  | .nil => .nil
  | .cons a _ => a

private def mtl : Mat → Mat
  | .nil => .nil
  | .cons _ t => t

private theorem ev2_split (S : CSemi) (u v : Nat → S.car) (M : Mat) (k : Nat) :
    ev2 S M u v k = S.add (S.mul (ev S (mhd M) u 0) (v k)) (ev2 S (mtl M) u v (k + 1)) := by
  cases M with
  | nil => change S.zero = S.add (S.mul S.zero (v k)) S.zero; rw [zero_mul S, S.zero_add]
  | cons _ _ => rfl

private theorem ev2_shift (B C : Nat) (M : Mat) :
    ∀ (k : Nat), ev2 natSemi M (pw B) (pw C) (k + 1) = C * ev2 natSemi M (pw B) (pw C) k := by
  induction M with
  | nil => intro k; exact (Nat.mul_zero C).symm
  | cons a t ih =>
    intro k
    change ev natSemi a (pw B) 0 * (C ^ k * C) + ev2 natSemi t (pw B) (pw C) (k + 2)
      = C * (ev natSemi a (pw B) 0 * C ^ k + ev2 natSemi t (pw B) (pw C) (k + 1))
    rw [ih (k + 1), Nat.mul_add, Nat.mul_comm C (ev natSemi a (pw B) 0 * C ^ k), Nat.mul_assoc]

private theorem ev2_digits (B C : Nat) (M : Mat) :
    ev2 natSemi M (pw B) (pw C) 0 = ev natSemi (mhd M) (pw B) 0 + C * ev2 natSemi (mtl M) (pw B) (pw C) 0 := by
  rw [ev2_split natSemi (pw B) (pw C) M 0, ev2_shift B C (mtl M) 0]
  change ev natSemi (mhd M) (pw B) 0 * 1 + C * ev2 natSemi (mtl M) (pw B) (pw C) 0 = _
  rw [Nat.mul_one]

private def total (x : Nat) (M : Mat) (C : Nat) : Prop := ev2 natSemi M (pw x) (pw 1) 0 < C

private theorem mbounds (x : Nat) (M : Mat) (C : Nat) (h : total x M C) :
    ev natSemi (mhd M) (pw x) 0 < C ∧ total x (mtl M) C := by
  unfold total at h ⊢
  rw [ev2_digits x 1 M, Nat.one_mul] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h⟩

private def Agree2 (B C : Nat) (M N : Mat) : Prop :=
  ev2 natSemi M (pw B) (pw C) 0 = ev2 natSemi N (pw B) (pw C) 0 →
  total 1 M B → total 1 N B → total B M C → total B N C →
  ∀ (S : CSemi) (u v : Nat → S.car) (k : Nat), ev2 S M u v k = ev2 S N u v k

private theorem agree2_step (B C : Nat) (M N : Mat) (ih : Agree2 B C (mtl M) (mtl N)) :
    Agree2 B C M N := by
  intro h ha hb hc hd S u v k
  have hmc := mbounds B M C hc
  have hmd := mbounds B N C hd
  have hma := mbounds 1 M B ha
  have hmb := mbounds 1 N B hb
  have hd2 := (ev2_digits B C M).symm.trans (h.trans (ev2_digits B C N))
  have g := digit_unique C _ _ _ _ hmc.1 hmd.1 hd2
  rw [ev2_split S u v M k, ev2_split S u v N k,
      agree B (mhd M) (mhd N) g.1 hma.1 hmb.1 S u 0,
      ih g.2 hma.2 hmb.2 hmc.2 hmd.2 S u v (k + 1)]

private theorem agree2 (B C : Nat) (M : Mat) : ∀ (N : Mat), Agree2 B C M N := by
  induction M with
  | nil =>
    intro N
    induction N with
    | nil => intro _ _ _ _ _ _ _ _ _; rfl
    | cons c t ih => exact agree2_step B C .nil (.cons c t) ih
  | cons c t ih =>
    intro N
    exact agree2_step B C (.cons c t) N (ih (mtl N))

def isZero (q : Form) (B C : Nat) : Bool :=
  Nat.ble (fval q 1 1 true + 1) B &&
  Nat.ble (fval q 1 1 false + 1) B &&
  Nat.ble (fval q B 1 true + 1) C &&
  Nat.ble (fval q B 1 false + 1) C &&
  Nat.beq (fval q B C true) (fval q B C false)

private theorem fval_mat (q : Form) (x y : Nat) (s : Bool) :
    ev2 natSemi (fmat q s) (pw x) (pw y) 0 = fval q x y s :=
  (ev2_fmat natSemi (pw x) (pw y) q s).trans (fval_eq q x y s).symm

theorem isZero_sound (q : Form) (B C : Nat) (h : isZero q B C = true)
    (R : OrdRing) (z : Nat → R.toCSemi.car) : sem R q z = R.toCSemi.zero := by
  unfold isZero at h
  have h5 := band_r h
  have h4 := band_r (band_l h)
  have h3 := band_r (band_l (band_l h))
  have h2 := band_r (band_l (band_l (band_l h)))
  have h1 := band_l (band_l (band_l (band_l h)))
  have lt1 : total 1 (fmat q true) B := by unfold total; rw [fval_mat]; exact Nat.le_of_ble_eq_true h1
  have lt2 : total 1 (fmat q false) B := by unfold total; rw [fval_mat]; exact Nat.le_of_ble_eq_true h2
  have lt3 : total B (fmat q true) C := by unfold total; rw [fval_mat]; exact Nat.le_of_ble_eq_true h3
  have lt4 : total B (fmat q false) C := by unfold total; rw [fval_mat]; exact Nat.le_of_ble_eq_true h4
  have heq : ev2 natSemi (fmat q true) (pw B) (pw C) 0 = ev2 natSemi (fmat q false) (pw B) (pw C) 0 := by
    rw [fval_mat, fval_mat]; exact Nat.eq_of_beq_eq_true h5
  have e : fv R.toCSemi q z z true = fv R.toCSemi q z z false := by
    rw [← ev2_fmat R.toCSemi z z q true, ← ev2_fmat R.toCSemi z z q false]
    exact agree2 B C (fmat q true) (fmat q false) heq lt1 lt2 lt3 lt4 R.toCSemi z z 0
  unfold sem
  rw [e]
  exact rsub_self R _

/-! ### Checker and soundness (`checker.cic0` + `soundness.cic0`) -/

def unitRow (i : Nat) : Row := .cons i 1 0 .nil

theorem lin_unit (R : OrdRing) (i : Nat) (z : Nat → R.toCSemi.car) : lin R (unitRow i) z = z i := by
  change R.toCSemi.add (R.toCSemi.mul (rsub R (R.toCSemi.ofNat 1) (R.toCSemi.ofNat 0)) (z i)) R.toCSemi.zero = z i
  rw [ofNat_one R.toCSemi, R.toCSemi.ofNat_zero, rsub_zero R, R.toCSemi.one_mul, add_zero R.toCSemi]

def rscale (p n : Nat) : Row → Row
  | .nil => .nil
  | .cons i x y t => .cons i (p * x + n * y) (p * y + n * x) (rscale p n t)

theorem lin_rscale (R : OrdRing) (p n : Nat) (a : Row) (z : Nat → R.toCSemi.car) :
    lin R (rscale p n a) z = R.toCSemi.mul (rsub R (R.toCSemi.ofNat p) (R.toCSemi.ofNat n)) (lin R a z) := by
  induction a with
  | nil => exact (R.toCSemi.mul_zero _).symm
  | cons i x y t ih =>
    change R.toCSemi.add (R.toCSemi.mul (rsub R (R.toCSemi.ofNat (p * x + n * y)) (R.toCSemi.ofNat (p * y + n * x))) (z i))
                         (lin R (rscale p n t) z) = _
    rw [ih, ofNat_add R.toCSemi, ofNat_add R.toCSemi, ofNat_mul R.toCSemi, ofNat_mul R.toCSemi,
        ofNat_mul R.toCSemi, ofNat_mul R.toCSemi]
    let P := R.toCSemi.ofNat p; let N := R.toCSemi.ofNat n
    let X := R.toCSemi.ofNat x; let Y := R.toCSemi.ofNat y
    have hcoeff : rsub R (R.toCSemi.add (R.toCSemi.mul P X) (R.toCSemi.mul N Y))
                         (R.toCSemi.add (R.toCSemi.mul P Y) (R.toCSemi.mul N X))
                = R.toCSemi.mul (rsub R P N) (rsub R X Y) := by
      rw [rsub_mul R, mul_rsub R, mul_rsub R]
      unfold rsub
      rw [neg_add_dist R, neg_add_dist R, neg_neg R, add_add_add_comm R.toCSemi]
      rw [R.toCSemi.add_comm (R.neg (R.toCSemi.mul N X)) (R.toCSemi.mul N Y)]
    rw [hcoeff, R.toCSemi.mul_assoc, ← R.toCSemi.mul_add]; rfl

def rapp : Row → Row → Row
  | .nil, b => b
  | .cons i p n t, b => .cons i p n (rapp t b)

theorem lin_rapp (R : OrdRing) (a b : Row) (z : Nat → R.toCSemi.car) :
    lin R (rapp a b) z = R.toCSemi.add (lin R a z) (lin R b z) := by
  induction a with
  | nil => exact (R.toCSemi.zero_add _).symm
  | cons i p n t ih =>
    change R.toCSemi.add _ (lin R (rapp t b) z) = _
    rw [ih, ← R.toCSemi.add_assoc]; rfl

def sym (a b : Row) : Form := .add (.out a b) (.out b a)

theorem sem_sym (R : OrdRing) (a b : Row) (z : Nat → R.toCSemi.car) :
    sem R (sym a b) z = R.toCSemi.add (R.toCSemi.mul (lin R a z) (lin R b z)) (R.toCSemi.mul (lin R a z) (lin R b z)) := by
  unfold sym
  rw [sem_add R, sem_out R, sem_out R, R.toCSemi.mul_comm (lin R b z) (lin R a z)]

theorem sem_pos (R : OrdRing) (k : Nat) (q : Form) (z : Nat → R.toCSemi.car) :
    sem R (.smul k 0 q) z = R.toCSemi.mul (R.toCSemi.ofNat k) (sem R q z) := by
  rw [sem_smul R, R.toCSemi.ofNat_zero, rsub_zero R]

theorem sem_minus (R : OrdRing) (k : Nat) (q : Form) (z : Nat → R.toCSemi.car) :
    sem R (.smul 0 k q) z = R.neg (R.toCSemi.mul (R.toCSemi.ofNat k) (sem R q z)) := by
  rw [sem_smul R, R.toCSemi.ofNat_zero]
  unfold rsub
  rw [R.toCSemi.zero_add, neg_mul R]

inductive Fact : Type
  | ge (g : Row) : Fact
  | prod (w a b : Row) : Fact
  | qge (q : Form) : Fact

def holds (R : OrdRing) (z : Nat → R.toCSemi.car) : Fact → Prop
  | .ge g => R.le R.toCSemi.zero (lin R g z)
  | .prod w a b => lin R w z = R.toCSemi.mul (lin R a z) (lin R b z)
  | .qge q => R.le R.toCSemi.zero (sem R q z)

inductive Facts : Type
  | nil : Facts
  | cons (f : Fact) (t : Facts) : Facts

def fnth : Facts → Nat → Fact
  | .nil, _ => .ge .nil
  | .cons f _, 0 => f
  | .cons _ t, j + 1 => fnth t j

def Good (R : OrdRing) (z : Nat → R.toCSemi.car) (F : Facts) : Prop :=
  ∀ (i : Nat), holds R z (fnth F i)

theorem good_nil (R : OrdRing) (z : Nat → R.toCSemi.car) : Good R z .nil :=
  fun _ => R.le_refl R.toCSemi.zero

theorem good_cons (R : OrdRing) (z : Nat → R.toCSemi.car) (f : Fact) (F : Facts)
    (h : holds R z f) (g : Good R z F) : Good R z (.cons f F) :=
  fun i => match i with | 0 => h | j + 1 => g j

def vge : Fact → Row | .ge g => g | _ => .nil
def vqge : Fact → Form | .qge q => q | _ => .zero
def vw : Fact → Row | .prod w _ _ => w | _ => .nil
def va : Fact → Row | .prod _ a _ => a | _ => .nil
def vb : Fact → Row | .prod _ _ b => b | _ => .nil

theorem vge_ok (R : OrdRing) (z : Nat → R.toCSemi.car) (f : Fact) (h : holds R z f) :
    R.le R.toCSemi.zero (lin R (vge f) z) := by
  cases f with | ge g => exact h | prod _ _ _ => exact R.le_refl _ | qge _ => exact R.le_refl _

theorem vqge_ok (R : OrdRing) (z : Nat → R.toCSemi.car) (f : Fact) (h : holds R z f) :
    R.le R.toCSemi.zero (sem R (vqge f) z) := by
  cases f with
  | ge _ => change R.le R.toCSemi.zero (sem R .zero z); rw [sem_zero R]; exact R.le_refl _
  | prod _ _ _ => change R.le R.toCSemi.zero (sem R .zero z); rw [sem_zero R]; exact R.le_refl _
  | qge _ => exact h

theorem vprod_ok (R : OrdRing) (z : Nat → R.toCSemi.car) (f : Fact) (h : holds R z f) :
    lin R (vw f) z = R.toCSemi.mul (lin R (va f) z) (lin R (vb f) z) := by
  cases f with
  | ge _ => exact (R.toCSemi.mul_zero _).symm
  | prod _ _ _ => exact h
  | qge _ => exact (R.toCSemi.mul_zero _).symm

inductive Pf : Type
  | nil : Pf
  | sq (k : Nat) (l : Row) : Pf
  | gg (k i j : Nat) : Pf
  | ez (p n i : Nat) : Pf
  | hh (k i : Nat) : Pf
  | add (a b : Pf) : Pf

def ex (one : Row) (F : Facts) : Pf → Form
  | .nil => .zero
  | .sq k l => .smul k 0 (.out l l)
  | .gg k i j => .smul k 0 (sym (vge (fnth F i)) (vge (fnth F j)))
  | .ez p n i => .smul p n (.add (sym (vw (fnth F i)) one) (.smul 0 1 (sym (va (fnth F i)) (vb (fnth F i)))))
  | .hh k i => .smul k 0 (vqge (fnth F i))
  | .add a b => .add (ex one F a) (ex one F b)

theorem ex_nonneg (R : OrdRing) (z : Nat → R.toCSemi.car) (one : Row) (h1 : lin R one z = R.toCSemi.one)
    (F : Facts) (hF : Good R z F) (P : Pf) : R.le R.toCSemi.zero (sem R (ex one F P) z) := by
  induction P with
  | nil => rw [ex, sem_zero R]; exact R.le_refl _
  | sq k l =>
    rw [ex, sem_pos R, sem_out R]
    exact R.mul_nonneg _ _ (nn_ofNat R k) (R.sq_nonneg _)
  | gg k i j =>
    rw [ex, sem_pos R, sem_sym R]
    have hi := vge_ok R z (fnth F i) (hF i)
    have hj := vge_ok R z (fnth F j) (hF j)
    have hij := R.mul_nonneg _ _ hi hj
    exact R.mul_nonneg _ _ (nn_ofNat R k) (nn_add R hij hij)
  | ez p n i =>
    rw [ex, sem_smul R, sem_add R, sem_minus R, sem_sym R, sem_sym R,
        vprod_ok R z (fnth F i) (hF i), h1, mul_one R.toCSemi, ofNat_one R.toCSemi, R.toCSemi.one_mul]
    rw [R.add_neg, R.toCSemi.mul_zero]
    exact R.le_refl _
  | hh k i =>
    rw [ex, sem_pos R]
    exact R.mul_nonneg _ _ (nn_ofNat R k) (vqge_ok R z (fnth F i) (hF i))
  | add a b ia ib =>
    rw [ex, sem_add R]
    exact nn_add R ia ib

structure Prf : Type where
  k : Nat
  b : Nat
  w : Nat
  P : Pf

def proves (one : Row) (F : Facts) (T : Form) (p : Prf) : Bool :=
  isZero (.add (.smul (2 ^ p.k) 0 T) (.smul 0 1 (ex one F p.P))) (2 ^ p.b) (2 ^ (p.b * p.w))

theorem proves_ok (R : OrdRing) (z : Nat → R.toCSemi.car) (one : Row) (h1 : lin R one z = R.toCSemi.one)
    (F : Facts) (hF : Good R z F) (T : Form) (p : Prf) (h : proves one F T p = true) :
    R.le R.toCSemi.zero (sem R T z) := by
  have e := isZero_sound _ _ _ h R z
  rw [sem_add R, sem_pos R, sem_minus R, ofNat_one R.toCSemi, R.toCSemi.one_mul] at e
  have heq : R.toCSemi.mul (R.toCSemi.ofNat (2 ^ p.k)) (sem R T z) = sem R (ex one F p.P) z := by
    have g := congrArg (fun u => R.toCSemi.add u (sem R (ex one F p.P) z)) e
    rw [R.toCSemi.add_assoc, neg_add R, add_zero R.toCSemi, R.toCSemi.zero_add] at g
    exact g
  apply unscale R p.k
  rw [heq]
  exact ex_nonneg R z one h1 F hF p.P

theorem proves_row (R : OrdRing) (z : Nat → R.toCSemi.car) (one : Row) (h1 : lin R one z = R.toCSemi.one)
    (F : Facts) (hF : Good R z F) (g : Row) (p : Prf) (h : proves one F (sym g one) p = true) :
    R.le R.toCSemi.zero (lin R g z) := by
  have hp := proves_ok R z one h1 F hF (sym g one) p h
  rw [sem_sym R, h1, mul_one R.toCSemi] at hp
  exact undouble R hp

inductive Step : Type
  | lin (g : Row) (p : Prf) : Step
  | rng (i lp ln hp hn : Nat) (p q : Prf) : Step

inductive Steps : Type
  | nil : Steps
  | cons (s : Step) (t : Steps) : Steps

def above (n : Nat) (a : Row) (lp ln : Nat) : Row := rapp a (.cons n ln lp .nil)
def below (n : Nat) (a : Row) (hp hn : Nat) : Row := rapp (rscale 0 1 a) (.cons n hp hn .nil)

def stepOk (n : Nat) (F : Facts) : Step → Bool
  | .lin g p => proves (unitRow n) F (sym g (unitRow n)) p
  | .rng i lp ln hp hn p q =>
      proves (unitRow n) F (sym (above n (va (fnth F i)) lp ln) (unitRow n)) p &&
      proves (unitRow n) F (sym (below n (va (fnth F i)) hp hn) (unitRow n)) q

def sector (w b : Row) (lp ln hp hn : Nat) : Form :=
  sym (rapp w (rscale ln lp b)) (rapp (rscale hp hn b) (rscale 0 1 w))

def stepAdd (n : Nat) (F : Facts) : Step → Facts
  | .lin g _ => .cons (.ge g) F
  | .rng i lp ln hp hn _ _ =>
      .cons (.ge (above n (va (fnth F i)) lp ln))
        (.cons (.ge (below n (va (fnth F i)) hp hn))
          (.cons (.qge (sector (vw (fnth F i)) (vb (fnth F i)) lp ln hp hn)) F))

theorem lin_const (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat) (h : z n = R.toCSemi.one) (p q : Nat) :
    lin R (.cons n p q .nil) z = rsub R (R.toCSemi.ofNat p) (R.toCSemi.ofNat q) := by
  change R.toCSemi.add (R.toCSemi.mul (rsub R (R.toCSemi.ofNat p) (R.toCSemi.ofNat q)) (z n)) R.toCSemi.zero = _
  rw [h, mul_one R.toCSemi, add_zero R.toCSemi]

theorem lin_above (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat) (h : z n = R.toCSemi.one)
    (a : Row) (lp ln : Nat) :
    lin R (above n a lp ln) z = rsub R (lin R a z) (rsub R (R.toCSemi.ofNat lp) (R.toCSemi.ofNat ln)) := by
  unfold above
  rw [lin_rapp R, lin_const R z n h ln lp]
  unfold rsub
  rw [neg_add_dist R, neg_neg R, R.toCSemi.add_comm (R.toCSemi.ofNat ln) (R.neg (R.toCSemi.ofNat lp))]

theorem lin_below (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat) (h : z n = R.toCSemi.one)
    (a : Row) (hp hn : Nat) :
    lin R (below n a hp hn) z = rsub R (rsub R (R.toCSemi.ofNat hp) (R.toCSemi.ofNat hn)) (lin R a z) := by
  unfold below
  rw [lin_rapp R, lin_rscale R, lin_const R z n h hp hn, R.toCSemi.ofNat_zero, ofNat_one R.toCSemi]
  unfold rsub
  rw [R.toCSemi.zero_add, neg_mul R, R.toCSemi.one_mul, R.toCSemi.add_comm]

theorem step_ok (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat) (hn : z n = R.toCSemi.one)
    (F : Facts) (hF : Good R z F) (s : Step) (h : stepOk n F s = true) :
    Good R z (stepAdd n F s) := by
  have h1 : lin R (unitRow n) z = R.toCSemi.one := (lin_unit R n z).trans hn
  cases s with
  | lin g p =>
    exact good_cons R z (.ge g) F (proves_row R z (unitRow n) h1 F hF g p h) hF
  | rng i lp ln hp hq p q =>
    unfold stepOk at h
    let w := vw (fnth F i); let a := va (fnth F i); let b := vb (fnth F i)
    have e : lin R w z = R.toCSemi.mul (lin R a z) (lin R b z) := vprod_ok R z (fnth F i) (hF i)
    have g1 := proves_row R z (unitRow n) h1 F hF (above n a lp ln) p (band_l h)
    have g2 := proves_row R z (unitRow n) h1 F hF (below n a hp hq) q (band_r h)
    have f1 : R.le R.toCSemi.zero (rsub R (lin R a z) (rsub R (R.toCSemi.ofNat lp) (R.toCSemi.ofNat ln))) := by
      rw [← lin_above R z n hn a lp ln]; exact g1
    have f2 : R.le R.toCSemi.zero (rsub R (rsub R (R.toCSemi.ofNat hp) (R.toCSemi.ofNat hq)) (lin R a z)) := by
      rw [← lin_below R z n hn a hp hq]; exact g2
    have hu : lin R (rapp w (rscale ln lp b)) z =
        R.toCSemi.mul (rsub R (lin R a z) (rsub R (R.toCSemi.ofNat lp) (R.toCSemi.ofNat ln))) (lin R b z) := by
      rw [lin_rapp R, lin_rscale R, e, ← add_mul R.toCSemi]
      apply congrArg (fun u => R.toCSemi.mul u (lin R b z))
      unfold rsub
      rw [neg_add_dist R, neg_neg R, R.toCSemi.add_comm (R.toCSemi.ofNat ln) (R.neg (R.toCSemi.ofNat lp))]
    have hv : lin R (rapp (rscale hp hq b) (rscale 0 1 w)) z =
        R.toCSemi.mul (rsub R (rsub R (R.toCSemi.ofNat hp) (R.toCSemi.ofNat hq)) (lin R a z)) (lin R b z) := by
      rw [lin_rapp R, lin_rscale R, lin_rscale R, e, R.toCSemi.ofNat_zero, ofNat_one R.toCSemi]
      unfold rsub
      rw [R.toCSemi.zero_add, neg_mul R, R.toCSemi.one_mul, ← neg_mul R, ← add_mul R.toCSemi]
    have ht : R.le R.toCSemi.zero
        (R.toCSemi.mul (R.toCSemi.mul (rsub R (lin R a z) (rsub R (R.toCSemi.ofNat lp) (R.toCSemi.ofNat ln)))
          (rsub R (rsub R (R.toCSemi.ofNat hp) (R.toCSemi.ofNat hq)) (lin R a z)))
          (R.toCSemi.mul (lin R b z) (lin R b z))) :=
      R.mul_nonneg _ _ (R.mul_nonneg _ _ f1 f2) (R.sq_nonneg _)
    have hprod : R.toCSemi.mul (lin R (rapp w (rscale ln lp b)) z) (lin R (rapp (rscale hp hq b) (rscale 0 1 w)) z)
        = R.toCSemi.mul (R.toCSemi.mul (rsub R (lin R a z) (rsub R (R.toCSemi.ofNat lp) (R.toCSemi.ofNat ln)))
            (rsub R (rsub R (R.toCSemi.ofNat hp) (R.toCSemi.ofNat hq)) (lin R a z)))
            (R.toCSemi.mul (lin R b z) (lin R b z)) := by
      rw [hu, hv]
      let X := rsub R (lin R a z) (rsub R (R.toCSemi.ofNat lp) (R.toCSemi.ofNat ln))
      let Y := rsub R (rsub R (R.toCSemi.ofNat hp) (R.toCSemi.ofNat hq)) (lin R a z)
      let B := lin R b z
      rw [R.toCSemi.mul_assoc, mul_left_comm R.toCSemi B Y B, ← R.toCSemi.mul_assoc]
    have hsec : R.le R.toCSemi.zero (sem R (sector w b lp ln hp hq) z) := by
      unfold sector
      rw [sem_sym R, hprod]
      exact nn_add R ht ht
    exact good_cons R z _ _ g1 (good_cons R z _ _ g2 (good_cons R z _ _ hsec hF))

def stepsOk (n : Nat) : Steps → Facts → Bool
  | .nil, _ => true
  | .cons s t, F => stepOk n F s && stepsOk n t (stepAdd n F s)

def stepsAdd (n : Nat) : Steps → Facts → Facts
  | .nil, F => F
  | .cons s t, F => stepsAdd n t (stepAdd n F s)

theorem steps_ok (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat) (hn : z n = R.toCSemi.one)
    (L : Steps) : ∀ (F : Facts), Good R z F → stepsOk n L F = true → Good R z (stepsAdd n L F) := by
  induction L with
  | nil => intro F hF _; exact hF
  | cons s t ih =>
    intro F hF h
    exact ih (stepAdd n F s) (step_ok R z n hn F hF s (band_l h)) (band_r h)

def rbound : Row → Nat → Bool
  | .nil, _ => true
  | .cons i _ _ t, r => Nat.ble (i + 1) r && rbound t r

theorem lin_congr (R : OrdRing) (r : Nat) (y z : Nat → R.toCSemi.car)
    (h : ∀ i, i < r → y i = z i) (a : Row) (g : rbound a r = true) : lin R a y = lin R a z := by
  induction a with
  | nil => rfl
  | cons i p n t ih =>
    change R.toCSemi.add (R.toCSemi.mul _ (y i)) (lin R t y) = R.toCSemi.add (R.toCSemi.mul _ (z i)) (lin R t z)
    rw [h i (Nat.le_of_ble_eq_true (band_l g)), ih (band_r g)]

theorem upd_same (R : OrdRing) (z : Nat → R.toCSemi.car) (r : Nat) (v : R.toCSemi.car) :
    upd R z r v r = v := by
  unfold upd
  rw [nat_beq_refl r]; rfl

theorem upd_low (R : OrdRing) (z : Nat → R.toCSemi.car) (r : Nat) (v : R.toCSemi.car) (i : Nat)
    (h : i < r) : upd R z r v i = z i := by
  unfold upd
  rw [nat_beq_false_of_lt h]; rfl

theorem run_low (R : OrdRing) (d : R.toCSemi.car) (ops : Ops) :
    ∀ (z : Nat → R.toCSemi.car) (r : Nat) (w : Nat → R.toCSemi.car) (i : Nat),
      i < r → run R d ops z r w i = z i := by
  induction ops with
  | nil => intro _ _ _ _ _; rfl
  | cons o t ih =>
    intro z r w i h
    exact (ih _ (r + 1) w i (Nat.lt_succ_of_lt h)).trans (upd_low R z r _ i h)

def obound : Op → Nat → Bool
  | .relu a, r => rbound a r
  | .mul a b, r => rbound a r && rbound b r
  | .inp _ _ _ _, _ => true

def opsbound : Ops → Nat → Bool
  | .nil, _ => true
  | .cons o t, r => obound o r && opsbound t (r + 1)

theorem opval_congr (R : OrdRing) (d : R.toCSemi.car) (r : Nat) (y z : Nat → R.toCSemi.car)
    (h : ∀ i, i < r → y i = z i) (o : Op) (v : R.toCSemi.car) (g : obound o r = true) :
    opval R d o y v = opval R d o z v := by
  cases o with
  | relu a => exact congrArg (fun x => R.relu (R.toCSemi.mul d x)) (lin_congr R r y z h a g)
  | mul a b =>
    change R.toCSemi.mul (R.toCSemi.mul d (lin R a y)) (R.toCSemi.mul d (lin R b y))
         = R.toCSemi.mul (R.toCSemi.mul d (lin R a z)) (R.toCSemi.mul d (lin R b z))
    rw [lin_congr R r y z h a (band_l g), lin_congr R r y z h b (band_r g)]
  | inp _ _ _ _ => rfl

def opFacts (n e r : Nat) (o : Op) (F : Facts) : Facts :=
  match o with
  | .relu a =>
      .cons (.ge (unitRow r))
        (.cons (.ge (.cons r (2 ^ e) 0 (rscale 0 1 a)))
          (.cons (.prod .nil (unitRow r) (.cons r (2 ^ e) 0 (rscale 0 1 a))) F))
  | .mul a b => .cons (.prod (.cons r (2 ^ e * 2 ^ e) 0 .nil) a b) F
  | .inp lp ln hp hn =>
      .cons (.ge (.cons r (2 ^ e) 0 (.cons n ln lp .nil)))
        (.cons (.ge (.cons r 0 (2 ^ e) (.cons n hp hn .nil))) F)

def opsFacts (n e : Nat) : Ops → Nat → Facts → Facts
  | .nil, _, F => F
  | .cons o t, r, F => opsFacts n e t (r + 1) (opFacts n e r o F)

theorem lin_pos (R : OrdRing) (r q : Nat) (t : Row) (z : Nat → R.toCSemi.car) :
    lin R (.cons r q 0 t) z = R.toCSemi.add (R.toCSemi.mul (R.toCSemi.ofNat q) (z r)) (lin R t z) := by
  change R.toCSemi.add (R.toCSemi.mul (rsub R (R.toCSemi.ofNat q) (R.toCSemi.ofNat 0)) (z r)) (lin R t z) = _
  rw [R.toCSemi.ofNat_zero, rsub_zero R]

theorem lin_neg (R : OrdRing) (r q : Nat) (t : Row) (z : Nat → R.toCSemi.car) :
    lin R (.cons r 0 q t) z = rsub R (lin R t z) (R.toCSemi.mul (R.toCSemi.ofNat q) (z r)) := by
  change R.toCSemi.add (R.toCSemi.mul (rsub R (R.toCSemi.ofNat 0) (R.toCSemi.ofNat q)) (z r)) (lin R t z) = _
  rw [R.toCSemi.ofNat_zero]
  unfold rsub
  rw [R.toCSemi.zero_add, neg_mul R, R.toCSemi.add_comm]

theorem relu_gap (R : OrdRing) (Q d A : R.toCSemi.car) (hQ : R.toCSemi.mul Q d = R.toCSemi.one)
    (nQ : R.le R.toCSemi.zero Q) :
    R.le R.toCSemi.zero (rsub R (R.toCSemi.mul Q (R.relu (R.toCSemi.mul d A))) A) ∧
    R.toCSemi.zero = R.toCSemi.mul (R.relu (R.toCSemi.mul d A))
      (rsub R (R.toCSemi.mul Q (R.relu (R.toCSemi.mul d A))) A) := by
  have e : A = R.toCSemi.mul Q (R.toCSemi.mul d A) := by
    calc A = R.toCSemi.mul R.toCSemi.one A := (R.toCSemi.one_mul A).symm
      _ = R.toCSemi.mul (R.toCSemi.mul Q d) A := by rw [hQ]
      _ = R.toCSemi.mul Q (R.toCSemi.mul d A) := R.toCSemi.mul_assoc Q d A
  constructor
  · have hsub := sub_nonneg R (R.le_relu (R.toCSemi.mul d A))
    have hm := R.mul_nonneg _ _ nQ hsub
    rw [mul_rsub R, ← e] at hm
    exact hm
  · cases R.relu_or (R.toCSemi.mul d A) with
    | inl h0 => rw [h0, zero_mul R.toCSemi]
    | inr hid => rw [hid, ← e, rsub_self R, R.toCSemi.mul_zero]

theorem op_ok (R : OrdRing) (z : Nat → R.toCSemi.car) (n e r : Nat) (hn : z n = R.toCSemi.one)
    (d : R.toCSemi.car) (hd : R.toCSemi.mul (R.toCSemi.ofNat (2 ^ e)) d = R.toCSemi.one)
    (o : Op) (v : R.toCSemi.car) (F : Facts) (hF : Good R z F)
    (h : z r = opval R d o z v) (g : opAdm R d o v) : Good R z (opFacts n e r o F) := by
  have nQ := nn_ofNat R (2 ^ e)
  cases o with
  | relu a =>
    let T := Row.cons r (2 ^ e) 0 (rscale 0 1 a)
    have ht : lin R T z = rsub R (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ e)) (R.relu (R.toCSemi.mul d (lin R a z)))) (lin R a z) := by
      rw [lin_pos R, lin_rscale R, R.toCSemi.ofNat_zero, ofNat_one R.toCSemi, h]
      unfold rsub
      rw [R.toCSemi.zero_add, neg_mul R, R.toCSemi.one_mul]; rfl
    have hu : lin R (unitRow r) z = R.relu (R.toCSemi.mul d (lin R a z)) := (lin_unit R r z).trans h
    have hgap := relu_gap R (R.toCSemi.ofNat (2 ^ e)) d (lin R a z) hd nQ
    apply good_cons R z _ _
    · change R.le R.toCSemi.zero (lin R (unitRow r) z); rw [hu]; exact R.relu_nonneg _
    · apply good_cons R z _ _
      · change R.le R.toCSemi.zero (lin R T z); rw [ht]; exact hgap.1
      · apply good_cons R z _ _
        · change R.toCSemi.zero = R.toCSemi.mul (lin R (unitRow r) z) (lin R T z)
          rw [hu, ht]; exact hgap.2
        · exact hF
  | mul a b =>
    apply good_cons R z _ _
    · change lin R (.cons r (2 ^ e * 2 ^ e) 0 .nil) z = R.toCSemi.mul (lin R a z) (lin R b z)
      rw [lin_pos R, ofNat_mul R.toCSemi, h]
      change R.toCSemi.add (R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ e)) (R.toCSemi.ofNat (2 ^ e)))
               (R.toCSemi.mul (R.toCSemi.mul d (lin R a z)) (R.toCSemi.mul d (lin R b z)))) R.toCSemi.zero = _
      rw [add_zero R.toCSemi]
      let Q := R.toCSemi.ofNat (2 ^ e); let A := lin R a z; let B := lin R b z
      calc R.toCSemi.mul (R.toCSemi.mul Q Q) (R.toCSemi.mul (R.toCSemi.mul d A) (R.toCSemi.mul d B))
          = R.toCSemi.mul (R.toCSemi.mul Q (R.toCSemi.mul d A)) (R.toCSemi.mul Q (R.toCSemi.mul d B)) := by
            rw [R.toCSemi.mul_assoc, mul_left_comm R.toCSemi Q (R.toCSemi.mul d A) _, ← R.toCSemi.mul_assoc]
        _ = R.toCSemi.mul A B := by
            rw [← R.toCSemi.mul_assoc Q d A, ← R.toCSemi.mul_assoc Q d B, hd, R.toCSemi.one_mul, R.toCSemi.one_mul]
    · exact hF
  | inp lp ln hp hq =>
    have hz : z r = v := h
    obtain ⟨g1, g2⟩ := g
    have hlo : R.le R.toCSemi.zero (lin R (.cons r (2 ^ e) 0 (.cons n ln lp .nil)) z) := by
      rw [lin_pos R, lin_const R z n hn ln lp, hz]
      have hm := R.mul_nonneg _ _ nQ (sub_nonneg R g1)
      rw [mul_rsub R, ← R.toCSemi.mul_assoc, mul_right_comm R.toCSemi (R.toCSemi.ofNat (2 ^ e)) _ d, hd, R.toCSemi.one_mul] at hm
      unfold rsub at hm ⊢
      rw [neg_add_dist R, neg_neg R, R.toCSemi.add_comm (R.neg (R.toCSemi.ofNat lp)) (R.toCSemi.ofNat ln)] at hm
      exact hm
    have hhi : R.le R.toCSemi.zero (lin R (.cons r 0 (2 ^ e) (.cons n hp hq .nil)) z) := by
      rw [lin_neg R, lin_const R z n hn hp hq, hz]
      have hm := R.mul_nonneg _ _ nQ (sub_nonneg R g2)
      rw [mul_rsub R, ← R.toCSemi.mul_assoc, mul_right_comm R.toCSemi (R.toCSemi.ofNat (2 ^ e)) _ d, hd, R.toCSemi.one_mul] at hm
      exact hm
    exact good_cons R z _ _ hlo (good_cons R z _ _ hhi hF)

theorem ops_ok (R : OrdRing) (n e : Nat) (d : R.toCSemi.car)
    (hd : R.toCSemi.mul (R.toCSemi.ofNat (2 ^ e)) d = R.toCSemi.one) (w : Nat → R.toCSemi.car) (ops : Ops) :
    ∀ (y : Nat → R.toCSemi.car) (r : Nat) (F : Facts),
      opsbound ops r = true → adm R d ops r w → n < r → y n = R.toCSemi.one →
      Good R (run R d ops y r w) F → Good R (run R d ops y r w) (opsFacts n e ops r F) := by
  induction ops with
  | nil => intro _ _ _ _ _ _ _ hF; exact hF
  | cons o t ih =>
    intro y r F hb ha hr h1 hF
    let v := opval R d o y (w r)
    let y2 := upd R y r v
    let z := run R d t y2 (r + 1) w
    have zr : z r = v := (run_low R d t y2 (r + 1) w r (Nat.lt_succ_self r)).trans (upd_same R y r v)
    have low : ∀ i, i < r → y i = z i := fun i hi =>
      ((run_low R d t y2 (r + 1) w i (Nat.lt_succ_of_lt hi)).trans (upd_low R y r v i hi)).symm
    have zn : z n = R.toCSemi.one := (low n hr).symm.trans h1
    exact ih y2 (r + 1) (opFacts n e r o F) (band_r hb) ha.2 (Nat.lt_succ_of_lt hr)
      ((upd_low R y r v n hr).trans h1)
      (op_ok R z n e r zn d hd o (w r) F hF (zr.trans (opval_congr R d r y z low o (w r) (band_l hb))) ha.1)

def OpsEq (R : OrdRing) (sc : R.toCSemi.car) :
    Ops → Nat → (Nat → R.toCSemi.car) → (Nat → R.toCSemi.car) → Prop
  | .nil, _, _, _ => True
  | .cons o t, r, w, z => z r = opval R sc o z (w r) ∧ OpsEq R sc t (r + 1) w z

theorem run_opsEq (R : OrdRing) (sc : R.toCSemi.car) (ops : Ops) :
    ∀ (y : Nat → R.toCSemi.car) (r : Nat) (w : Nat → R.toCSemi.car),
      opsbound ops r = true → OpsEq R sc ops r w (run R sc ops y r w) := by
  induction ops with
  | nil => intro _ _ _ _; trivial
  | cons o t ih =>
    intro y r w hb
    let v := opval R sc o y (w r)
    let y2 := upd R y r v
    let z := run R sc t y2 (r + 1) w
    have zr : z r = v := (run_low R sc t y2 (r + 1) w r (Nat.lt_succ_self r)).trans (upd_same R y r v)
    have low : ∀ i, i < r → y i = z i := fun i hi =>
      ((run_low R sc t y2 (r + 1) w i (Nat.lt_succ_of_lt hi)).trans (upd_low R y r v i hi)).symm
    exact ⟨zr.trans (opval_congr R sc r y z low o (w r) (band_l hb)), ih y2 (r + 1) w (band_r hb)⟩

def qrow (O : Nat → Row) (g : Row) : Row → Form
  | .nil => .zero
  | .cons j p n t => .add (.smul p n (.out g (O j))) (qrow O g t)

def qform (O : Nat → Row) : Rows → Nat → Form
  | .nil, _ => .zero
  | .cons a t, i => .add (qrow O (O i) a) (qform O t (i + 1))

theorem sem_qrow (R : OrdRing) (z : Nat → R.toCSemi.car) (O : Nat → Row) (g a : Row) :
    sem R (qrow O g a) z = R.toCSemi.mul (lin R g z) (lin R a (fun j => lin R (O j) z)) := by
  induction a with
  | nil => rw [qrow, sem_zero R]; exact (R.toCSemi.mul_zero _).symm
  | cons j p n t ih =>
    rw [qrow, sem_add R, sem_smul R, sem_out R, ih]
    change R.toCSemi.add (R.toCSemi.mul (rsub R (R.toCSemi.ofNat p) (R.toCSemi.ofNat n)) (R.toCSemi.mul (lin R g z) (lin R (O j) z)))
                         (R.toCSemi.mul (lin R g z) (lin R t (fun j => lin R (O j) z))) = _
    rw [mul_left_comm R.toCSemi (rsub R _ _) (lin R g z), ← R.toCSemi.mul_add]; rfl

theorem sem_qform (R : OrdRing) (z : Nat → R.toCSemi.car) (O : Nat → Row) (P : Rows) :
    ∀ (i : Nat), sem R (qform O P i) z = quad R (fun j => lin R (O j) z) P i := by
  induction P with
  | nil => intro _; exact sem_zero R z
  | cons a t ih =>
    intro i
    rw [qform, sem_add R, sem_qrow R, ih (i + 1)]; rfl

def pbound (n : Nat) : Rows → Nat → Bool
  | .nil, _ => true
  | .cons a t, i => Nat.ble (i + 1) n && rbound a n && pbound n t (i + 1)

theorem quad_congr (R : OrdRing) (n : Nat) (f g : Nat → R.toCSemi.car)
    (h : ∀ i, i < n → f i = g i) (P : Rows) :
    ∀ (i : Nat), pbound n P i = true → quad R f P i = quad R g P i := by
  induction P with
  | nil => intro _ _; rfl
  | cons a t ih =>
    intro i b
    change R.toCSemi.add (R.toCSemi.mul (f i) (lin R a f)) (quad R f t (i + 1)) = _
    rw [h i (Nat.le_of_ble_eq_true (band_l (band_l b))), lin_congr R n f g h a (band_r (band_l b)), ih (i + 1) (band_r b)]; rfl

theorem lin_scaled (R : OrdRing) (d : R.toCSemi.car) (g : Nat → R.toCSemi.car) (a : Row) :
    lin R a (fun i => R.toCSemi.mul d (g i)) = R.toCSemi.mul d (lin R a g) := by
  induction a with
  | nil => exact (R.toCSemi.mul_zero _).symm
  | cons i p n t ih =>
    change R.toCSemi.add (R.toCSemi.mul _ (R.toCSemi.mul d (g i))) (lin R t (fun i => R.toCSemi.mul d (g i))) = _
    rw [ih, mul_left_comm R.toCSemi _ d (g i), ← R.toCSemi.mul_add]; rfl

theorem quad_scaled (R : OrdRing) (d : R.toCSemi.car) (g : Nat → R.toCSemi.car) (P : Rows) :
    ∀ (i : Nat), quad R (fun i => R.toCSemi.mul d (g i)) P i = R.toCSemi.mul (R.toCSemi.mul d d) (quad R g P i) := by
  induction P with
  | nil => intro _; exact (R.toCSemi.mul_zero _).symm
  | cons a t ih =>
    intro i
    change R.toCSemi.add (R.toCSemi.mul (R.toCSemi.mul d (g i)) (lin R a (fun i => R.toCSemi.mul d (g i))))
                         (quad R (fun i => R.toCSemi.mul d (g i)) t (i + 1)) = _
    rw [lin_scaled R, ih (i + 1)]
    have h1 : R.toCSemi.mul (R.toCSemi.mul d (g i)) (R.toCSemi.mul d (lin R a g))
        = R.toCSemi.mul (R.toCSemi.mul d d) (R.toCSemi.mul (g i) (lin R a g)) := by
      rw [R.toCSemi.mul_assoc, mul_left_comm R.toCSemi (g i) d _, ← R.toCSemi.mul_assoc]
    rw [h1, ← R.toCSemi.mul_add]; rfl

inductive Prfs : Type
  | nil : Prfs
  | cons (p : Prf) (t : Prfs) : Prfs

structure Cert : Type where
  steps : Steps
  main : Prf
  safe : Prfs

def base (S : Sys) : Facts :=
  .cons (.qge (.add (.smul S.c 0 (.out (unitRow S.n) (unitRow S.n))) (.smul 0 1 (qform unitRow S.P 0))))
    (.cons (.ge (unitRow S.n)) .nil)

def facts (S : Sys) (C : Cert) : Facts :=
  stepsAdd S.n C.steps (opsFacts S.n S.e S.ops (S.n + 1) (base S))

def target (S : Sys) : Form :=
  .add (.smul (S.rn * (2 ^ S.e * 2 ^ S.e)) 0 (qform unitRow S.P 0))
    (.add (.smul (S.eps * 2 ^ S.m * (2 ^ S.e * 2 ^ S.e)) (S.eps * S.rn * (2 ^ S.e * 2 ^ S.e)) (.out (unitRow S.n) (unitRow S.n)))
      (.smul 0 (2 ^ S.m) (qform (nth S.next) S.P 0)))

def safeOk (n : Nat) (F : Facts) : Rows → Prfs → Bool
  | .nil, _ => true
  | .cons _ _, .nil => false
  | .cons g t, .cons q u => proves (unitRow n) F (sym g (unitRow n)) q && safeOk n F t u

def check (S : Sys) (C : Cert) : Bool :=
  Nat.ble S.rn (2 ^ S.m) &&
  Nat.ble S.eps S.c &&
  opsbound S.ops (S.n + 1) &&
  pbound S.n S.P 0 &&
  stepsOk S.n C.steps (opsFacts S.n S.e S.ops (S.n + 1) (base S)) &&
  proves (unitRow S.n) (facts S C) (target S) C.main &&
  safeOk S.n (facts S C) S.safe C.safe

theorem safe_ok (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat) (h1 : lin R (unitRow n) z = R.toCSemi.one)
    (F : Facts) (hF : Good R z F) (L : Rows) :
    ∀ (p : Prfs), safeOk n F L p = true → ∀ (i : Nat), R.le R.toCSemi.zero (lin R (nth L i) z) := by
  induction L with
  | nil => intro _ _ _; exact R.le_refl _
  | cons g t ih =>
    intro p h i
    cases p with
    | nil => cases h
    | cons q u =>
      cases i with
      | zero => exact proves_row R z (unitRow n) h1 F hF g q (band_l h)
      | succ j => exact ih u (band_r h) j

def OneStep (S : Sys) (R : OrdRing) (s : Nat → R.toCSemi.car) (w : Nat → R.toCSemi.car) : Prop :=
  R.le R.toCSemi.zero
    (rsub R (R.toCSemi.add (R.toCSemi.ofNat S.eps)
      (R.toCSemi.mul (rate S R) (rsub R (energy S R s) (R.toCSemi.ofNat S.eps))))
      (energy S R (step S R s w))) ∧
  (∀ (i : Nat), R.le R.toCSemi.zero (lin R (nth S.safe i) (env S R s w)))

theorem one_step (S : Sys) (C : Cert) (h : check S C = true) (R : OrdRing)
    (s : Nat → R.toCSemi.car) (w : Nat → R.toCSemi.car)
    (ha : adm R (scale S R) S.ops (S.n + 1) w) (hs : R.le (energy S R s) (R.toCSemi.ofNat S.c)) :
    OneStep S R s w := by
  unfold check at h
  have c7 := band_r h
  have c6 := band_r (band_l h)
  have c5 := band_r (band_l (band_l h))
  have c4 := band_r (band_l (band_l (band_l h)))
  have c3 := band_r (band_l (band_l (band_l (band_l h))))
  let n := S.n; let d := scale S R; let y := upd R s n R.toCSemi.one
  let z := env S R s w; let Q := R.toCSemi.ofNat (2 ^ S.e)
  have hd : R.toCSemi.mul Q d = R.toCSemi.one := pow_half R S.e
  have low : ∀ i, i < n → lin R (unitRow i) z = s i := fun i hi =>
    (lin_unit R i z).trans ((run_low R d S.ops y (n + 1) w i (Nat.lt_succ_of_lt hi)).trans (upd_low R s n _ i hi))
  have zn : z n = R.toCSemi.one := (run_low R d S.ops y (n + 1) w n (Nat.lt_succ_self n)).trans (upd_same R s n _)
  have h1 : lin R (unitRow n) z = R.toCSemi.one := (lin_unit R n z).trans zn
  have hV : sem R (qform unitRow S.P 0) z = energy S R s :=
    (sem_qform R z unitRow S.P 0).trans (quad_congr R n _ s low S.P 0 c4)
  have hb1 : R.le R.toCSemi.zero (sem R (.add (.smul S.c 0 (.out (unitRow n) (unitRow n))) (.smul 0 1 (qform unitRow S.P 0))) z) := by
    rw [sem_add R, sem_pos R, sem_out R, sem_minus R, hV, h1, R.toCSemi.one_mul, mul_one R.toCSemi, ofNat_one R.toCSemi, R.toCSemi.one_mul]
    exact sub_nonneg R hs
  have gb : Good R z (base S) :=
    good_cons R z _ _ hb1 (good_cons R z _ _ (by change R.le R.toCSemi.zero (lin R (unitRow n) z); rw [h1]; exact nn_one R) (good_nil R z))
  have go : Good R z (opsFacts n S.e S.ops (n + 1) (base S)) :=
    ops_ok R n S.e d hd w S.ops y (n + 1) (base S) c3 ha (Nat.lt_succ_self n) (upd_same R s n _) gb
  have gf : Good R z (facts S C) := steps_ok R z n zn C.steps _ go c5
  have ht : R.le R.toCSemi.zero (sem R (target S) z) := proves_ok R z (unitRow n) h1 (facts S C) gf (target S) C.main c6
  let X := quad R (fun j => lin R (nth S.next j) z) S.P 0
  let E := R.toCSemi.ofNat S.eps; let V0 := energy S R s; let N := R.toCSemi.ofNat S.rn
  let H := rpow R R.half S.m; let M := R.toCSemi.ofNat (2 ^ S.m)
  have hM : R.toCSemi.mul M H = R.toCSemi.one := pow_half R S.m
  have hV1 : energy S R (step S R s w) = R.toCSemi.mul (R.toCSemi.mul d d) X :=
    quad_scaled R d (fun j => lin R (nth S.next j) z) S.P 0
  have hT : sem R (target S) z =
      R.toCSemi.add (R.toCSemi.mul (R.toCSemi.mul N (R.toCSemi.mul Q Q)) V0)
        (R.toCSemi.add (rsub R (R.toCSemi.mul (R.toCSemi.mul E M) (R.toCSemi.mul Q Q))
                               (R.toCSemi.mul (R.toCSemi.mul E N) (R.toCSemi.mul Q Q)))
          (R.neg (R.toCSemi.mul M X))) := by
    unfold target
    rw [sem_add R, sem_add R, sem_pos R, sem_smul R, sem_minus R, sem_out R, h1, R.toCSemi.one_mul, mul_one R.toCSemi,
        hV, sem_qform R, ofNat_mul R.toCSemi, ofNat_mul R.toCSemi, ofNat_mul R.toCSemi,
        ofNat_mul R.toCSemi, ofNat_mul R.toCSemi, ofNat_mul R.toCSemi, ofNat_mul R.toCSemi, ofNat_mul R.toCSemi]
  have hscale : R.toCSemi.mul (sem R (target S) z) (R.toCSemi.mul (R.toCSemi.mul d d) H)
      = rsub R (R.toCSemi.add E (R.toCSemi.mul (rate S R) (rsub R V0 E))) (energy S R (step S R s w)) := by
    let dd := R.toCSemi.mul d d
    let QQ := R.toCSemi.mul Q Q
    have hQQdd : R.toCSemi.mul QQ dd = R.toCSemi.one := by
      calc R.toCSemi.mul (R.toCSemi.mul Q Q) (R.toCSemi.mul d d)
          = R.toCSemi.mul (R.toCSemi.mul Q d) (R.toCSemi.mul Q d) := by
            rw [R.toCSemi.mul_assoc, mul_left_comm R.toCSemi Q d d, ← R.toCSemi.mul_assoc]
        _ = R.toCSemi.one := by rw [hd, R.toCSemi.one_mul]
    have h1a : R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.mul N QQ) V0) (R.toCSemi.mul dd H)
        = R.toCSemi.mul (R.toCSemi.mul N H) V0 := by
      calc R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.mul N QQ) V0) (R.toCSemi.mul dd H)
          = R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.mul N QQ) dd) (R.toCSemi.mul V0 H) := by
            rw [R.toCSemi.mul_assoc, mul_left_comm R.toCSemi V0 dd H, ← R.toCSemi.mul_assoc]
        _ = R.toCSemi.mul N (R.toCSemi.mul V0 H) := by rw [R.toCSemi.mul_assoc N QQ dd, hQQdd, mul_one R.toCSemi]
        _ = R.toCSemi.mul (R.toCSemi.mul N H) V0 := by rw [R.toCSemi.mul_comm V0 H, ← R.toCSemi.mul_assoc]
    have h1b : R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.mul E M) QQ) (R.toCSemi.mul dd H) = E := by
      calc R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.mul E M) QQ) (R.toCSemi.mul dd H)
          = R.toCSemi.mul (R.toCSemi.mul E M) (R.toCSemi.mul (R.toCSemi.mul QQ dd) H) := by
            rw [R.toCSemi.mul_assoc (R.toCSemi.mul E M) QQ (R.toCSemi.mul dd H), ← R.toCSemi.mul_assoc QQ dd H]
        _ = R.toCSemi.mul E (R.toCSemi.mul M H) := by rw [hQQdd, R.toCSemi.one_mul, R.toCSemi.mul_assoc]
        _ = E := by rw [hM, mul_one R.toCSemi]
    have h1c : R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.mul E N) QQ) (R.toCSemi.mul dd H)
        = R.toCSemi.mul (R.toCSemi.mul N H) E := by
      calc R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.mul E N) QQ) (R.toCSemi.mul dd H)
          = R.toCSemi.mul (R.toCSemi.mul E N) (R.toCSemi.mul (R.toCSemi.mul QQ dd) H) := by
            rw [R.toCSemi.mul_assoc (R.toCSemi.mul E N) QQ (R.toCSemi.mul dd H), ← R.toCSemi.mul_assoc QQ dd H]
        _ = R.toCSemi.mul (R.toCSemi.mul N H) E := by
            rw [hQQdd, R.toCSemi.one_mul, R.toCSemi.mul_comm E N, R.toCSemi.mul_assoc, R.toCSemi.mul_comm E H, ← R.toCSemi.mul_assoc]
    have h1d : R.toCSemi.mul (R.toCSemi.mul M X) (R.toCSemi.mul dd H) = energy S R (step S R s w) := by
      rw [hV1]
      calc R.toCSemi.mul (R.toCSemi.mul M X) (R.toCSemi.mul dd H)
          = R.toCSemi.mul (R.toCSemi.mul M H) (R.toCSemi.mul dd X) := by
            rw [R.toCSemi.mul_comm dd H, R.toCSemi.mul_assoc, mul_left_comm R.toCSemi X H dd, ← R.toCSemi.mul_assoc, R.toCSemi.mul_comm X dd]
        _ = R.toCSemi.mul dd X := by rw [hM, R.toCSemi.one_mul]
    rw [hT, add_mul R.toCSemi, add_mul R.toCSemi, rsub_mul R, neg_mul R, h1a, h1b, h1c, h1d]
    change R.toCSemi.add (R.toCSemi.mul (rate S R) V0)
             (R.toCSemi.add (rsub R E (R.toCSemi.mul (rate S R) E)) (R.neg (energy S R (step S R s w))))
         = rsub R (R.toCSemi.add E (R.toCSemi.mul (rate S R) (rsub R V0 E))) (energy S R (step S R s w))
    rw [mul_rsub R]
    unfold rsub
    rw [← R.toCSemi.add_assoc, R.toCSemi.add_comm (R.toCSemi.mul (rate S R) V0) (R.toCSemi.add E _),
        R.toCSemi.add_assoc E _ _, R.toCSemi.add_comm (R.neg (R.toCSemi.mul (rate S R) E)) (R.toCSemi.mul (rate S R) V0)]
  have hmain : R.le R.toCSemi.zero (rsub R (R.toCSemi.add E (R.toCSemi.mul (rate S R) (rsub R V0 E))) (energy S R (step S R s w))) := by
    rw [← hscale]
    exact R.mul_nonneg _ _ ht (R.mul_nonneg _ _ (R.mul_nonneg _ _ (nn_rpow R (nn_half R) S.e) (nn_rpow R (nn_half R) S.e)) (nn_rpow R (nn_half R) S.m))
  exact ⟨hmain, safe_ok R z n h1 (facts S C) gf S.safe C.safe c7⟩

theorem rate_le_one (S : Sys) (R : OrdRing) (h : S.rn ≤ 2 ^ S.m) :
    R.le R.toCSemi.zero (rsub R R.toCSemi.one (rate S R)) := by
  have h1 : rsub R R.toCSemi.one (rate S R)
      = R.toCSemi.mul (rsub R (R.toCSemi.ofNat (2 ^ S.m)) (R.toCSemi.ofNat S.rn)) (rpow R R.half S.m) := by
    rw [rsub_mul R, pow_half R S.m]; rfl
  rw [h1]
  exact R.mul_nonneg _ _ (sub_nonneg R (ofNat_le R h)) (nn_rpow R (nn_half R) S.m)

theorem safe_of_check (S : Sys) (C : Cert) (h : check S C = true) : Claim S := by
  intro R s W hW hs
  have h' := h
  unfold check at h'
  have c2 := band_r (band_l (band_l (band_l (band_l (band_l h')))))
  have c1 := band_l (band_l (band_l (band_l (band_l (band_l h')))))
  let c := R.toCSemi.ofNat S.c; let E := R.toCSemi.ofNat S.eps
  let q := rate S R; let V0 := energy S R s
  have nq : R.le R.toCSemi.zero q := R.mul_nonneg _ _ (nn_ofNat R S.rn) (nn_rpow R (nn_half R) S.m)
  have nq1 : R.le R.toCSemi.zero (rsub R R.toCSemi.one q) := rate_le_one S R (Nat.le_of_ble_eq_true c1)
  have nE : R.le R.toCSemi.zero (rsub R c E) := sub_nonneg R (ofNat_le R (Nat.le_of_ble_eq_true c2))
  have inv : ∀ k, R.le (energy S R (traj S R s W k)) c ∧
      R.le (energy S R (traj S R s W k)) (R.toCSemi.add E (R.toCSemi.mul (rpow R q k) (rsub R V0 E))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hs, ?_⟩
      change R.le V0 (R.toCSemi.add E (R.toCSemi.mul R.toCSemi.one (rsub R V0 E)))
      rw [R.toCSemi.one_mul, R.toCSemi.add_comm, rsub_add_cancel R]
      exact R.le_refl V0
    | succ j ih =>
      let V := energy S R (traj S R s W j)
      let V2 := energy S R (traj S R s W (j + 1))
      let p := rpow R q j
      have ho := (one_step S C h R (traj S R s W j) (W j) (hW j) ih.1).1
      constructor
      · apply le_of_sub R
        have hid : rsub R c V2 =
            R.toCSemi.add (rsub R (R.toCSemi.add E (R.toCSemi.mul q (rsub R V E))) V2)
              (R.toCSemi.add (R.toCSemi.mul q (rsub R c V)) (R.toCSemi.mul (rsub R R.toCSemi.one q) (rsub R c E))) := by
          rw [mul_rsub R q V E, mul_rsub R q c V, rsub_mul R R.toCSemi.one q (rsub R c E),
              R.toCSemi.one_mul, mul_rsub R q c E]
          unfold rsub
          have step1 : R.toCSemi.add (R.toCSemi.add (R.toCSemi.mul q c) (R.neg (R.toCSemi.mul q V)))
              (R.toCSemi.add (R.toCSemi.add c (R.neg E)) (R.neg (R.toCSemi.add (R.toCSemi.mul q c) (R.neg (R.toCSemi.mul q E)))))
              = R.toCSemi.add (R.toCSemi.add c (R.neg E)) (R.toCSemi.add (R.toCSemi.mul q E) (R.neg (R.toCSemi.mul q V))) := by
            rw [neg_add_dist R, neg_neg R]
            rw [add_left_comm R.toCSemi (R.toCSemi.add c (R.neg E)) (R.neg (R.toCSemi.mul q c)) (R.toCSemi.mul q E)]
            rw [← R.toCSemi.add_assoc (R.toCSemi.add (R.toCSemi.mul q c) (R.neg (R.toCSemi.mul q V)))]
            rw [R.toCSemi.add_assoc (R.toCSemi.mul q c) (R.neg (R.toCSemi.mul q V)) (R.neg (R.toCSemi.mul q c))]
            rw [R.toCSemi.add_comm (R.neg (R.toCSemi.mul q V)) (R.neg (R.toCSemi.mul q c))]
            rw [← R.toCSemi.add_assoc (R.toCSemi.mul q c) (R.neg (R.toCSemi.mul q c)), R.add_neg, R.toCSemi.zero_add]
            rw [add_left_comm R.toCSemi (R.neg (R.toCSemi.mul q V)) (R.toCSemi.add c (R.neg E)) (R.toCSemi.mul q E)]
            rw [R.toCSemi.add_comm (R.neg (R.toCSemi.mul q V)) (R.toCSemi.mul q E)]
          rw [step1]
          rw [R.toCSemi.add_assoc (R.toCSemi.add E (R.toCSemi.add (R.toCSemi.mul q V) (R.neg (R.toCSemi.mul q E)))) (R.neg V2)]
          rw [R.toCSemi.add_comm (R.neg V2), ← R.toCSemi.add_assoc]
          have step2 : R.toCSemi.add (R.toCSemi.add E (R.toCSemi.add (R.toCSemi.mul q V) (R.neg (R.toCSemi.mul q E))))
              (R.toCSemi.add (R.toCSemi.add c (R.neg E)) (R.toCSemi.add (R.toCSemi.mul q E) (R.neg (R.toCSemi.mul q V)))) = c := by
            rw [add_add_add_comm R.toCSemi]
            have hE : R.toCSemi.add E (R.toCSemi.add c (R.neg E)) = c := by
              rw [R.toCSemi.add_comm E, R.toCSemi.add_assoc, neg_add R, add_zero R.toCSemi]
            have hq : R.toCSemi.add (R.toCSemi.add (R.toCSemi.mul q V) (R.neg (R.toCSemi.mul q E)))
                (R.toCSemi.add (R.toCSemi.mul q E) (R.neg (R.toCSemi.mul q V))) = R.toCSemi.zero := by
              rw [R.toCSemi.add_assoc (R.toCSemi.mul q V), ← R.toCSemi.add_assoc (R.neg (R.toCSemi.mul q E)),
                  neg_add R, R.toCSemi.zero_add, R.add_neg]
            rw [hE, hq, add_zero R.toCSemi]
          rw [step2]
        rw [hid]
        exact nn_add R ho (nn_add R (R.mul_nonneg _ _ nq (sub_nonneg R ih.1)) (R.mul_nonneg _ _ nq1 nE))
      · apply le_of_sub R
        have hid : rsub R (R.toCSemi.add E (R.toCSemi.mul (R.toCSemi.mul p q) (rsub R V0 E))) V2 =
            R.toCSemi.add (rsub R (R.toCSemi.add E (R.toCSemi.mul q (rsub R V E))) V2)
              (R.toCSemi.mul q (rsub R (R.toCSemi.add E (R.toCSemi.mul p (rsub R V0 E))) V)) := by
          rw [mul_rsub R q (R.toCSemi.add E _) V, R.toCSemi.mul_add, mul_rsub R q V E,
              R.toCSemi.mul_comm p q, R.toCSemi.mul_assoc q p (rsub R V0 E)]
          unfold rsub
          rw [R.toCSemi.add_assoc (R.toCSemi.add E _) (R.neg V2), R.toCSemi.add_comm (R.neg V2), ← R.toCSemi.add_assoc]
          have hmid : R.toCSemi.add (R.toCSemi.add E (R.toCSemi.add (R.toCSemi.mul q V) (R.neg (R.toCSemi.mul q E))))
              (R.toCSemi.add (R.toCSemi.add (R.toCSemi.mul q E) (R.toCSemi.mul q (R.toCSemi.mul p (R.toCSemi.add V0 (R.neg E)))))
                (R.neg (R.toCSemi.mul q V)))
              = R.toCSemi.add E (R.toCSemi.mul q (R.toCSemi.mul p (R.toCSemi.add V0 (R.neg E)))) := by
            rw [R.toCSemi.add_assoc E, R.toCSemi.add_assoc (R.toCSemi.mul q V)]
            rw [← R.toCSemi.add_assoc (R.neg (R.toCSemi.mul q E))]
            rw [← R.toCSemi.add_assoc (R.neg (R.toCSemi.mul q E)), neg_add R, R.toCSemi.zero_add]
            rw [R.toCSemi.add_comm (R.toCSemi.mul q (R.toCSemi.mul p (R.toCSemi.add V0 (R.neg E)))) (R.neg (R.toCSemi.mul q V))]
            rw [← R.toCSemi.add_assoc (R.toCSemi.mul q V), R.add_neg, R.toCSemi.zero_add]
          rw [hmid]
        change R.le R.toCSemi.zero (rsub R (R.toCSemi.add E (R.toCSemi.mul (R.toCSemi.mul p q) (rsub R V0 E))) V2)
        rw [hid]
        exact nn_add R ho (R.mul_nonneg _ _ nq (sub_nonneg R ih.2))
  intro k
  exact ⟨(inv k).1, (inv k).2, (one_step S C h R (traj S R s W k) (W k) (hW k) (inv k).1).2⟩

/-! ### Emitted CartPole lifted system and verified certificate (`control/lifted_lean_emit.py`) -/

def cartpoleSys : Sys where
  n := 4
  e := 69
  ops :=
    (Ops.cons (Op.relu (Row.cons 0 339247152730564722688 0 (Row.cons 1 326276785803737694208 0 (Row.cons 2 1378605889133637271552 0 (Row.cons 3 342129456492081840128 0 (Row.cons 4 383634630657928331264 0 Row.nil))))))
    (Ops.cons (Op.relu (Row.cons 0 0 339247152730564722688 (Row.cons 1 0 326276785803737694208 (Row.cons 2 0 1378894119509788983296 (Row.cons 3 0 342129456492081840128 (Row.cons 4 383634630657928331264 0 Row.nil))))))
    (Ops.cons (Op.relu (Row.cons 0 305235968344662736896 0 (Row.cons 1 243266437472044711936 0 (Row.cons 2 1163586028524460310528 0 (Row.cons 3 261136720793450840064 0 (Row.cons 4 383634630657928331264 0 Row.nil))))))
    (Ops.cons (Op.relu (Row.cons 0 0 305235968344662736896 (Row.cons 1 0 243266437472044711936 (Row.cons 2 0 1163586028524460310528 (Row.cons 3 0 261136720793450840064 (Row.cons 4 383634630657928331264 0 Row.nil))))))
    (Ops.cons (Op.relu (Row.cons 0 42081634918149914624 0 (Row.cons 1 59663687863404331008 0 (Row.cons 2 817421346766254505984 0 (Row.cons 3 188214435627067768832 0 (Row.cons 4 0 65428295386438565888 Row.nil))))))
    (Ops.cons (Op.relu (Row.cons 0 0 48134472817335861248 (Row.cons 1 0 59951918239556042752 (Row.cons 2 0 817133116390102794240 (Row.cons 3 0 187926205250916057088 (Row.cons 4 0 65716525762590277632 Row.nil))))))
    (Ops.cons (Op.relu (Row.cons 0 176108759828695875584 0 (Row.cons 1 101168862029250822144 0 (Row.cons 2 472697816888807260160 0 (Row.cons 3 217325703618390654976 0 (Row.cons 4 0 65716525762590277632 Row.nil))))))
    (Ops.cons (Op.relu (Row.cons 0 0 176108759828695875584 (Row.cons 1 0 101168862029250822144 (Row.cons 2 0 472697816888807260160 (Row.cons 3 0 217325703618390654976 (Row.cons 4 0 65716525762590277632 Row.nil))))))
    (Ops.cons (Op.inp 0 576460752303423488 576460752303423488 0)
    (Ops.cons (Op.relu (Row.cons 4 2361183241434822606848 0 (Row.cons 5 852585452656763338752 0 (Row.cons 6 0 852585452656763338752 (Row.cons 7 852297222280611627008 0 (Row.cons 8 0 852297222280611627008 (Row.cons 9 157373785378834612224 0 (Row.cons 10 0 157373785378834612224 (Row.cons 11 156220863874227765248 0 (Row.cons 12 0 156220863874227765248 (Row.cons 13 590295810358705651712 0 Row.nil)))))))))))
    (Ops.cons (Op.relu (Row.cons 4 4722366482869645213696 0 (Row.cons 14 0 590295810358705651712 Row.nil)))
    (Ops.cons (Op.mul (Row.cons 2 590295810358705651712 0 Row.nil) (Row.cons 2 590295810358705651712 0 Row.nil))
    (Ops.cons (Op.mul (Row.cons 16 590295810358705651712 0 Row.nil) (Row.cons 2 590295810358705651712 0 Row.nil))
    (Ops.cons (Op.mul (Row.cons 3 590295810358705651712 0 Row.nil) (Row.cons 3 590295810358705651712 0 Row.nil))
    (Ops.cons (Op.mul (Row.cons 2 590295810358705651712 0 (Row.cons 17 0 98382822709768749056 Row.nil)) (Row.cons 18 590295810358705651712 0 Row.nil))
    (Ops.cons (Op.mul (Row.cons 16 590295810358705651712 0 Row.nil) (Row.cons 4 2361183241434822606848 0 (Row.cons 15 0 590295810358705651712 Row.nil)))
    (Ops.cons (Op.mul (Row.cons 16 590295810358705651712 0 Row.nil) (Row.cons 19 590295810358705651712 0 Row.nil))
    (Ops.cons (Op.mul (Row.cons 16 590295810358705651712 0 Row.nil) (Row.cons 2 9312276471198789926912 0 (Row.cons 3 0 43192335176250163200 (Row.cons 4 0 34553901917997335838720 (Row.cons 15 8638475479499333959680 0 (Row.cons 17 0 1552049038826097606656 (Row.cons 19 0 43192335176250163200 (Row.cons 20 4319237739749666979840 0 (Row.cons 21 21596167588125081600 0 Row.nil)))))))))
    Ops.nil))))))))))))))))))
  next :=
    (Rows.cons (Row.cons 0 590295810358705651712 0 (Row.cons 1 18394338600750678016 0 (Row.cons 2 0 413368487215366144 (Row.cons 3 1917291685478400 0 (Row.cons 4 22496043822489796608 0 (Row.cons 15 0 5624010955622449152 (Row.cons 17 68894879275530847 0 (Row.cons 19 28120303042822144 0 (Row.cons 20 0 191729355966382080 (Row.cons 21 0 958645842739200 (Row.cons 22 13101505678671872 0 Row.nil)))))))))))
    (Rows.cons (Row.cons 1 588618835224021696512 0 (Row.cons 2 0 13227791590891716608 (Row.cons 3 61353333935308800 0 (Row.cons 4 719873402319673491456 0 (Row.cons 15 0 179968350579918372864 (Row.cons 17 2204636136816987104 0 (Row.cons 19 899849697370308608 0 (Row.cons 20 0 6135339390924226560 (Row.cons 21 0 30676666967654400 (Row.cons 22 419248181717499904 0 Row.nil))))))))))
    (Rows.cons (Row.cons 2 599389830350110720000 0 (Row.cons 3 18404564058888994816 0 (Row.cons 4 0 33744044841794273280 (Row.cons 15 8436011210448568320 0 (Row.cons 17 0 1515672889478610944 (Row.cons 19 0 42180014820556800 (Row.cons 20 4218005605224284160 0 (Row.cons 21 21090007410278400 0 Row.nil))))))))
    (Rows.cons (Row.cons 2 291008639724962185216 0 (Row.cons 3 588946049884447834112 0 (Row.cons 4 0 1079809434937416744960 (Row.cons 15 269952358734354186240 0 (Row.cons 17 0 48501532463315550208 (Row.cons 19 0 1349760474257817600 (Row.cons 20 134976179367177093120 0 (Row.cons 21 674880237128908800 0 Row.nil))))))))
    Rows.nil))))
  P :=
    (Rows.cons (Row.cons 0 9801984 0 (Row.cons 1 4996352 0 (Row.cons 2 14606848 0 (Row.cons 3 3572480 0 Row.nil))))
    (Rows.cons (Row.cons 0 4996352 0 (Row.cons 1 3449344 0 (Row.cons 2 10136320 0 (Row.cons 3 2495744 0 Row.nil))))
    (Rows.cons (Row.cons 0 14606848 0 (Row.cons 1 10136320 0 (Row.cons 2 33554432 0 (Row.cons 3 7666176 0 Row.nil))))
    (Rows.cons (Row.cons 0 3572480 0 (Row.cons 1 2495744 0 (Row.cons 2 7666176 0 (Row.cons 3 1899008 0 Row.nil))))
    Rows.nil))))
  c := 107374
  eps := 1073
  rn := 31
  m := 5
  safe :=
    (Rows.cons (Row.cons 0 0 590295810358705651712 (Row.cons 4 122642025052553347072 0 Row.nil))
    (Rows.cons (Row.cons 0 590295810358705651712 0 (Row.cons 4 122642025052553347072 0 Row.nil))
    (Rows.cons (Row.cons 1 0 590295810358705651712 (Row.cons 4 523714593467660238848 0 Row.nil))
    (Rows.cons (Row.cons 1 590295810358705651712 0 (Row.cons 4 523714593467660238848 0 Row.nil))
    (Rows.cons (Row.cons 2 0 590295810358705651712 (Row.cons 4 121633218736022355968 0 Row.nil))
    (Rows.cons (Row.cons 2 590295810358705651712 0 (Row.cons 4 121633218736022355968 0 Row.nil))
    (Rows.cons (Row.cons 3 0 590295810358705651712 (Row.cons 4 775627942224256303104 0 Row.nil))
    (Rows.cons (Row.cons 3 590295810358705651712 0 (Row.cons 4 775627942224256303104 0 Row.nil))
    (Rows.cons (Row.cons 4 2361183241434822606848 0 (Row.cons 5 0 852585452656763338752 (Row.cons 6 852585452656763338752 0 (Row.cons 7 0 852297222280611627008 (Row.cons 8 852297222280611627008 0 (Row.cons 9 0 157373785378834612224 (Row.cons 10 157373785378834612224 0 (Row.cons 11 0 156220863874227765248 (Row.cons 12 156220863874227765248 0 (Row.cons 13 0 590295810358705651712 Row.nil))))))))))
    (Rows.cons (Row.cons 4 2361183241434822606848 0 (Row.cons 5 852585452656763338752 0 (Row.cons 6 0 852585452656763338752 (Row.cons 7 852297222280611627008 0 (Row.cons 8 0 852297222280611627008 (Row.cons 9 157373785378834612224 0 (Row.cons 10 0 157373785378834612224 (Row.cons 11 156220863874227765248 0 (Row.cons 12 0 156220863874227765248 (Row.cons 13 590295810358705651712 0 Row.nil))))))))))
    (Rows.cons (Row.cons 15 590295810358705651712 0 Row.nil)
    (Rows.cons (Row.cons 4 4722366482869645213696 0 (Row.cons 15 0 590295810358705651712 Row.nil))
    Rows.nil))))))))))))

private def cartpoleStep0P : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 4504699721502643 39) (Pf.sq 70368744177664 (Row.cons 0 24407 0 (Row.cons 1 13105 0 (Row.cons 2 38312 0 (Row.cons 3 9370 0 (Row.cons 4 198 0 Row.nil))))))) (Pf.add (Pf.sq 70368744177664 (Row.cons 1 6871 0 (Row.cons 2 21367 0 (Row.cons 3 5381 0 (Row.cons 4 298 0 Row.nil))))) (Pf.sq 70368744177664 (Row.cons 2 13822 0 (Row.cons 3 1215 0 (Row.cons 4 409 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 70368744177664 (Row.cons 3 1558 0 (Row.cons 4 584 0 Row.nil))) (Pf.sq 70368744177664 (Row.cons 4 1443 0 Row.nil))) (Pf.add (Pf.sq 2233682243348542289664 (Row.cons 0 1 0 Row.nil)) (Pf.sq 640189556160616704 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1010430862886042112 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 68931292184090880 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 815855219995836416 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 129264531661701459200 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 596240893222416128 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 4809036442915072 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 399412991952420864 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 2291373655820373838080 (Row.cons 2 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 148791875337244160 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 1067634586663518208 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 63594651065080419840 (Row.cons 3 1 0 Row.nil)) (Pf.sq 257057022481006592 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil))))) (Pf.sq 89737627889206806550 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleStep0 : Step := Step.lin (Row.cons 0 339247152730564722688 0 (Row.cons 1 326276785803737694208 0 (Row.cons 2 1378605889133637271552 0 (Row.cons 3 342129456492081840128 0 (Row.cons 4 383634630657928331264 0 Row.nil))))) cartpoleStep0P
private def cartpoleStep1P : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 4504681395551617 40) (Pf.sq 70368744177664 (Row.cons 0 24407 0 (Row.cons 1 13105 0 (Row.cons 2 38312 0 (Row.cons 3 9370 0 (Row.cons 4 0 198 Row.nil))))))) (Pf.add (Pf.sq 70368744177664 (Row.cons 1 6871 0 (Row.cons 2 21367 0 (Row.cons 3 5381 0 (Row.cons 4 0 298 Row.nil))))) (Pf.sq 70368744177664 (Row.cons 2 13822 0 (Row.cons 3 1215 0 (Row.cons 4 0 409 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 70368744177664 (Row.cons 3 1558 0 (Row.cons 4 0 584 Row.nil))) (Pf.sq 70368744177664 (Row.cons 4 1443 0 Row.nil))) (Pf.add (Pf.sq 2233208834480169135360 (Row.cons 0 1 0 Row.nil)) (Pf.sq 731752458221273856 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1278115243978268160 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 3462198662726400 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 815855219995836416 (Row.cons 0 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 128878261664203677440 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 781998597126280448 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 50545918760348416 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 399412991952420864 (Row.cons 1 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 2290734017199924908800 (Row.cons 2 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 8301909404547584 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 779404210511806464 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 63720072114611065344 (Row.cons 3 1 0 Row.nil)) (Pf.sq 257057022481006592 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))))) (Pf.sq 90027825996023984018 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleStep1 : Step := Step.lin (Row.cons 0 0 339247152730564722688 (Row.cons 1 0 326276785803737694208 (Row.cons 2 0 1378894119509788983296 (Row.cons 3 0 342129456492081840128 (Row.cons 4 383634630657928331264 0 Row.nil))))) cartpoleStep1P
private def cartpoleStep2P : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 4605846126904104 41) (Pf.sq 70368744177664 (Row.cons 0 24644 0 (Row.cons 1 13270 0 (Row.cons 2 38796 0 (Row.cons 3 9488 0 (Row.cons 4 176 0 Row.nil))))))) (Pf.add (Pf.sq 70368744177664 (Row.cons 1 6904 0 (Row.cons 2 21529 0 (Row.cons 3 5423 0 (Row.cons 4 162 0 Row.nil))))) (Pf.sq 70368744177664 (Row.cons 2 13875 0 (Row.cons 3 1219 0 (Row.cons 4 448 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 70368744177664 (Row.cons 3 1545 0 (Row.cons 4 398 0 Row.nil))) (Pf.sq 70368744177664 (Row.cons 4 1431 0 Row.nil))) (Pf.add (Pf.sq 2407184751496018065408 (Row.cons 0 1 0 Row.nil)) (Pf.sq 28018654127884288 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1861506353827590144 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 513530034205325312 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 22517998136852480 (Row.cons 0 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 140321760635791095808 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 456000457380481024 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 549253650337384448 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 215046882206941184 (Row.cons 1 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 2466167565837747091456 (Row.cons 2 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 876480691220844544 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 264445740619661312 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 67739225679523233792 (Row.cons 3 1 0 Row.nil)) (Pf.sq 108367866033602560 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))))) (Pf.sq 98715912326662434000 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleStep2 : Step := Step.lin (Row.cons 0 305235968344662736896 0 (Row.cons 1 243266437472044711936 0 (Row.cons 2 1163586028524460310528 0 (Row.cons 3 261136720793450840064 0 (Row.cons 4 383634630657928331264 0 Row.nil))))) cartpoleStep2P
private def cartpoleStep3P : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 4605846126904104 42) (Pf.sq 70368744177664 (Row.cons 0 24644 0 (Row.cons 1 13270 0 (Row.cons 2 38796 0 (Row.cons 3 9488 0 (Row.cons 4 0 176 Row.nil))))))) (Pf.add (Pf.sq 70368744177664 (Row.cons 1 6904 0 (Row.cons 2 21529 0 (Row.cons 3 5423 0 (Row.cons 4 0 162 Row.nil))))) (Pf.sq 70368744177664 (Row.cons 2 13875 0 (Row.cons 3 1219 0 (Row.cons 4 0 448 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 70368744177664 (Row.cons 3 1545 0 (Row.cons 4 0 398 Row.nil))) (Pf.sq 70368744177664 (Row.cons 4 1431 0 Row.nil))) (Pf.add (Pf.sq 2407184751496018065408 (Row.cons 0 1 0 Row.nil)) (Pf.sq 28018654127884288 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1861506353827590144 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 513530034205325312 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 22517998136852480 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 140321760635791095808 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 456000457380481024 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 549253650337384448 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 215046882206941184 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 2466167565837747091456 (Row.cons 2 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 876480691220844544 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 264445740619661312 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 67739225679523233792 (Row.cons 3 1 0 Row.nil)) (Pf.sq 108367866033602560 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil))))) (Pf.sq 98715912326662434000 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleStep3 : Step := Step.lin (Row.cons 0 0 305235968344662736896 (Row.cons 1 0 243266437472044711936 (Row.cons 2 0 1163586028524460310528 (Row.cons 3 0 261136720793450840064 (Row.cons 4 383634630657928331264 0 Row.nil))))) cartpoleStep3P
private def cartpoleStep4P_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 581986062046760729829787800961024 43) (Pf.ez 9893560138185540 0 42)) (Pf.add (Pf.gg 26018792708274500 41 44) (Pf.ez 47081891082190600 0 39))) (Pf.add (Pf.add (Pf.ez 10758244829057934 0 36) (Pf.gg 26009956377991264 35 44)) (Pf.add (Pf.ez 48649300864188208 0 33) (Pf.ez 424302996249222656 0 30)))) (Pf.add (Pf.add (Pf.add (Pf.gg 34324845166733978572892369992854536192 28 44) (Pf.ez 349042117762313792 0 27)) (Pf.add (Pf.ez 253355038074309568 0 24) (Pf.gg 20558249926159738947115905248305086464 22 44))) (Pf.add (Pf.add (Pf.ez 253437126819133728 0 21) (Pf.gg 6 17 18)) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 0 1068501 0 (Row.cons 1 549580 0 (Row.cons 2 1606699 0 (Row.cons 3 392960 0 (Row.cons 4 3169 0 (Row.cons 5 0 634 (Row.cons 6 3019 0 (Row.cons 7 0 621 (Row.cons 8 2807 0 (Row.cons 9 0 3375 (Row.cons 10 3175 0 (Row.cons 11 0 8433 (Row.cons 12 8436 0 Row.nil)))))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 1 320562 0 (Row.cons 2 961820 0 (Row.cons 3 241341 0 (Row.cons 4 3902 0 (Row.cons 5 0 946 (Row.cons 6 4502 0 (Row.cons 7 0 585 (Row.cons 8 2644 0 (Row.cons 9 0 10163 (Row.cons 10 7739 0 (Row.cons 11 0 1690 (Row.cons 12 1690 0 Row.nil))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 2 653067 0 (Row.cons 3 57452 0 (Row.cons 4 6909 0 (Row.cons 5 0 1264 (Row.cons 6 6018 0 (Row.cons 7 0 1483 (Row.cons 8 6706 0 (Row.cons 9 0 83982 (Row.cons 10 68987 0 (Row.cons 11 0 13798 (Row.cons 12 13802 0 Row.nil)))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 3 83265 0 (Row.cons 4 7033 0 (Row.cons 5 0 1602 (Row.cons 6 7620 0 (Row.cons 7 0 1167 (Row.cons 8 5276 0 (Row.cons 9 0 90361 (Row.cons 10 74073 0 (Row.cons 11 0 79326 (Row.cons 12 79351 0 Row.nil)))))))))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 4 106148 0 (Row.cons 5 0 6979 (Row.cons 6 0 64736 (Row.cons 7 0 7638 (Row.cons 8 0 65685 (Row.cons 9 4834 0 (Row.cons 10 28469 0 (Row.cons 11 4386 0 (Row.cons 12 19862 0 (Row.cons 13 20231 0 Row.nil))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 5 41412 0 (Row.cons 6 0 10282 (Row.cons 7 0 1400 (Row.cons 8 0 10557 (Row.cons 9 0 5527 (Row.cons 10 9993 0 (Row.cons 11 0 2918 (Row.cons 12 7006 0 (Row.cons 13 3409 0 Row.nil)))))))))))) (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 6 78890 0 (Row.cons 7 0 6167 (Row.cons 8 0 56556 (Row.cons 9 19090 0 (Row.cons 10 11683 0 (Row.cons 11 12352 0 (Row.cons 12 8075 0 (Row.cons 13 17046 0 Row.nil))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 7 42674 0 (Row.cons 8 0 19823 (Row.cons 9 0 2135 (Row.cons 10 11687 0 (Row.cons 11 0 320 (Row.cons 12 7747 0 (Row.cons 13 6196 0 Row.nil))))))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 8 53500 0 (Row.cons 9 44352 0 (Row.cons 10 37104 0 (Row.cons 11 27827 0 (Row.cons 12 27094 0 (Row.cons 13 45827 0 Row.nil))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 9 241140 0 (Row.cons 10 44166 0 (Row.cons 11 0 40973 (Row.cons 12 28940 0 (Row.cons 13 0 10051 Row.nil))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 10 217399 0 (Row.cons 11 34078 0 (Row.cons 12 0 45877 (Row.cons 13 0 9835 Row.nil))))) (Pf.sq 4951760157141521099596496896 (Row.cons 11 186953 0 (Row.cons 12 44879 0 (Row.cons 13 0 8768 Row.nil))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 12 179479 0 (Row.cons 13 0 9025 Row.nil))) (Pf.sq 4951760157141521099596496896 (Row.cons 13 19922050 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 51202640482420956332044798341117116416 (Row.cons 0 1 0 Row.nil)) (Pf.sq 1054748686892387848629219668000768 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.sq 713377125295237134564301679362048 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 2341740689460521124994801614192640 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil))))))))
private def cartpoleStep4P_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1078828453646597889513518666874880 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 1893036339893786629717549652115456 (Row.cons 0 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 1012797107541212353832859125940224 (Row.cons 0 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 1883303986047663478753803267735552 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2210169250778542093568216823496704 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 1628511035399097753775455554502656 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 2158171596290823627543759202287616 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 629860003619343584416706389344256 (Row.cons 0 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2046194995739865808647756661653504 (Row.cons 0 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 2993346960042126618131159657259991040 (Row.cons 1 1 0 Row.nil))) (Pf.add (Pf.sq 3760561510480566268690264982814720 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 247115409708609560759025769906176 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1226826233136706374404374496542720 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 1049341981610303225935642920747008 (Row.cons 1 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 375648222964592181359022622900224 (Row.cons 1 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 1459762174286795739593298438782976 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1138176567624612939564252198338560 (Row.cons 1 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 1402959623820986849952079678537728 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 864730467922812391859085069254656 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 442016004543716473842082699542528 (Row.cons 1 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 301356146759407390795106277654528 (Row.cons 1 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 52531302866815617558869454907359887360 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 2819341388151357858626194217369600 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 4646011041052878732953917704896512 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2145197121522586320442051082059776 (Row.cons 2 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 1065365706529870543037673548808192 (Row.cons 2 1 0 (Row.cons 6 0 1 Row.nil)))) (Pf.add (Pf.sq 4477470587896134837699319890444288 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 3467456037777038984693468968779776 (Row.cons 2 1 0 (Row.cons 8 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4080828888046480947676731177697280 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 2751236910952510322703530475913216 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 1842708436651902301688582098649088 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 157173152537764642603930822377472 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))))))))
private def cartpoleStep4P_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1453030571104328295175622640789356544 (Row.cons 3 1 0 Row.nil)) (Pf.sq 858869850724898869910899328548864 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 572698702133402469114330119929856 (Row.cons 3 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 413988116146551525248610984787968 (Row.cons 3 1 0 (Row.cons 6 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1168130457919082395253797038325760 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 728881307362714722001362075254784 (Row.cons 3 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 1202547587738422104957773215170560 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 593148413724985431141556963770368 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 535429870231625420413297972215808 (Row.cons 3 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 21371508476376708340786506235904 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2103906149009176831293508926985732096 (Row.cons 4 1 0 Row.nil)) (Pf.sq 77166227953370770569724187115520 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 177386654677911392913281444216832 (Row.cons 4 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 74848277319337407196821429682176 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 164488329881435790464439625449472 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 110013929559281264192473291292672 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 181726469101236031719397386092544 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 154509784322794009873786058309632 (Row.cons 4 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 250265404363767532189303468720128 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 17133090143709663004603879260160 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2913348249455024391965279119321595904 (Row.cons 5 1 0 Row.nil)) (Pf.sq 36791577967561501770001971937280 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil)))) (Pf.add (Pf.sq 98896553858430459401141236006912 (Row.cons 5 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 97713083180873635858337673248768 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 222373645136911429540679482605568 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 265379682101685540290675058147328 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 79604496286207093197113284100096 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 11785189173996820217039662612480 (Row.cons 5 1 0 (Row.cons 12 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 92305761089275094817578298638336 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 2875260109084587519729374178995863552 (Row.cons 6 1 0 Row.nil))) (Pf.add (Pf.sq 39787392862632122035257852559360 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 169137271687482936198917544476672 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))))))))
private def cartpoleStep4P_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 36855950849604341544296726396928 (Row.cons 6 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 94137912347417457624429002489856 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 237837992107664399934719342411776 (Row.cons 6 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 31423869957220092898039369302016 (Row.cons 6 1 0 (Row.cons 12 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 166309816637755127651047944749056 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 3165644093017862137685633206702833664 (Row.cons 7 1 0 Row.nil))) (Pf.add (Pf.sq 277283713519453757014105036685312 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 81758511954563654875437760249856 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 21525301403094192219945972006912 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 78668613616507345709289546186752 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 78198196401578901204827878981632 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 57222540375927417826937118130176 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3117921495313399477434543532771639296 (Row.cons 8 1 0 Row.nil)) (Pf.sq 271301987249626799525792468434944 (Row.cons 8 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 115890994717740159814956413353984 (Row.cons 8 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 128295153911379670169445638078464 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 163442747506770186934381573046272 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 27571400554963989482553294716928 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 125221107356569307174439357570904752128 (Row.cons 9 1 0 Row.nil)) (Pf.sq 263735697729514555285609021177856 (Row.cons 9 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 810310983874795654259070348558336 (Row.cons 9 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 817505891383122284416784058548224 (Row.cons 9 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 219090628152726601051647005163520 (Row.cons 9 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 104618008848684470765783300043886821376 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 126463002653237307362594934226944 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 119089831779253582445295750348800 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 411377378574846148391178172628992 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 74772457360051399205333677363861389312 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 229400192799895247981006911700992 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 206458687991858580726576341581824 (Row.cons 11 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 76208562057748322876105673352207663104 (Row.cons 12 1 0 Row.nil)) (Pf.sq 111335375373169960403327636209664 (Row.cons 12 1 0 (Row.cons 13 0 1 Row.nil))))))))
private def cartpoleStep4P_c4 : Pf := (Pf.sq 2216079285174703308434337910085140017577984 (Row.cons 13 1 0 Row.nil))
private def cartpoleStep4P : Prf := ⟨54, 142, 14, (Pf.add (Pf.add (Pf.add cartpoleStep4P_c0 cartpoleStep4P_c1) (Pf.add cartpoleStep4P_c2 cartpoleStep4P_c3)) cartpoleStep4P_c4)⟩
private def cartpoleStep4 : Step := Step.lin (Row.cons 4 2361183241434822606848 0 (Row.cons 5 852585452656763338752 0 (Row.cons 6 0 852585452656763338752 (Row.cons 7 852297222280611627008 0 (Row.cons 8 0 852297222280611627008 (Row.cons 9 157373785378834612224 0 (Row.cons 10 0 157373785378834612224 (Row.cons 11 156220863874227765248 0 (Row.cons 12 0 156220863874227765248 (Row.cons 13 590295810358705651712 0 Row.nil)))))))))) cartpoleStep4P
private def cartpoleStep5P_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 566326926547215956359948724600832 44) (Pf.ez 48551247656396600 0 43)) (Pf.add (Pf.ez 29825284321398496 0 40) (Pf.gg 40037452175659584 39 45))) (Pf.add (Pf.add (Pf.ez 50132264903587648 0 37) (Pf.ez 36113404244872176 0 34)) (Pf.add (Pf.gg 43574003430168072 33 45) (Pf.ez 397813415302513856 0 31)))) (Pf.add (Pf.add (Pf.add (Pf.ez 337667847691635648 0 28) (Pf.gg 28568378522688685514671113520596123648 26 45)) (Pf.add (Pf.ez 236974625306076768 0 25) (Pf.ez 246518965941911808 0 22))) (Pf.add (Pf.add (Pf.gg 20603543086384447342074455540700807168 20 45) (Pf.gg 6 18 19)) (Pf.add (Pf.ez 4495221162228528 0 17) (Pf.sq 77371252455336267181195264 (Row.cons 0 8433349 0 (Row.cons 1 4336512 0 (Row.cons 2 12677804 0 (Row.cons 3 3100683 0 (Row.cons 4 0 41200 (Row.cons 5 0 25243 (Row.cons 6 15507 0 (Row.cons 7 0 23452 (Row.cons 8 16894 0 (Row.cons 9 0 25656 (Row.cons 10 24910 0 (Row.cons 11 0 63959 (Row.cons 12 66535 0 Row.nil)))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 1 2530971 0 (Row.cons 2 7592501 0 (Row.cons 3 1905083 0 (Row.cons 4 0 50249 (Row.cons 5 0 37644 (Row.cons 6 23125 0 (Row.cons 7 0 22096 (Row.cons 8 15917 0 (Row.cons 9 0 77247 (Row.cons 10 60698 0 (Row.cons 11 0 12842 (Row.cons 12 13359 0 Row.nil))))))))))))) (Pf.sq 77371252455336267181195264 (Row.cons 2 5156632 0 (Row.cons 3 453626 0 (Row.cons 4 0 90177 (Row.cons 5 0 50276 (Row.cons 6 30906 0 (Row.cons 7 0 56017 (Row.cons 8 40352 0 (Row.cons 9 0 638228 (Row.cons 10 540959 0 (Row.cons 11 0 104608 (Row.cons 12 108821 0 Row.nil))))))))))))) (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 3 657830 0 (Row.cons 4 0 90794 (Row.cons 5 0 63692 (Row.cons 6 39111 0 (Row.cons 7 0 44054 (Row.cons 8 31735 0 (Row.cons 9 0 686343 (Row.cons 10 580535 0 (Row.cons 11 0 601060 (Row.cons 12 625269 0 Row.nil))))))))))) (Pf.sq 77371252455336267181195264 (Row.cons 4 1464348 0 (Row.cons 5 0 173444 (Row.cons 6 0 304031 (Row.cons 7 0 177350 (Row.cons 8 0 343833 (Row.cons 9 144501 0 (Row.cons 10 15798 0 (Row.cons 11 91503 0 (Row.cons 12 8937 0 (Row.cons 14 0 187539 Row.nil))))))))))))) (Pf.add (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 5 816374 0 (Row.cons 6 0 58093 (Row.cons 7 0 46310 (Row.cons 8 0 66832 (Row.cons 9 0 66507 (Row.cons 10 85532 0 (Row.cons 11 0 36465 (Row.cons 12 60056 0 (Row.cons 14 0 100520 Row.nil)))))))))) (Pf.sq 77371252455336267181195264 (Row.cons 6 566463 0 (Row.cons 7 0 92294 (Row.cons 8 0 196900 (Row.cons 9 156801 0 (Row.cons 10 0 55507 (Row.cons 11 94854 0 (Row.cons 12 0 40520 (Row.cons 14 0 23519 Row.nil)))))))))) (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 7 823386 0 (Row.cons 8 0 94536 (Row.cons 9 0 37986 (Row.cons 10 72193 0 (Row.cons 11 0 13152 (Row.cons 12 43872 0 (Row.cons 14 0 108823 Row.nil)))))))) (Pf.sq 77371252455336267181195264 (Row.cons 8 582501 0 (Row.cons 9 208962 0 (Row.cons 10 0 59391 (Row.cons 11 121955 0 (Row.cons 12 0 38309 (Row.cons 14 0 62834 Row.nil)))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 9 1887175 0 (Row.cons 10 411351 0 (Row.cons 11 0 285312 (Row.cons 12 275580 0 (Row.cons 14 12693 0 Row.nil)))))) (Pf.sq 77371252455336267181195264 (Row.cons 10 1747194 0 (Row.cons 11 309292 0 (Row.cons 12 0 315166 (Row.cons 14 10475 0 Row.nil)))))) (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 11 1454601 0 (Row.cons 12 397500 0 (Row.cons 14 9118 0 Row.nil)))) (Pf.sq 77371252455336267181195264 (Row.cons 12 1442865 0 (Row.cons 14 9968 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 13 164291586 0 (Row.cons 14 0 209 Row.nil))) (Pf.sq 77371252455336267181195264 (Row.cons 14 74312 0 Row.nil))) (Pf.add (Pf.sq 48375570836331379376096189487394062336 (Row.cons 0 1 0 Row.nil)) (Pf.sq 93596064601887456493802008608768 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil))))))))
private def cartpoleStep5P_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 239259902333601169484510614519808 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 239132769846138972615169988886528 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 4725506180445325465059271376896 (Row.cons 0 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 154036333970134471248086457909248 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 155711113511338329956792825544704 (Row.cons 0 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 230836954676851205359521564196864 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 204381885034174870279734729637888 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 130349141739106305458128109436928 (Row.cons 0 1 0 (Row.cons 9 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 280637365533306932616446718509056 (Row.cons 0 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 138253809220820452852654132953088 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 143403397617448247101459489882112 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 2837154783518304095996967336452030464 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 71688624456486382097453260210176 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 90961330492241322241881211404288 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 76522840284752557882634919739392 (Row.cons 1 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 34348210939826258979760698818560 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 71060844174604406777481430827008 (Row.cons 1 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 85418484964600261659951399698432 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 55654355834807867799006980603904 (Row.cons 1 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 32171915514960241535997991452672 (Row.cons 1 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 151198862984487990496430911389696 (Row.cons 1 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 65309435182151599338931284344832 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 111142009428440862428002806398976 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 49631952427578014211877001442669625344 (Row.cons 2 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 463826768233526511890510880178176 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 185003009987336308662572156977152 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 273184071852371664327806730371072 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 173553909557948023895203736715264 (Row.cons 2 1 0 (Row.cons 6 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 296952709472609452455995614691328 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 23373089635008830572375551508480 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 125551875301504199387610995490816 (Row.cons 2 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 248905203200732400117824507346944 (Row.cons 2 1 0 (Row.cons 10 0 1 Row.nil))))))))
private def cartpoleStep5P_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 254008767624528995171135341461504 (Row.cons 2 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 461686166038938095088223530254336 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 1383169991070330943636317886388109312 (Row.cons 3 1 0 Row.nil)) (Pf.sq 56041263023393683364401576411136 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 60481435212789349613160783413248 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 37222896316682640617003758387200 (Row.cons 3 1 0 (Row.cons 6 0 1 Row.nil)))) (Pf.add (Pf.sq 52815841849464284781241614467072 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 21323367293546992295652251140096 (Row.cons 3 1 0 (Row.cons 8 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 14839127732733907204305737220096 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 103229767688052085977458669518848 (Row.cons 3 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 60602992427649350311628184223744 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 59157173058678331237161035104256 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1994644674551771524171519804789751808 (Row.cons 4 1 0 Row.nil)) (Pf.sq 33457374117941535091753343778816 (Row.cons 4 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 6266435495563292213624463949824 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 32732490330823862994695180255232 (Row.cons 4 1 0 (Row.cons 7 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 47139687513196083778568140619776 (Row.cons 4 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 29485816694106848971226882244608 (Row.cons 4 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 22822026712449534585574709526528 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 22174396887441608989606450036736 (Row.cons 4 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 16509615628389008990712847400960 (Row.cons 4 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 11071248850942958259326634950656 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 2757251281209790435007463363434250240 (Row.cons 5 1 0 Row.nil)) (Pf.sq 8556254695278271778766840659968 (Row.cons 5 1 0 (Row.cons 6 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 605043194200729609356946964480 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 17495342347705547407546235486208 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 16456710654745113356905870262272 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 29083080085436349470739487784960 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 15657697730638855725725666770944 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 4567147661186044515438775238656 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 21589078377135373163379304693760 (Row.cons 5 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2718871328788851747824461488035201024 (Row.cons 6 1 0 Row.nil)))))))
private def cartpoleStep5P_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 11682904378250865671826122473472 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 12370038471306707060662317613056 (Row.cons 6 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 3684805898185389724504424448000 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 34824491245137032513187263545344 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2946529407256571063061459238912 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 18275863542474979670870133309440 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 11174288826627468910652972597248 (Row.cons 6 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 2998099557039336604890717675965120512 (Row.cons 7 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 37941314779047798700314533560320 (Row.cons 7 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 4746881080639790664100691836928 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 19743983057814985340633313443840 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 26598070199075859241413858295808 (Row.cons 7 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 14498985853867739788420086497280 (Row.cons 7 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 29706732070051829650935655694336 (Row.cons 7 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 2952865369743356149596925940979466240 (Row.cons 8 1 0 Row.nil)) (Pf.sq 18625194747310822917193229926400 (Row.cons 8 1 0 (Row.cons 9 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 3172376093173697626963368214528 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 4768545031327284818911426510848 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8502017447307081055472822779904 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 13089011838947161522025718087680 (Row.cons 8 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 118276557683266506475543061234928582656 (Row.cons 9 1 0 Row.nil)) (Pf.sq 14811101486272566290229028192256 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 42560069065621552505963166040064 (Row.cons 9 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 65851678791018616369388644728832 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 79661932101879038426181166694400 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 98814303221259633662421330647056384000 (Row.cons 10 1 0 Row.nil))) (Pf.add (Pf.sq 85793345398856985872669912072192 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 3455786990917594373648086466560 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 29706873469081356175573719711744 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 70623717142638619811915295739802025984 (Row.cons 11 1 0 Row.nil))) (Pf.add (Pf.sq 11530715124671219234280711389184 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 21937575601056082162426769833984 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil))))))))
private def cartpoleStep5P_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.sq 71978465145659652108436600585229172736 (Row.cons 12 1 0 Row.nil)) (Pf.sq 5580438789713725295771500150784 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 2093006134536551554624800112667362364227584 (Row.cons 13 1 0 Row.nil)) (Pf.sq 3181948629668627735890518815539200 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.sq 73743769042311790489141442598928384 (Row.cons 14 1 0 Row.nil)))
private def cartpoleStep5P : Prf := ⟨54, 142, 15, (Pf.add (Pf.add (Pf.add cartpoleStep5P_c0 cartpoleStep5P_c1) (Pf.add cartpoleStep5P_c2 cartpoleStep5P_c3)) cartpoleStep5P_c4)⟩
private def cartpoleStep5 : Step := Step.lin (Row.cons 4 4722366482869645213696 0 (Row.cons 14 0 590295810358705651712 Row.nil)) cartpoleStep5P
private def cartpoleStep6P1 : Prf := ⟨0, 78, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 1173872389973460 45) (Pf.sq 274877906944 (Row.cons 0 204165 0 (Row.cons 1 104509 0 (Row.cons 2 305531 0 (Row.cons 3 74726 0 Row.nil)))))) (Pf.add (Pf.sq 274877906944 (Row.cons 1 61629 0 (Row.cons 2 184276 0 (Row.cons 3 46223 0 Row.nil)))) (Pf.sq 274877906944 (Row.cons 2 125726 0 (Row.cons 3 11054 0 (Row.cons 4 17081 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 274877906944 (Row.cons 3 16188 0 (Row.cons 4 0 11664 Row.nil))) (Pf.sq 274877906944 (Row.cons 4 4166 0 Row.nil))) (Pf.add (Pf.sq 48374956659457059840 (Row.cons 0 1 0 Row.nil)) (Pf.sq 12223184838097920 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 39013196798699520 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 20951892530856960 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 2751495945183210496 (Row.cons 1 1 0 Row.nil)) (Pf.sq 27057573298660352 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 23351972332411904 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 49678539226415660032 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 25913083272558592 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 11588302800945152 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 1296086920405184512 (Row.cons 3 1 0 Row.nil)) (Pf.sq 950527802212352 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.sq 1978199432047575784 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleStep6P2 : Prf := ⟨0, 78, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 1173872389973460 45) (Pf.sq 274877906944 (Row.cons 0 204165 0 (Row.cons 1 104509 0 (Row.cons 2 305531 0 (Row.cons 3 74726 0 Row.nil)))))) (Pf.add (Pf.sq 274877906944 (Row.cons 1 61629 0 (Row.cons 2 184276 0 (Row.cons 3 46223 0 Row.nil)))) (Pf.sq 274877906944 (Row.cons 2 125726 0 (Row.cons 3 11054 0 (Row.cons 4 0 17081 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 274877906944 (Row.cons 3 16188 0 (Row.cons 4 11664 0 Row.nil))) (Pf.sq 274877906944 (Row.cons 4 4166 0 Row.nil))) (Pf.add (Pf.sq 48374956659457059840 (Row.cons 0 1 0 Row.nil)) (Pf.sq 12223184838097920 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 39013196798699520 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 20951892530856960 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 2751495945183210496 (Row.cons 1 1 0 Row.nil)) (Pf.sq 27057573298660352 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 23351972332411904 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 49678539226415660032 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 25913083272558592 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 11588302800945152 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 1296086920405184512 (Row.cons 3 1 0 Row.nil)) (Pf.sq 950527802212352 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.sq 1978199432047575784 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleStep6 : Step := Step.rng 12 0 125200069640899788800 125200069640899788800 0 cartpoleStep6P1 cartpoleStep6P2
private def cartpoleStep7P1_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 631929199912280615472022107055485956645176737237460618935186239037716920532992 48) (Pf.ez 12125896103076503440364310006368685111599115153780953166381056 0 47)) (Pf.add (Pf.ez 11224077707526427400138031037428171499722096476353167362097152 0 44) (Pf.ez 13039650398283141878731286467679973601933440912613108374044672 0 41))) (Pf.add (Pf.add (Pf.ez 21162006555906593083685602144076072735505351349417836743229440 0 38) (Pf.gg 6111429778548006229867657429637278763017903847108368700276736 37 49)) (Pf.add (Pf.ez 466308430071083390267148619135017771487928415302266176298549248 0 35) (Pf.gg 4661028234552343198036939701914121523444807147501091940497048145292775363180494848 33 49)))) (Pf.add (Pf.add (Pf.add (Pf.ez 389484558649816008425557796832540852903110632062658621042851840 0 32) (Pf.ez 278811384234280761213216034617830468573120351235509885157244928 0 29)) (Pf.add (Pf.ez 283929454144065390452002440519868947553889933465278646897868800 0 26) (Pf.gg 6973787705610909427213681825418987825801461760 22 23))) (Pf.add (Pf.add (Pf.ez 599977156177343941989310631201559141862035047447061956919296 0 21) (Pf.gg 2371165523524258968982583846475533331456577709314124745277440 20 49)) (Pf.add (Pf.ez 296145990119394482133401183898888076828910907918616560140288 0 18) (Pf.ez 178406837067321830762997571295280702219616256 0 15))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 5424 2) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 29821806 0 (Row.cons 1 15340112 0 (Row.cons 2 44846856 0 (Row.cons 3 10968451 0 (Row.cons 4 0 9063 (Row.cons 5 0 19987 (Row.cons 6 18500 0 (Row.cons 7 0 19338 (Row.cons 8 31383 0 (Row.cons 9 0 95340 (Row.cons 10 91086 0 (Row.cons 11 0 238560 (Row.cons 12 242940 0 Row.nil))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 8945848 0 (Row.cons 2 26843008 0 (Row.cons 3 6735524 0 (Row.cons 4 0 8538 (Row.cons 5 0 29807 (Row.cons 6 27590 0 (Row.cons 7 0 18217 (Row.cons 8 29564 0 (Row.cons 9 0 287126 (Row.cons 10 222000 0 (Row.cons 11 0 47776 (Row.cons 12 48653 0 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 98801020 0 (Row.cons 3 295733 0 (Row.cons 4 0 3995 (Row.cons 5 0 7345 (Row.cons 6 6803 0 (Row.cons 7 0 8524 (Row.cons 8 13833 0 (Row.cons 9 0 437699 (Row.cons 10 365067 0 (Row.cons 11 0 72009 (Row.cons 12 73331 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 2807149 0 (Row.cons 4 0 26053 (Row.cons 5 0 63744 (Row.cons 6 59002 0 (Row.cons 7 0 55589 (Row.cons 8 90215 0 (Row.cons 9 0 3422467 (Row.cons 10 2850889 0 (Row.cons 11 0 2073144 (Row.cons 12 2111201 0 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 2539236 0 (Row.cons 5 0 150924 (Row.cons 6 0 360281 (Row.cons 7 0 170842 (Row.cons 8 0 783254 (Row.cons 9 1459133 0 (Row.cons 10 1470108 0 (Row.cons 11 1044238 0 (Row.cons 12 1066360 0 (Row.cons 13 79867 0 (Row.cons 14 0 160703 (Row.cons 15 0 79800 (Row.cons 16 0 17407 Row.nil))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1257838 0 (Row.cons 6 0 39251 (Row.cons 7 0 24105 (Row.cons 8 0 88128 (Row.cons 9 0 9239 (Row.cons 10 329708 0 (Row.cons 11 14890 0 (Row.cons 12 240380 0 (Row.cons 13 9583 0 (Row.cons 14 0 78206 (Row.cons 15 0 9575 (Row.cons 16 0 2089 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 1151774 0 (Row.cons 7 0 50617 (Row.cons 8 0 253925 (Row.cons 9 642429 0 (Row.cons 10 316113 0 (Row.cons 11 438754 0 (Row.cons 12 228103 0 (Row.cons 13 25310 0 (Row.cons 14 11416 0 (Row.cons 15 0 25288 (Row.cons 16 0 5516 Row.nil))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 1299961 0 (Row.cons 8 0 109628 (Row.cons 9 61941 0 (Row.cons 10 340394 0 (Row.cons 11 61253 0 (Row.cons 12 248536 0 (Row.cons 13 11659 0 (Row.cons 14 0 79120 (Row.cons 15 0 11650 (Row.cons 16 0 2541 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 1554097 0 (Row.cons 9 1054162 0 (Row.cons 10 660478 0 (Row.cons 11 729855 0 (Row.cons 12 476833 0 (Row.cons 13 45754 0 (Row.cons 14 0 41469 (Row.cons 15 0 45715 (Row.cons 16 0 9972 Row.nil))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 6649648 0 (Row.cons 10 1041685 0 (Row.cons 11 0 1465016 (Row.cons 12 763410 0 (Row.cons 13 0 27319 (Row.cons 14 39305 0 (Row.cons 15 27296 0 (Row.cons 16 5954 0 Row.nil))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 6138233 0 (Row.cons 11 865617 0 (Row.cons 12 0 1464965 (Row.cons 13 0 21880 (Row.cons 14 46509 0 (Row.cons 15 21862 0 (Row.cons 16 4769 0 Row.nil)))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 5170706 0 (Row.cons 12 1015036 0 (Row.cons 13 0 28978 (Row.cons 14 39226 0 (Row.cons 15 28954 0 (Row.cons 16 6316 0 Row.nil))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 5161590 0 (Row.cons 13 0 19324 (Row.cons 14 46283 0 (Row.cons 15 19308 0 (Row.cons 16 4212 0 Row.nil))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 593406117 0 (Row.cons 14 0 52 (Row.cons 15 20 0 (Row.cons 16 4 0 Row.nil))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 205462 0 (Row.cons 15 24862 0 (Row.cons 16 0 21468 Row.nil)))))))))
private def cartpoleStep7P1_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 160072 0 (Row.cons 16 0 12690 Row.nil))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 436614648 0 Row.nil))) (Pf.add (Pf.sq 56159205023847939268105718831168226565037072626849775036091932667973035981063323648 (Row.cons 0 1 0 Row.nil)) (Pf.sq 103321546514278111589782897182362051595699983877830243758185441210031384035328 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 70643591215442914822519096548346401031867124943744384907902056706311286947840 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 23330672974233346791468726359288544600953504502477487508649732416322578415616 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 58500829978781068546415498400585194109029474238794577660308691737527260807168 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 99392000586603934017369128886608184279221424373027104676151756518302347689984 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 19402923801733918364891177836874578243950806319519412040953111863350395928576 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 25974220856015789451566472556873906356279515380680235927391454717233464344576 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 76771081525343576590414581988148917651074560564726563282088934205411276357632 (Row.cons 0 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 99908745903490940762163469628597760945159439657174076497132931577181359833088 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 81966625797367934041794558940970809889921736856995791362100662484315651702784 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 101814459818038663359100648440867630078928307018691241795330864676141522747392 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 63968906008015269584902154363166567061690419333018151768724863997513553674240 (Row.cons 0 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3294069852787921541745302946350432524004938423271882127062348450134116635387101184 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 94950231396496337998865760205985701226895745328116715671724614227680858996736 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 13417256684613920910581988134576851852045988906835224197622743281091211165696 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 20686183897190266255629107963601210525663351482834738999290670641809526358016 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 39488953864215740194789187964767952284587444961464732124284949359688608120832 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 34046005266827585341164557316394120326420962858266740647600586666131792592896 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 27178678820731184607438226292452661105713204505575513207981647142254144389120 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 36237738421880993250266346698658477688465796410666027609944352149359780954112 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 30732776319569006986850384278517305555627483545449152538754257256980575944704 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 28978324097669033653628827303489385759780052196124177060719413506115379396608 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 48985691525641970230049326325451905101345015926292320972726287765001998434304 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 35618095213030088899624511305582649653216197146427131985422113177171241467904 (Row.cons 1 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 57618054996540605210877815680503559347480000775954274134080050688939582131342934016 (Row.cons 2 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 156906963044028315340013086586757544171082885037783230939354530624266280370176 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 10110290810746625604260220331058870645033809612186353529133249737240436801536 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 282429000880692256740961283665584602031626042120853167669056540683286217752576 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 278240595851935354053491712453673243471290988775268816709862802793558664282112 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil))))))))
private def cartpoleStep7P1_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 233757028886298225471627562585740063500724541427592684638247656659865942622208 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 247117883104303438829197795273078469594333512198570603897779559789597451878400 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 96245929205139114463822610840270353311276525122382926527619061949723108704256 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 84557496740917972344662342179582341936314201286245795383176105607036743450624 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 8179043102260082216429190221451206794932989617661342621900275966681628540928 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 359870437310072699868791132473765801695287265264489917165280422463237745803264 (Row.cons 2 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 1606877217065592526644416411388731092545880566077378560753194585045577012739047424 (Row.cons 3 1 0 Row.nil)) (Pf.sq 20459329016140857930279893345308866535312937738373464440575641816874700767232 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 35976869091194952811797486780019978296149857254511162169091844806851740827648 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 33737888933487626520634626876700242881763064413188153367625039350839675715584 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 27082950176369091701753167609840640318588425468576285049694285385850941341696 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 19434280546914468144043638683413830035407754531223980878806414868536027512832 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 31370296583083867824936332490868816396085437116826616780996702492613943492608 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 15348766588715230778508338490007075936538913769899677456461088977726264573952 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 36162783909165145141162994564557159113866253594593000302643256719704458264576 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 40493517376378117369394001933769761349466224278093569282070721046378304241664 (Row.cons 3 1 0 (Row.cons 12 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2316086710597126423731694580208884123263953125334810471349292867110444089007407104 (Row.cons 4 1 0 Row.nil)) (Pf.sq 4184126524818658924450990056544765696302869020295295324913860973367767597056 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 3183504298157729185016106075670888927309601112310249011510301258418241929216 (Row.cons 4 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 3444106830480630999809351391816646443758651123451935979855405618889320562688 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 5677074219312213752612634885787944416284560012702223556118310540372871217152 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 4003049060024065163269473938840068317312881669154688270731521169030060703744 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 2413119061473781198281410937458227064385051776198658061324420486742228860928 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 2776185399270937860164825607408286408339575407794087795791517213226390519808 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1675556749730766923219315774084498860892953596786109738350809977714001313792 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 6897922873253005983449527542072204674184476686254229258300771424224703152128 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 1154688215972774289314679986720634744586617579312805858517832394091245076480 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 1907402274717882931679483203830495282133613496034716647490723231505106075648 (Row.cons 4 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 573949226199103284563074297506957436625834222125689345927315514451149455360 (Row.cons 4 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 3201071730565320108702406580424081191491715829298306293852445885675207292365045760 (Row.cons 5 1 0 Row.nil))) (Pf.add (Pf.sq 3617571052909314380875289589480089721978606121090024624048102559477072396288 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 3107587211852266041494160609304715757246088776918410420714033319532094816256 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil))))))))
private def cartpoleStep7P1_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2380536546442307680434421122504867065008531604463065389833547530224405577728 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 8328275200955052207223432986206926120243681136737255922635621518140596289536 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 10379543232684675670486916776034280854966675234356016510695475342695985053696 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 1291323643230861275192830256587893739179054939802051494857463444797072080896 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 7403434288738769869143388265905942432589780083357451953857288109627266826240 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 99702627725736484473282483186453909686108720211973404175877824937004630016 (Row.cons 5 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 1757383329763997286632486552855126138889021585559675706872579654977515945984 (Row.cons 5 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 439296154973219385070222210633932670048513086078645104236094666844825190400 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 3378501461202836041842337081166675837331152157403014604163827882888888582144 (Row.cons 5 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 3156435540117528886152049100128254207076700999331036240167428971093200478354276352 (Row.cons 6 1 0 Row.nil))) (Pf.add (Pf.sq 1957204130769214869404535502180381154831537933437050389699543781909228158976 (Row.cons 6 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 2338718865327103654446353936735330567792130335200685017695817795952405643264 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 14508098879871323022492513385289774710368404110418620044128145708130485927936 (Row.cons 6 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 5797570457499275439902006445650635535440718303257707262134847785854765629440 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 6018136467250008277420846373497284714850150843790328475664731734998943531008 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 4274617305123776053439078347568862545051951695240645424099574865582765375488 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 4796575676092506020991406629165287148944471713478975248106851085056034734080 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 1855229387722447109446949086714627528728420957458135277065118760898318565376 (Row.cons 6 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 1319703624208864073486761972693576867839533899895616124372291744405334786048 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 1527508304964381158562635036950875827187384339938694293161680186259707789312 (Row.cons 6 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3481048034085712490195601599306184545961855332345516067976491107147369319512408064 (Row.cons 7 1 0 Row.nil)) (Pf.sq 3612677714749439871149998347573735310932818284828755819980492329802398695424 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 8870938810964153866138065535390181800493554481892096906308385310285263536128 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 7344562392400646360036569798400719405480372123824838556541751777998258831360 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6096126200968741648218859114741015102462848375175853843738068258727875575808 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 7790201252266566273227444549672084661919687779048908246022040804604755574784 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 3500565747092173952986908173346907309483202470684820060778432286311002931200 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 3090436746172207094933750557255238758666108225290634445206915171088242573312 (Row.cons 7 1 0 (Row.cons 14 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3768208568674365226099840570930148079503804025516615481001079813185715830784 (Row.cons 7 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 1411476145382138200168281921394274475280776295898565754396287829009194024960 (Row.cons 7 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 3428036893592327659782968054177965745269903010356716572640074920813682379773181952 (Row.cons 8 1 0 Row.nil)) (Pf.sq 46897366426441880935619166084172387949405285465897776642329352100716216320 (Row.cons 8 1 0 (Row.cons 9 0 1 Row.nil))))))))
private def cartpoleStep7P1_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 9498438687068005135127846103632546677604956858532856281517206850188871729152 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 218288433456291951468986458412097761010123674571804985966680316150324133888 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8151569789238173402573740931865047437584575393722777515663795410438662914048 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3324529804770933833024597290323669498292984485240642181302456943458778087424 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1993120444766197358902980655419389385616733050360157646250148833717590687744 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2567760219591695304296163744780855934457172837551131465915441324843409080320 (Row.cons 8 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 265482574975645826647465318998348061053984357723506089230881656792663719936 (Row.cons 8 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 137303819383831904516047158777376936228226107399615775847270322752195487262358634496 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 11860395732344752617846492863356163990095490077642838990744256865202809602048 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 7934661705051239563862241424625405081664941940945406607008147599133098639360 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 16183663447467055355423198804998217287561769640028313469671172364039136215040 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 3316420252813454920574361452185493993386354432198341977100140977495813914624 (Row.cons 9 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 8582905514819693426362765981030481673334321080431674431779272600703897436160 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 474847050405537579139298638080521628154088748394294765381736829121615364096 (Row.cons 9 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 6608953561520667699880411214331647201681775576244002246332864458653058465792 (Row.cons 9 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 114711186233868173039454696770633489825208526379482622509814357352460299202834989056 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 17134137445615317847409776208571697847746074112130758254115379387519656263680 (Row.cons 10 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 1086141626087124604356182399558260049503135921168398072959036762147742810112 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 4410678332604405227944567124637791824821572857518012424648048868130744696832 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 18532420167836242330850767764716591674313855158399369961840711556362496114688 (Row.cons 10 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 21420894922563098502550952291702305680568887308053451388165485133212084600832 (Row.cons 10 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 10964259183184772234558389292686390451298333186478291659648844394936261410816 (Row.cons 10 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 81985222856674069728833987513972080606668823670551903402161831093140474886375866368 (Row.cons 11 1 0 Row.nil)) (Pf.sq 11092728289683931788897699838306815003070258128886271234986639620838061506560 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 13796791097878393937431912576611779913187887917528795664979985636577282883584 (Row.cons 11 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 17696062278407275508901933723996545068490664226163641654288364865514553475072 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 5311342427367880221077227895153219092315537676168303529323647954288105226240 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 10492255652274112367699513774021126957630654294980531093527834525794851356672 (Row.cons 11 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 83557940005055430807197306856687799023726137538772087664812928616646517054913904640 (Row.cons 12 1 0 Row.nil)) (Pf.sq 544810053122953524252524758256423835165585640045185973891419337178268827648 (Row.cons 12 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 4381561416038332300278585327024868691980755905027710696147055097688929337344 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 6946159084532161065406898516250778111237631858406302992644995067179444469760 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil))))))))
private def cartpoleStep7P1_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 10368983560774086107892141599564997006024425037628595819266076680633572130816 (Row.cons 12 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 2429703025823480868694426066514808996395089700697987564868320304131110171091443721961472 (Row.cons 13 1 0 Row.nil))) (Pf.add (Pf.sq 1520787885113709677368861984180370194893101812008923443936392487283528730411008 (Row.cons 13 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 685281206796479360740855107669521924597992179091353213233616975592440989745152 (Row.cons 13 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1335863628469854330789521845155479199483844667134087837756851819636334738276352 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 87971624800920730382886064410982479316292848548529766986293543641396283860582400 (Row.cons 14 1 0 Row.nil))) (Pf.add (Pf.sq 343302209992200883491577866884931734044044934932985790638643275313233002496 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 55448630150115389468250828597533622484992209482416885584175719614003544064 (Row.cons 14 1 0 (Row.cons 16 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 86630411462731086215585238917353468465703976409549435068485542823697291681988608 (Row.cons 15 1 0 Row.nil)) (Pf.sq 206921257223127892911081415506927500089936698094640359310327638753726693376 (Row.cons 15 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.sq 1433368346993414087983699838165748655638363915163229355676245638799820525323813912576 (Row.cons 16 1 0 Row.nil))))
private def cartpoleStep7P1 : Prf := ⟨216, 292, 17, (Pf.add (Pf.add (Pf.add cartpoleStep7P1_c0 cartpoleStep7P1_c1) (Pf.add cartpoleStep7P1_c2 cartpoleStep7P1_c3)) (Pf.add cartpoleStep7P1_c4 cartpoleStep7P1_c5))⟩
private def cartpoleStep7P2_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 12134455934531970942688836240823127707187451234577966085893365917745968748429312 48) (Pf.ez 11546561097986138836522880404037277606578105071728300182732800 0 47)) (Pf.add (Pf.gg 3274484797258228093918969599242383050584163010375307472404480 46 49) (Pf.ez 11425029551746692962752429037658023783495418690108938914889728 0 44))) (Pf.add (Pf.add (Pf.gg 3305969743099060866082622264663678157366608546716249371967488 43 49) (Pf.ez 8558373533836105151734604089562313353739069432175986321915904 0 41)) (Pf.add (Pf.gg 965062447640071767394063696995552187731417877922488313184256 40 49) (Pf.ez 8452121757402403438065729297344471798525680798653116206546944 0 38)))) (Pf.add (Pf.add (Pf.add (Pf.gg 1017341288690452159432178574008919524478331821977680826335232 37 49) (Pf.ez 277764110574076201367757742865483752536831585147170823149191168 0 35)) (Pf.add (Pf.gg 18160853090405892161729192326500122342975040962326725681561271062083461731080732672 33 49) (Pf.ez 232126998493848554069999411670078375190691754509894618550632448 0 32))) (Pf.add (Pf.add (Pf.gg 15266123855909492246533236032922777855542647229573650130633491174719405960487501824 30 49) (Pf.ez 165527376809197326221537941143317417953843086591228602927284224 0 29)) (Pf.add (Pf.gg 10889616827636762521343903684926576208390123789096745249498196988373463840770228224 27 49) (Pf.ez 168705302928523142699638764599507686508874461074494238886985728 0 26))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 11074611934763984112170020081755487076800644689608061830446010303938313921325170688 24 49) (Pf.gg 4158081077076771213686800608146144618247880704 22 23)) (Pf.add (Pf.ez 357882170919196045380237557424400842383310193380048634904576 0 21) (Pf.gg 1413792635267609925331962824671055485406253180819698935136256 20 49))) (Pf.add (Pf.add (Pf.ez 176501491435849829981785747630157921749523123595632510500864 0 18) (Pf.ez 0 44601484130161227337474034328948369734500352 15)) (Pf.add (Pf.hh 7 2) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 131258218 0 (Row.cons 1 66924917 0 (Row.cons 2 195655167 0 (Row.cons 3 47852498 0 (Row.cons 4 0 29 (Row.cons 5 0 4324 (Row.cons 6 4278 0 (Row.cons 7 0 2884 (Row.cons 8 2848 0 (Row.cons 9 0 12903 (Row.cons 10 12334 0 (Row.cons 11 0 32178 (Row.cons 12 32796 0 Row.nil))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 39815955 0 (Row.cons 2 118725934 0 (Row.cons 3 29772545 0 (Row.cons 4 0 34 (Row.cons 5 0 6442 (Row.cons 6 6374 0 (Row.cons 7 0 2729 (Row.cons 8 2695 0 (Row.cons 9 0 38620 (Row.cons 10 29911 0 (Row.cons 11 0 6852 (Row.cons 12 6984 0 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 45804022 0 (Row.cons 3 12686504 0 (Row.cons 4 0 118 (Row.cons 5 0 15187 (Row.cons 6 15037 0 (Row.cons 7 0 12109 (Row.cons 8 11959 0 (Row.cons 9 0 563005 (Row.cons 10 469791 0 (Row.cons 11 0 92295 (Row.cons 12 94067 0 Row.nil))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 1195859 0 (Row.cons 4 326 0 (Row.cons 5 15871 0 (Row.cons 6 0 15815 (Row.cons 7 41018 0 (Row.cons 8 0 40509 (Row.cons 9 1116363 0 (Row.cons 10 0 936732 (Row.cons 11 0 1921198 (Row.cons 12 1958083 0 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 1891286 0 (Row.cons 5 0 395095 (Row.cons 6 0 577627 (Row.cons 7 0 202870 (Row.cons 8 0 386720 (Row.cons 9 17796 0 (Row.cons 10 0 17738 (Row.cons 11 16346 0 (Row.cons 12 0 16323 (Row.cons 13 63935 0 (Row.cons 14 0 128672 (Row.cons 15 0 63855 (Row.cons 16 0 167 Row.nil)))))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1241716 0 (Row.cons 6 0 183358 (Row.cons 7 0 65247 (Row.cons 8 0 122361 (Row.cons 9 0 15738 (Row.cons 10 12273 0 (Row.cons 11 28481 0 (Row.cons 12 0 28921 (Row.cons 13 20343 0 (Row.cons 14 0 76545 (Row.cons 15 0 20318 (Row.cons 16 0 53 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 1146198 0 (Row.cons 7 0 111923 (Row.cons 8 0 215203 (Row.cons 9 29503 0 (Row.cons 10 0 26276 (Row.cons 11 0 12345 (Row.cons 12 12769 0 (Row.cons 13 35474 0 (Row.cons 14 0 38519 (Row.cons 15 0 35430 (Row.cons 16 0 93 Row.nil))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 1050423 0 (Row.cons 8 0 103484 (Row.cons 9 0 44616 (Row.cons 10 36643 0 (Row.cons 11 77462 0 (Row.cons 12 0 78857 (Row.cons 13 17391 0 (Row.cons 14 0 75783 (Row.cons 15 0 17369 (Row.cons 16 0 46 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 962408 0 (Row.cons 9 61081 0 (Row.cons 10 0 52889 (Row.cons 11 0 63846 (Row.cons 12 65273 0 (Row.cons 13 38080 0 (Row.cons 14 0 32276 (Row.cons 15 0 38032 (Row.cons 16 0 100 Row.nil)))))))))))))))
private def cartpoleStep7P2_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 5837662 0 (Row.cons 10 225723 0 (Row.cons 11 359731 0 (Row.cons 12 0 366641 (Row.cons 13 0 585 (Row.cons 14 0 1259 (Row.cons 15 584 0 (Row.cons 16 2 0 Row.nil))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 5351668 0 (Row.cons 11 0 344469 (Row.cons 12 351086 0 (Row.cons 13 621 0 (Row.cons 14 1338 0 (Row.cons 15 0 621 (Row.cons 16 0 2 Row.nil))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 4155846 0 (Row.cons 12 971163 0 (Row.cons 13 77 0 (Row.cons 14 104 0 (Row.cons 15 0 77 Row.nil)))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 4072109 0 (Row.cons 13 0 109 (Row.cons 14 0 153 (Row.cons 15 109 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 458183014 0 (Row.cons 14 0 37 (Row.cons 15 16 0 Row.nil)))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 150975 0 (Row.cons 15 9389 0 (Row.cons 16 0 237 Row.nil))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 122725 0 (Row.cons 16 0 142 Row.nil))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 11065568 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 33485758998936892295172294046478050955427393380065599733300964079459100746540122112 (Row.cons 0 1 0 Row.nil)) (Pf.sq 392528373608455302888746519481094564208125608063852291299030802516836039524352 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))) (Pf.add (Pf.sq 226329342714624090008952532202743810771829666544469978697511966462094973337600 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 335235877999761266490515542699460863049966757625850661102946061859784612642816 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 367144031863674925320798039552151711896998983176077628991566325802614220914688 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 20870157604518211895766733883908276341381681529351513253059244771498023452672 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 421801435836512086947256353936670938846456555451841083735191790718038394798080 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 323679165563738025642561263887778646108732332301800276858398438581830070304768 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 142749677206677295977330415987943800579904058187658674600030684136620341329920 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 200790960642758205038711272052065548271550893855913673449524478508768220413952 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 194669114582399375064283517780745712469496299680175963493623042921423593013248 (Row.cons 0 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 419252468256245377326181089531681018840515405859293408657855981964723939704832 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 226927551083007225801216260770685545384196018730019088368255800338332845604864 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1962109544454897057262109001354004766018547623032609878826406939191733570085322752 (Row.cons 1 1 0 Row.nil))) (Pf.add (Pf.sq 530111735523321440673741799443859533189652028855039267827467530007749458919424 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 10063443696104535357030647809922758357272365746270236923195067006507278139392 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 252241959820928694163390698473069261557833138013223385206836424215576604311552 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 134739876788274699985468840817317371179791403199416149251950868406662099632128 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 146057001127007566674361261827061290846273123096465231179188829120770770731008 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 79271489772323863438525801760766329507682717243983939815709935919177572286464 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 44781379847059849361548674095436920562054955915972397157103572215167763611648 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 210441994269438644959960663224864444057218747898416237605793591636099283812352 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 132474345582307902133157285018024169083166237215842616708280848616581991759872 (Row.cons 1 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 309704867689364700482504375083857850594411707028350521220467951332006821888000 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil))))))))
private def cartpoleStep7P2_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 89864599646119789727927828423176668520377349269813871432571729797678198947840 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 34352951465193321355374562214118374145484515519193630112166134159280144744190050304 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 3366991824398991092561469549837064657335668389498917457100520603843295182848 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 865406942950219427490170115135277187460755727278490930963483951266572162564096 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 521297707335363303877510079602644691579272837786675542600773595982206284595200 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 483773215327999559960243620583062631491510590169167439385452241675876839718912 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 218954048808415923260960361613806786782698065775297777776159641182849875312640 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 40322202309188216679940722790860349711291296932966659047010298569142837444608 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 767736816865358957865726467150675896578315452378350430071860730023995741569024 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 239549706853599034880568175432783063780573334122292569374611269396851236798464 (Row.cons 2 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 820205716773105779545507453013223571073440811188292653176002449515805541400576 (Row.cons 2 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 153715023347317240143905494153526136839324669042493013523099364607521852489728 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 957211650137595418341172827869617217290039924182902565157193162345502021137727488 (Row.cons 3 1 0 Row.nil)) (Pf.sq 218417604107988882176117164014009762677215840210292123349372666918273053360128 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 136755715444799302513452222980389997890456832310027169597949787442323648413696 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 120421051811010157972874750872082501937256424455491670748772953143474422546432 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 52493694911502864682684396161882500045320333175923676374215822057916491366400 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 10057085053066139951324045932670737060343191454235499369830231264558896381952 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 194435829971219682970514891035356699958002261542069142884639454342175193563136 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 54551536339710650025629066680148809607403256670066767161202323494326358769664 (Row.cons 3 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 195799171920115350029425578960402521095955001203787393932584207160942220279808 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 27341125451956980074928031760348775497055221262227031774591519145314631024640 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 1379469100098172541617717439408148112829039629890093736947612480312152773212766208 (Row.cons 4 1 0 Row.nil)) (Pf.sq 2112941254422104186820852797260123892431214406546781923924169072442746077184 (Row.cons 4 1 0 (Row.cons 5 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1099381789801998020826457764622961301392110504400649969734743679826726486016 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 5242212588647352617161205717208645909937593553194891664521901681660917710848 (Row.cons 4 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 4043079371260610795398130672757084808497007797468077100520619804979101696000 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 3183915556511431897335386019003295435185058311986178460458083397214970839040 (Row.cons 4 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 931334508204233838277756929761930609016463751089156145879462904628640743424 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 3405435140076015238409409955988683130428851951831776637189232259511640653824 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 3274528217153468379793124803102406490154244249933777125376473067407586361344 (Row.cons 4 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 1046331031278951608700451295477562681262131457845681815616414858313478438912 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil))))))))
private def cartpoleStep7P2_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2960384845924839779238238633228426685084230351302371264255228836797782949888 (Row.cons 4 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 5841550972638718917137060691153086901722588412561975861355457797375221825536 (Row.cons 4 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 3815513138135267750298918387610194811954903926411871310450163754215636205568 (Row.cons 4 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1908298540004331704423059025243525991203200417271876171361959870877963574499606528 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 352492891169634464315655286154074520933035488535658152531815599682101444608 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 2584752319097493672340828113713781971121107467840614957614251459482402947072 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 4753163691571193374768442014791564658848554238044023516674878807688337162240 (Row.cons 5 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 3452998911270093387363907835944094050064909427648621756640252169360578183168 (Row.cons 5 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1154047908393196961460752962487203702929802382345582506275280837985704083456 (Row.cons 5 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 4965730577305995948857645060593834765758595943277899252187329391257131679744 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8239435921979164070151572808747696248619730462047478706897569506331851751424 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1174932592838585207481530533726453981948919438095370095991202636286920753152 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2464672529372016145623468901296801434009383788809117877126791421946518044672 (Row.cons 5 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2722483569194046163282876101701382291050221798489247191709074792892541698048 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 1172724034007612227069551411850525333804135083224275572293550628535304978432 (Row.cons 5 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1881270354380412176730276327949064598740492723988971365103261373407941653788884992 (Row.cons 6 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2174471105766181817432981616724861916074698843880974158456060044474429997056 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 2570734872267162037288548124557497332427179265518136902520716372783866576896 (Row.cons 6 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 222498498727834195379321659488086746536118851044828921765329455926841704448 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 1226833725366450247163039897810777213351351777566091402886024818449891459072 (Row.cons 6 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4485258603627824060231587096485557361860759541071285621763135104893119889408 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 3280821045156709192558772981447869096102611612119887123248612677549457145856 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2803399643363818733126761179430718137454758600078972803681800226892364644352 (Row.cons 6 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 4733193732605912975787823936156912375924633894653857893170051184018661048320 (Row.cons 6 1 0 (Row.cons 14 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 309122317126402561475415280315525692989832719754539443419174297459746668544 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 2862368164150797310126603733518013042920500875137196586409108833860505829376 (Row.cons 6 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.add (Pf.sq 2075310428610125723722017638169405621543556515009426852939197078406013723235844096 (Row.cons 7 1 0 Row.nil)) (Pf.sq 1461624234337918436647782857489579342218286053690355783106098730019319709696 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 985293308467820886294185746898668153591920316867044384615001958189587496960 (Row.cons 7 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 3448084867871178505947254289770152807942764238060436441412976452113233084416 (Row.cons 7 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 3755136661093543898286439143326995393296861625123324768865601992305839964160 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 361582491108357636823706859624693363453913599052006551624964644084845117440 (Row.cons 7 1 0 (Row.cons 12 0 1 Row.nil))))))))
private def cartpoleStep7P2_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1817091778183019633955822523420295261121327970193019372243189377641878650880 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 864687290468565839990324038921974530419975398841701354079678287297143373824 (Row.cons 7 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 4052698553089072265417901207573207068653838737349478814804879061690722811904 (Row.cons 7 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 3956343272341529204381524580979957516312168804989008048108255061002260840448 (Row.cons 7 1 0 (Row.cons 16 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2044167319584965407078253799239133985578492463138301776146901092715793206480994304 (Row.cons 8 1 0 Row.nil)) (Pf.sq 1068562878141849038389586076377040465675742946616280098403037812949726003200 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 963173211426357129355457354360070287016814512611238295705706068052310753280 (Row.cons 8 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 2472833600337937889963786112651097726384160284747899969235735966669273563136 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1304430059543416555825168857970357810513259595740203058925717078298066944000 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3879823610594662223670235442734892135120843359814554972371168154932998045696 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 2151096890300512233766500749335927027476885149055567533709866014846870355968 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 750716753633103204286853264651596612514012025120917286378138084871097024512 (Row.cons 8 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2755756888331923471302099059713419830756488594844080625291513322175478104064 (Row.cons 8 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 81874828455200778551911790339683140278822200110080064489588434093026932072684453888 (Row.cons 9 1 0 Row.nil))) (Pf.add (Pf.sq 22276670059087047668810137410089483174520110113948746298686307161817854509056 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 9577677636875507597971384535687349206824548040642344489557027790802311446528 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 8827292167067050340746328139317141891532253668752091381733537507093956788224 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 5287414072783557336426191596578704645071889681361788799136899482804193067008 (Row.cons 9 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 7608612963948676811713181234206946145288490128736629512438565829740903530496 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 5472160018994447147888245141500136062383100966328845706445489931226852622336 (Row.cons 9 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 18896726132897732399136226464947591438869395674770548083732450311366191874048 (Row.cons 9 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 68403326388113430360156159966713341360467934021049058220324743371161966822956204032 (Row.cons 10 1 0 Row.nil))) (Pf.add (Pf.sq 10059523058076690808791142016212219738787422213534420026905699419486859296768 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 514297432523792441748275702589297105640299287279220694931045817584852140032 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 13396627844691477049036445431716957977454772619322356652511662482081399701504 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 7660872987286574960711637205596107782014449925873903679434256463163511799808 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 15774348478624294179445593173830016016078704171324776524630703702422495166464 (Row.cons 10 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 13065854749275192488959847322261469255620600770722118706468943346131594641408 (Row.cons 10 1 0 (Row.cons 16 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 48887209526456317959741022681219789869275041210012358862314035643706172866167832576 (Row.cons 11 1 0 Row.nil)) (Pf.sq 4956958457699225142283815485892880666408530583774270690875717822968682774528 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 13305303937030744309001108742147308376667939545402598097613751961552087416832 (Row.cons 11 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 11171720046302853697395992789957293066046681888699633884779472515278017921024 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil))))))))
private def cartpoleStep7P2_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 11623693439635223442192630476303511125178226844333283413448402934423388946432 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 7858038517109170724694140765042405545091829729136370975472733255200478855168 (Row.cons 11 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 49826529123608366745391884290251398636650300666582871317679099726926420945944969216 (Row.cons 12 1 0 Row.nil)) (Pf.sq 9390433258487079602418279609143773506299549454227361902315468508610636546048 (Row.cons 12 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1094173989154884914653654284575233000456668194385131827240248135645671718912 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 11446201228834810513271170859793332861617541674895977582409288298959942451200 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 8724463048246217730877337711725076489316184596175724792448171058683571077120 (Row.cons 12 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 1448864361902804333307837494960888695363037420398448209725789061418802896692622460452864 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 271232670194952914520231435134805698797564206637593067367579643790508458770432 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 1193187884469504918463390148851073271196288932604485072689271391921975486054400 (Row.cons 13 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 135721489167352465929402136819528699225462377520372106211506227006265291177984 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 53087214840920423558260548623749928097160796973639951883975833198589896908865536 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 869621225841116136634942665634890761649377742248790089260186748410040156160 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 377698068828113603267367014563110217885386938502024404231269138147416473600 (Row.cons 14 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 50840863720625143138780398691454988301391702844318607385030378900735791193915392 (Row.cons 15 1 0 Row.nil)) (Pf.sq 82337833917211425984096637436964913647741730037992711603088913989925601280 (Row.cons 15 1 0 (Row.cons 16 1 0 Row.nil))))))) (Pf.sq 854738359336276462441157916370344689779223226586429132611775008749238516254999838720 (Row.cons 16 1 0 Row.nil)))
private def cartpoleStep7P2 : Prf := ⟨214, 292, 17, (Pf.add (Pf.add (Pf.add cartpoleStep7P2_c0 cartpoleStep7P2_c1) (Pf.add cartpoleStep7P2_c2 cartpoleStep7P2_c3)) (Pf.add cartpoleStep7P2_c4 cartpoleStep7P2_c5))⟩
private def cartpoleStep7 : Step := Step.rng 14 0 491033096871739392 25040013928179957760 0 cartpoleStep7P1 cartpoleStep7P2
private def cartpoleStep8P1 : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 7539530041308884 51) (Pf.sq 274877906944 (Row.cons 0 517661 0 (Row.cons 1 264735 0 (Row.cons 2 773955 0 (Row.cons 3 189291 0 Row.nil)))))) (Pf.add (Pf.sq 274877906944 (Row.cons 1 156442 0 (Row.cons 2 467471 0 (Row.cons 3 117251 0 Row.nil)))) (Pf.sq 274877906944 (Row.cons 2 319237 0 (Row.cons 3 28065 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 274877906944 (Row.cons 3 41179 0 (Row.cons 4 52150 0 Row.nil))) (Pf.sq 274877906944 (Row.cons 4 10493 0 Row.nil))) (Pf.add (Pf.sq 242338145036773307392 (Row.cons 0 1 0 Row.nil)) (Pf.sq 57168150591996928 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 52356799415769088 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 72290786799617024 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 14122126830132620288 (Row.cons 1 1 0 Row.nil)) (Pf.sq 138424959510223872 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 12066939384404992 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 248399423669296862208 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 187552416083015680 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 6597725685288267776 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.sq 330403244146688 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 9993879438960915688 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleStep8P2 : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 7539530041308884 51) (Pf.sq 274877906944 (Row.cons 0 517661 0 (Row.cons 1 264735 0 (Row.cons 2 773955 0 (Row.cons 3 189291 0 Row.nil)))))) (Pf.add (Pf.sq 274877906944 (Row.cons 1 156442 0 (Row.cons 2 467471 0 (Row.cons 3 117251 0 Row.nil)))) (Pf.sq 274877906944 (Row.cons 2 319237 0 (Row.cons 3 28065 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 274877906944 (Row.cons 3 41179 0 (Row.cons 4 0 52150 Row.nil))) (Pf.sq 274877906944 (Row.cons 4 10493 0 Row.nil))) (Pf.add (Pf.sq 242338145036773307392 (Row.cons 0 1 0 Row.nil)) (Pf.sq 57168150591996928 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 52356799415769088 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 72290786799617024 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 14122126830132620288 (Row.cons 1 1 0 Row.nil)) (Pf.sq 138424959510223872 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 12066939384404992 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 248399423669296862208 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 187552416083015680 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 6597725685288267776 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.sq 330403244146688 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 9993879438960915688 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleStep8 : Step := Step.rng 16 0 798686372316393242624 798686372316393242624 0 cartpoleStep8P1 cartpoleStep8P2
private def cartpoleStep9P1_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 3766748028511144484588154318854087415817719069441315004654138360123416224202752 54) (Pf.ez 2974685086142567326327040820722340242280837872694796861793370112 0 53)) (Pf.add (Pf.gg 1885130738104422176359877322662612627055362902351309893370118144 52 55) (Pf.ez 2993899251881814972404767843967730101359138963584201668524244992 0 50))) (Pf.add (Pf.add (Pf.gg 1984895809973943769994369899533796405412204122161366567103758336 49 55) (Pf.ez 4485254141359723982010306907185114123723256068652171805484646400 0 47)) (Pf.add (Pf.gg 2687221292680734815097581857491600570977865744543373734241632256 46 55) (Pf.ez 4519759134458777504707468681914297922137529118351895126651961344 0 44)))) (Pf.add (Pf.add (Pf.add (Pf.gg 3156501094939797801686671662961867653272112437183270078187044864 43 55) (Pf.ez 1629110427576847961708165797892191602188146742676503968052412416 0 41)) (Pf.add (Pf.gg 147017335875688505273762217599336310272331105043133530951239132672089580425621536768 39 55) (Pf.ez 1663244919704797148020504780092045438991198817106123763524567040 0 38))) (Pf.add (Pf.add (Pf.gg 67865721806753394246344905277735106920442121455260820844972667580194964253110697984 36 55) (Pf.ez 2084872144733982827442129909515162430588649784871228171727405056 0 35)) (Pf.add (Pf.gg 14214774397220835472530072257579913633723082074613397594308608 34 55) (Pf.ez 1666257359522600282444012699003283736346987518636569475109879808 0 32))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 226362478247565046101681098503015169265497078127230362185580172259459561488430137344 30 55) (Pf.gg 4756703767387782783532484949855342745182273536 28 29)) (Pf.add (Pf.ez 203062340909717789579186780234423716859649378252700145776852992 0 27) (Pf.gg 774918164145068087162910853035608631179109443006147988536950784 26 55))) (Pf.add (Pf.add (Pf.ez 239037972090851624644256625067109041855370550298033868733677568 0 24) (Pf.gg 999317344036701682552274312082520013301957370777468669546987520 23 55)) (Pf.add (Pf.hh 8 8) (Pf.hh 310 5)))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 73103028 0 (Row.cons 1 37301409 0 (Row.cons 2 109050766 0 (Row.cons 3 26671167 0 (Row.cons 4 0 346025 (Row.cons 5 0 2000151 (Row.cons 6 2013071 0 (Row.cons 7 0 2713491 (Row.cons 8 2734366 0 (Row.cons 9 0 135878 (Row.cons 10 158678 0 (Row.cons 11 0 727723 (Row.cons 12 581606 0 Row.nil)))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 22154428 0 (Row.cons 2 66096292 0 (Row.cons 3 16575628 0 (Row.cons 4 0 367490 (Row.cons 5 0 2979917 (Row.cons 6 2999165 0 (Row.cons 7 0 2567211 (Row.cons 8 2586960 0 (Row.cons 9 0 406906 (Row.cons 10 384971 0 (Row.cons 11 0 154186 (Row.cons 12 123227 0 Row.nil)))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 45093051 0 (Row.cons 3 3988421 0 (Row.cons 4 5440849 0 (Row.cons 5 0 3971922 (Row.cons 6 4000351 0 (Row.cons 7 0 6444252 (Row.cons 8 6493828 0 (Row.cons 9 0 3353825 (Row.cons 10 3418950 0 (Row.cons 11 0 1180719 (Row.cons 12 943646 0 (Row.cons 17 0 5029626 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 5852152 0 (Row.cons 4 0 4892879 (Row.cons 5 0 4934481 (Row.cons 6 4964464 0 (Row.cons 7 0 4968777 (Row.cons 8 5007002 0 (Row.cons 9 0 3534004 (Row.cons 10 3595028 0 (Row.cons 11 0 6660007 (Row.cons 12 5322765 0 (Row.cons 17 3427844 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 54615392 0 (Row.cons 5 0 4306002 (Row.cons 6 0 7829012 (Row.cons 7 0 6858589 (Row.cons 8 0 11458919 (Row.cons 9 230188 0 (Row.cons 10 0 228533 (Row.cons 11 177699 0 (Row.cons 12 0 243824 (Row.cons 13 1213533 0 (Row.cons 14 0 4050472 (Row.cons 15 0 4559640 (Row.cons 17 0 50812 Row.nil)))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 20903987 0 (Row.cons 6 939443 0 (Row.cons 7 0 4435755 (Row.cons 8 685796 0 (Row.cons 9 0 1495061 (Row.cons 10 1521236 0 (Row.cons 11 0 1851477 (Row.cons 12 1458754 0 (Row.cons 13 249975 0 (Row.cons 14 0 2034349 (Row.cons 15 0 939238 (Row.cons 17 0 156977 Row.nil)))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 19898319 0 (Row.cons 7 707582 0 (Row.cons 8 0 7762171 (Row.cons 9 1792186 0 (Row.cons 10 0 1820089 (Row.cons 11 2153177 0 (Row.cons 12 0 1759913 (Row.cons 13 465664 0 (Row.cons 14 0 236973 (Row.cons 15 0 1749651 (Row.cons 17 143355 0 Row.nil)))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 24889801 0 (Row.cons 8 431095 0 (Row.cons 9 0 1884586 (Row.cons 10 1919767 0 (Row.cons 11 0 2072693 (Row.cons 12 1625844 0 (Row.cons 13 365710 0 (Row.cons 14 0 2479445 (Row.cons 15 0 1374093 (Row.cons 17 0 663976 Row.nil))))))))))))))))
private def cartpoleStep9P1_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 22342203 0 (Row.cons 9 2653490 0 (Row.cons 10 0 2696673 (Row.cons 11 2878660 0 (Row.cons 12 0 2365213 (Row.cons 13 769452 0 (Row.cons 14 0 927091 (Row.cons 15 0 2891082 (Row.cons 17 735052 0 Row.nil)))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 15002875 0 (Row.cons 10 2713617 0 (Row.cons 11 0 3057452 (Row.cons 12 2455258 0 (Row.cons 13 0 139486 (Row.cons 14 0 568381 (Row.cons 15 524094 0 (Row.cons 17 0 562302 Row.nil)))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 14979488 0 (Row.cons 11 3669640 0 (Row.cons 12 0 2946803 (Row.cons 13 166628 0 (Row.cons 14 678945 0 (Row.cons 15 0 626076 (Row.cons 17 677172 0 Row.nil)))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 16085182 0 (Row.cons 12 4478577 0 (Row.cons 13 0 202074 (Row.cons 14 0 859952 (Row.cons 15 759259 0 (Row.cons 17 534917 0 Row.nil))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 14103152 0 (Row.cons 13 263387 0 (Row.cons 14 1080985 0 (Row.cons 15 0 989632 (Row.cons 17 0 654608 Row.nil)))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 490067648 0 (Row.cons 14 0 22169 (Row.cons 15 20204 0 (Row.cons 17 0 407 Row.nil)))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 2103714 0 (Row.cons 15 0 1896966 (Row.cons 17 0 507564 Row.nil)))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 280794 0 (Row.cons 17 0 761040 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 11824138 0 Row.nil)) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 17 85689243 0 Row.nil))) (Pf.add (Pf.sq 38306355695555702955633515594237179921507584370557666040032154582085012060008087552 (Row.cons 0 1 0 Row.nil)) (Pf.sq 4227953228592084193754576143457975577517627872567980851859478288245706457088 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 149371978502851211855151013846974089673638626664865793602685184323975917862912 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 99810085700164147678335405464242588397242806259841709485386208203448973787136 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 208841079510660554701444058935532737395917847470807886728755208961180626321408 (Row.cons 0 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 147545261839516821314481975664509097985627224108366405390505845373685169389568 (Row.cons 0 1 0 (Row.cons 5 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 139584788431831008181931230378875736671572746937250587244702346394128143613952 (Row.cons 0 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 59061448271213948943247305703942750717324871746304843041452202418865010900992 (Row.cons 0 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 18322886324695300662130330690500544948251354732184448572724040468460348637184 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 59717087149234701392914028651228558034852396720758333361481359472605821665280 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 248317581468355751552247864458170731376576572712128888479861852886728657862656 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 64096474533266528649485562765161234368329338666371236912471157367648047595520 (Row.cons 0 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 134514907796468545076949954209410174342875916622529845828489848166576245702656 (Row.cons 0 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 2246396489561341016604532132995502932397037547959309962330422500485258296361484288 (Row.cons 1 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 369916260519390153493911151227863756488895115359239295632688030654460036382720 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 5873910604335013364707079059617383442747794689128120943459087038448964468736 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 178795071744228434856408551185119056408519749304179488132857452610794970677248 (Row.cons 1 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 136278482100646187322038252787023815184105947265816328634034755296827052916736 (Row.cons 1 1 0 (Row.cons 5 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 15975912774224699239866494407438891400289066163594799755283606692991994953728 (Row.cons 1 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 23246474590902658840718281644900279029237086525399220871712939594158920695808 (Row.cons 1 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 62585963492849290743354813696532952323422242036931980030939448783709226926080 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 10793453941210246951332589756934659180623798056353715543988455903615298568192 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil))))))))
private def cartpoleStep9P1_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 188275486217064372214887378655897570923073905381409798060722909975459544432640 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 99429354649446893169975214880742761654528734859265085237813962703394282930176 (Row.cons 1 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 47343605634191427459325047201660759955592577236534070899697418347670937796608 (Row.cons 1 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 39300601346652654944474633344056586154045342752583897707967352049466054575235530752 (Row.cons 2 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 90003822186791760773717823349937806252046403584514427830526714003819721654272 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 599557144266339993633292840551131007361156300019228016141156308658301215703040 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 469438704307861379009246927776218529939854738139832461409133560620945906860032 (Row.cons 2 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 199708116078346405767592312086966248972806644854174912944350935528056134041600 (Row.cons 2 1 0 (Row.cons 6 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 46584034970160229063525315424272008721087239382033682215540413033890688532480 (Row.cons 2 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 21238512200395344031316206778801472091044158606137027494598004556289223426048 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 91110100049817996438293695539375158561928414707036678087104229518935857299456 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 615388576773555368927349108309590324358508135507671148491027501794650404945920 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 312489551794206153594061615315667842419430407847719068436890227384428259180544 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 82193250024940943810863710704749640422739982794225831587274130902379780898816 (Row.cons 2 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 158819439434722203526661860438205699320722359797573239828710653900618366713856 (Row.cons 2 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 1095526222569699362683284188199219653980523172753254684376997511951542595648225280 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 168935128969522077334695112599608228035728125619106715285556563888198148685824 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 106386039480377381105627651332753549541748208840894986398196558746389214920704 (Row.cons 3 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 13222269682196210381174411202210057786614271006161489949986260079447082270720 (Row.cons 3 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 6243825640702218917058880890512135043697911121004393401200894866767535407104 (Row.cons 3 1 0 (Row.cons 7 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 13073569869209196820739540992927151559371522656105489891654128310948978491392 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 4277014548249145233528684001398902042740021467133393224920367772784792698880 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 149354523749598146848416035652478664843378245957399000234652776200522851942400 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 92386944590831784457666061877507171310012793750464446047740134579088387997696 (Row.cons 3 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 19091399889906675430299730081922368004569395664160033835868806906503365656576 (Row.cons 3 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 12700993928652109334337108953602194305076772894908331221230276503040444858368 (Row.cons 3 1 0 (Row.cons 17 1 0 Row.nil)))) (Pf.add (Pf.sq 1577275065341235640716599700390659973594170802708643477462849985305592824556683264 (Row.cons 4 1 0 Row.nil)) (Pf.sq 14978284596095998694240109568509150316433972655476316821439582111576893685760 (Row.cons 4 1 0 (Row.cons 5 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 78050149105665465869351825547834152358595708197463154898902044288000177733632 (Row.cons 4 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 111816568869710266179143415365893720228069058458594374597963627122516350205952 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 92378351551959892230454307368242986051694702607540102318227522240564420411392 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 127520321087879324035094186624017491702666448440856236639250839624675686875136 (Row.cons 4 1 0 (Row.cons 9 0 1 Row.nil))))))))
private def cartpoleStep9P1_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 144241707608911944129923856990229512144278134285128188695129503705989614927872 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 23103140060525813574648305586763587273883946477866563277924885455091156385792 (Row.cons 4 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 149119257909438397105161122765214150374510058271665289207697366061811031343104 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 103423857347185793020610685928912232056260700526025099272464247578565015502848 (Row.cons 4 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 141003772169166437821761327800462012120385199233133108243807377887759632957440 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 166990058798756025565506835546927053785105359113899251442402727348815802662912 (Row.cons 4 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 46816436548779414784647706136931327548949843762090106689583516341667945775104 (Row.cons 4 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 2182853298933431288742023926352931589086638069046898333065938700019360614859145216 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 9789664775917179764702443061997188043596583852722557912598844722336306823168 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 17438656297928411102838972506727084764759121942200860049702260281322128801792 (Row.cons 5 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 46272578936652318358197847374983897943296696375083080229036709432832561250304 (Row.cons 5 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 26374133338981403530953340444185419030258546744091722240687970355624139554816 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3776325022378190929113863843824185861435886529667887855589950941672903802880 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 29306036597576115771238349343015873104612492542123535471640341621039423291392 (Row.cons 5 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 28722335203788997420043629735475518231022344903020169369510581459860045430784 (Row.cons 5 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 9488113674533206451701843708862580247528089999510489383230683713950067982336 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6154701841535191453655444791852434232577620309574103108389537474636268175360 (Row.cons 5 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 119910941029139255242891448351201040210885567282488296009393695864288968704 (Row.cons 5 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 17106206078149856435762027751597062725740004474120384699726636651985940512768 (Row.cons 5 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 2152630745435054089632641978831078340842886161753676796875566656742139043520708608 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 34933913817646851619298697446280703415253795429082489439543408423803635630080 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 60624601724637319571201311191204140000083371107205039151606409818166049898496 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 24785579087579659835690844991632702912944232345294180878445877642604926992384 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 4511340303072345600784303038889102241045572281877117512555094283934857428992 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 32071559456988747890299668582274414926384199456163237193907409914991577399296 (Row.cons 6 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 71158040097362731233020448153455473968588801169422510941708899126004311654400 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 25283477970783477897880175714293229806109507797655524734921857302634032005120 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 63560880171094658738354926821143003693474351535773769213676949251118214414336 (Row.cons 6 1 0 (Row.cons 14 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 13628029596206671071701557926267382086824553400941285372933151594256942497792 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 6411253037416852000189342632656721807596313559736181523460233952262327631872 (Row.cons 6 1 0 (Row.cons 17 1 0 Row.nil)))) (Pf.add (Pf.sq 2374240435630738840651327430653302980627961510255139920762879208919204807005175808 (Row.cons 7 1 0 Row.nil)) (Pf.sq 7609810308000501307515262335699750047668973143843290852629757908967313375232 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil))))))))
private def cartpoleStep9P1_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 27507179233241316806808929444583713744736540401834990260675891632396822380544 (Row.cons 7 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 5649831675199876631468178061662733528605549864599427967535038792320117899264 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 35352201056740440528199968260069864819825047339449847887105588366911215763456 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 47098234852118873504088667218788098498173422541423823572630802205725671030784 (Row.cons 7 1 0 (Row.cons 12 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 50747878320301723634884166118760189557429568965907523983000745015270738755584 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 76692263273574729725004956132262098974242119004383445161772043667290034536448 (Row.cons 7 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 24316750359988523628174189460664086850984680963923618690140242534606464614400 (Row.cons 7 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 198087021899235971263164928003212907510799278610262264519719607747263594496 (Row.cons 7 1 0 (Row.cons 17 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2338037569926688449719898136341527385962621139623643657304913439567666693533597696 (Row.cons 8 1 0 Row.nil)) (Pf.sq 52291426283776046063688799528334997191768449683097542254516622907826556108800 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 7247606659720932519950686348047451751924338944983788966214828637702326321152 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 83171005834449636053951973729903133883336175462004148497641578751698428493824 (Row.cons 8 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 95379636080468053358257274635046347469660538693946816512413115939137255374848 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3057025018115678371187413587857674268781431952588290168810912667068541173760 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 66889222913237469847682464513403818055318684902472821040029293973008004677632 (Row.cons 8 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 30799401963362924010744544642716064486886601245976902862513632799963995963392 (Row.cons 8 1 0 (Row.cons 15 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 67284938787709843018479174162930439656258645189746849925842459269665294123008 (Row.cons 8 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 93657645453462381995060610107025457568369482702096974349167722217121179089602871296 (Row.cons 9 1 0 Row.nil))) (Pf.add (Pf.sq 2965107560269121642666357509283868843805688083296924960669258169455982149632 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 3458175221030186310204483902840801819154247759377749546556624062528427655168 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 57680185599915876038769683079995377678584131448606681009829528896333018038272 (Row.cons 9 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 2889050315527489629728826499681576023319676862423607300831367152509713907712 (Row.cons 9 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 68964395116413435579180240543806955413374318722180239904757037524574967693312 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 2148651672682838318304188195044083563857079245216084742353197041353196830720 (Row.cons 9 1 0 (Row.cons 15 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 69715996117410657625837617698347174547579118911886202545259796477207910547456 (Row.cons 9 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 78245797764658728903983789963293808542969242685159714245196850697707544847560212480 (Row.cons 10 1 0 Row.nil))) (Pf.add (Pf.sq 23029657487268244968583056709419768928407978553921507642241093717158581501952 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 8218716879446098797661693671649140618211472232913023206458971608612006264832 (Row.cons 10 1 0 (Row.cons 12 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 22017323136613698653369701589052699389093354792101499683102964989060148363264 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 40654811951147901035880358947919052412510359940131748332791395663395015360512 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 20164528624578731432941479073556845075306497235195442901209919873608555954176 (Row.cons 10 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 47417930644648559209286432545084632594156410360123728048252485490296278220800 (Row.cons 10 1 0 (Row.cons 17 1 0 Row.nil))))))))
private def cartpoleStep9P1_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 55923220397454974919705934479116906919454291108063229082045488540180392825485000704 (Row.cons 11 1 0 Row.nil)) (Pf.sq 35568715741385607304775583986225357385293891079015805083727591914336023478272 (Row.cons 11 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 22399162253249886594909529457133175822250212395986826319267331641741844414464 (Row.cons 11 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 17747596708580525034225879243069322808471940464782914873788682173345244905472 (Row.cons 11 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 69336862485342411585302464254564710708399622142717966700625053534021943820288 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 13605909499165207314762829533728784220249447596685479284023855704119665754112 (Row.cons 11 1 0 (Row.cons 17 1 0 Row.nil)))) (Pf.add (Pf.sq 56996087301773175755194106350104309093510445410682206219487569991990376663189815296 (Row.cons 12 1 0 Row.nil)) (Pf.sq 42175578073763197463828402469530734648263573969241239702934242128149270757376 (Row.cons 12 1 0 (Row.cons 13 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2975195452358857371493551882033649408401921136275029876530587600064364937216 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 54392000391407141314649717214042458996323754503213488084126557805436767043584 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 44278705827542605223390671014907238952236285699676888575569587159722287431680 (Row.cons 12 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 1657353638373710233862739299458209686555610709395474437583439794808120549010490733363200 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 1186491758104191699208935505211485968067414035886359483727607249908974017839104 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 407220275023017546286991607894488469704195652228265288380203725189669514641408 (Row.cons 13 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 545570687686086965496974155265249523863674824313899900023277243810449524260864 (Row.cons 13 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 59376831013817574334705674943877243155873707745291060541388818922996620989562880 (Row.cons 14 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 15783218570677253411444436568463796344766637528211236598382711601230589722624 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 9143191999106001235861004349889423623516393377517302144749881403341474365440 (Row.cons 14 1 0 (Row.cons 17 1 0 Row.nil)))) (Pf.add (Pf.sq 58748948603197672456384599518537427905677424860122415425719284855361218925297664 (Row.cons 15 1 0 Row.nil)) (Pf.sq 2974238570685925558557133691289661348479280900467106382081738189004068618240 (Row.cons 15 1 0 (Row.cons 17 0 1 Row.nil))))) (Pf.add (Pf.sq 977734082905786156385984950171672917679471693282204304785896473220809841204529201152 (Row.cons 16 1 0 Row.nil)) (Pf.sq 24322488762051600359485527857120211546869268512429235690385470608850151820911240544256 (Row.cons 17 1 0 Row.nil)))))
private def cartpoleStep9P1 : Prf := ⟨211, 292, 18, (Pf.add (Pf.add (Pf.add cartpoleStep9P1_c0 cartpoleStep9P1_c1) (Pf.add cartpoleStep9P1_c2 cartpoleStep9P1_c3)) (Pf.add cartpoleStep9P1_c4 cartpoleStep9P1_c5))⟩
private def cartpoleStep9P2_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 3766790015816300445075499851916212766113656059672685934260212034171288502140928 54) (Pf.ez 2934602734188513130030890390438216754766121436348550630447513600 0 53)) (Pf.add (Pf.gg 1945157728264444000860966744553848687238764666546360169162342400 52 55) (Pf.ez 2926358405961413229739028237999447716865858085702878251257430016 0 50))) (Pf.add (Pf.add (Pf.gg 1854180896544432441639857947196382336053048792561547054155825152 49 55) (Pf.ez 4375778597895592216121068573184219848693705228788540785981128704 0 47)) (Pf.add (Pf.gg 3055729898702811232632085400386246467005664660688287880127184896 46 55) (Pf.ez 4365581869618091196475408737283630570153826327970093455231680512 0 44)))) (Pf.add (Pf.add (Pf.add (Pf.gg 2615432019282939381211210833034944338441654866733158546798542848 43 55) (Pf.ez 1805673477381855072119853943898846353592520425505606776377049088 0 41)) (Pf.add (Pf.gg 73294487160089633214350813820245787057005587731358199966623384877231924779209981952 39 55) (Pf.ez 1780809313822754412731873348396511042609108269519796490158997504 0 38))) (Pf.add (Pf.add (Pf.gg 161437018482103519926125605522500954913100958647014614385219283895658086818557984768 36 55) (Pf.ez 1779091347920425020506364904026044257024920342263600986342817792 0 35)) (Pf.add (Pf.gg 241648077764424617791537174638894172598929786168591914167213739585696085298250776576 33 55) (Pf.ez 2224483398623099093142788027347934623029259673799823779453468672 0 32))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 15147169257727524954254843270522976118024138591082039392337920 31 55) (Pf.gg 4753165767791613088291085492912174329946439680 28 29)) (Pf.add (Pf.ez 206031415593535961421447775454497177232644485739390745857490944 0 27) (Pf.gg 862019642188201556999428022508542310466023453918701159482130432 26 55))) (Pf.add (Pf.add (Pf.ez 232905212764618375394814265994218737421126260646450329229983744 0 24) (Pf.gg 887906532543599300516426525281134905425300007937069769549676544 23 55)) (Pf.add (Pf.hh 8 8) (Pf.hh 310 5)))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 73103464 0 (Row.cons 1 37301602 0 (Row.cons 2 109051331 0 (Row.cons 3 26671305 0 (Row.cons 4 322255 0 (Row.cons 5 0 1973189 (Row.cons 6 1967645 0 (Row.cons 7 0 2647245 (Row.cons 8 2641076 0 (Row.cons 9 0 150603 (Row.cons 10 169893 0 (Row.cons 11 0 620987 (Row.cons 12 776449 0 Row.nil)))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 22154582 0 (Row.cons 2 66096715 0 (Row.cons 3 16575733 0 (Row.cons 4 342027 0 (Row.cons 5 0 2939747 (Row.cons 6 2931488 0 (Row.cons 7 0 2504537 (Row.cons 8 2498701 0 (Row.cons 9 0 451004 (Row.cons 10 412180 0 (Row.cons 11 0 131572 (Row.cons 12 164510 0 Row.nil)))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 45093376 0 (Row.cons 3 3988449 0 (Row.cons 4 0 5498267 (Row.cons 5 0 3918377 (Row.cons 6 3910079 0 (Row.cons 7 0 6286918 (Row.cons 8 6272268 0 (Row.cons 9 0 3717286 (Row.cons 10 3660588 0 (Row.cons 11 0 1007540 (Row.cons 12 1259776 0 (Row.cons 17 0 5029589 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 5852203 0 (Row.cons 4 4845596 0 (Row.cons 5 0 4867953 (Row.cons 6 4852430 0 (Row.cons 7 0 4847461 (Row.cons 8 4836165 0 (Row.cons 9 0 3916987 (Row.cons 10 3849106 0 (Row.cons 11 0 5683158 (Row.cons 12 7105925 0 (Row.cons 17 3427814 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 53504990 0 (Row.cons 5 0 4098957 (Row.cons 6 0 8062523 (Row.cons 7 0 7616074 (Row.cons 8 0 10530972 (Row.cons 9 465342 0 (Row.cons 10 0 463699 (Row.cons 11 442630 0 (Row.cons 12 0 512826 (Row.cons 13 1377950 0 (Row.cons 14 0 4114658 (Row.cons 15 0 4397749 (Row.cons 17 49505 0 Row.nil)))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 20815386 0 (Row.cons 6 883721 0 (Row.cons 7 0 4421532 (Row.cons 8 841215 0 (Row.cons 9 0 1602133 (Row.cons 10 1572254 0 (Row.cons 11 0 1509031 (Row.cons 12 1894812 0 (Row.cons 13 271345 0 (Row.cons 14 0 2032979 (Row.cons 15 0 866003 (Row.cons 17 0 135403 Row.nil)))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 19574904 0 (Row.cons 7 161319 0 (Row.cons 8 0 7466878 (Row.cons 9 2060184 0 (Row.cons 10 0 2026131 (Row.cons 11 1942617 0 (Row.cons 12 0 2412580 (Row.cons 13 555301 0 (Row.cons 14 0 302760 (Row.cons 15 0 1772251 (Row.cons 17 181439 0 Row.nil)))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 24377840 0 (Row.cons 8 34677 0 (Row.cons 9 0 1959079 (Row.cons 10 1923933 0 (Row.cons 11 0 1619140 (Row.cons 12 2038520 0 (Row.cons 13 476037 0 (Row.cons 14 0 2695908 (Row.cons 15 0 1519279 (Row.cons 17 0 625788 Row.nil))))))))))))))))
private def cartpoleStep9P2_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 22430145 0 (Row.cons 9 2919419 0 (Row.cons 10 0 2873593 (Row.cons 11 2508466 0 (Row.cons 12 0 3112259 (Row.cons 13 820893 0 (Row.cons 14 0 817896 (Row.cons 15 0 2619893 (Row.cons 17 757070 0 Row.nil)))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 15701501 0 (Row.cons 10 3054685 0 (Row.cons 11 0 2756431 (Row.cons 12 3441215 0 (Row.cons 13 0 179247 (Row.cons 14 0 529267 (Row.cons 15 572069 0 (Row.cons 17 0 593552 Row.nil)))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 15388123 0 (Row.cons 11 3312962 0 (Row.cons 12 0 4135982 (Row.cons 13 216273 0 (Row.cons 14 638550 0 (Row.cons 15 0 690238 (Row.cons 17 715701 0 Row.nil)))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 15125417 0 (Row.cons 12 5568487 0 (Row.cons 13 0 249791 (Row.cons 14 0 741117 (Row.cons 15 797211 0 (Row.cons 17 457183 0 Row.nil))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 15364833 0 (Row.cons 13 391733 0 (Row.cons 14 1120384 0 (Row.cons 15 0 1250222 (Row.cons 17 0 729798 Row.nil)))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 489885891 0 (Row.cons 14 0 20687 (Row.cons 15 22645 0 (Row.cons 17 0 647 Row.nil)))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 1910366 0 (Row.cons 15 0 2080972 (Row.cons 17 0 366002 Row.nil)))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 308383 0 (Row.cons 17 809877 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 11828627 0 Row.nil)) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 17 85704310 0 Row.nil))) (Pf.add (Pf.sq 38277542654808224337823478554268452486400031418067657870077806549906074396740550656 (Row.cons 0 1 0 Row.nil)) (Pf.sq 156645579607623649765968521311401609553284489176502022242736824606445763821568 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 64528672494976886235906213591091999586192713784539128830853683499929352273920 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 14415363697565534531207587154127168283933948641884082659070486409320616427520 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 210704948722448212744994755344417413512851782741590567832311854246002444730368 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 245315393139202933626895797692387506423672615028044213459298426288101933449216 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 68247071928624943976945371676974024353065652355262206674492471087244800688128 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 119235560110829894434450265511661841961131459041609344304535927405340310634496 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 10547105771186967846290094248092056633580010030581187196800733300244078395392 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 218652552487673085890667680788566260214406673523046349650138549890639703572480 (Row.cons 0 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 237304624036958649899781232855449156837886360368089786970551331476522978508800 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 182292854002643326710894734575348250124062197025935156533803544090914062336000 (Row.cons 0 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 218522687482123454194428038597384920652870244744707519724811249015860066516992 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 2244366270381031643735674275577385151312092779776868472580331158727563724720177152 (Row.cons 1 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 319276984238440999851831230807490216469789968644738135212891039230636408700928 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 68104213860701017368286865055458498315701549686910110520138306269127949418496 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 163648893028359157744250299478212046669636374867053053167235167902022628278272 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 165785175041793841854541243529414528354623155799766989594154338641256929820672 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 27923861187805520231680331464460106524744957350200389742886900322894455242752 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 77516110912766001862638858486138213774217424831450014769716010694475943772160 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 58336823973412213722607103333646210538726288649297011667151148805850274988032 (Row.cons 1 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 65032980686252586230180566152177797187858655406465556918851033639883206819840 (Row.cons 1 1 0 (Row.cons 9 0 1 Row.nil))))))))
private def cartpoleStep9P2_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 119146007417745300157148158855649379376040622580803857820168880429797151342592 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 150225893025405249703818295442586215539431198212238121107335697245515326423040 (Row.cons 1 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 161333011143444733562597952254049335920068632916212934258658990304056406179840 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 39270282338768127179380508953994364218053841925508449628726587634438265386429317120 (Row.cons 2 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 28014493333985963053517235514214687285440471132111633763655286211043578085376 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 628126436569584794241241918980295426772785631084268607097216534803189283684352 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 601801456995845171209084409241390848954030534414291281743124614122396436135936 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 11823409954410955332063284822032352357941479093998874558344596045753627967488 (Row.cons 2 1 0 (Row.cons 6 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 236695755328546588297668692208666177405058063323692599071544636150558350114816 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 242386504467388751961482697463756037312065599686042896266972670371586855927808 (Row.cons 2 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 196229509004351278507065675497030089667655844597516927865997479188964308942848 (Row.cons 2 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 463625883464932052301120120427602568522949898921229838742411525242830029062144 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 474834594467023232202424860294712364591832348835660990191739899095539632832512 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 333163621165535973745483080574757008298615030073657094218285953549836956467200 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 74642221098627624387575986216385335619647884707407398504805375579808015056896 (Row.cons 2 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 1094657914180691407253904936620931642296678818480197607349957909812960083755139072 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 135036749458550529450046620830004318709929927337257391519371995248530785566720 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 139490275483997977985313275570165031166723052458732368397956357975917763493888 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 8390287022445446249554923331333044079618077776168212180707474518168523767808 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 68979985856294798426048746496756833507357245741429557658744237085244050636800 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 56612951531207842521250413993708044229689301856525145960002475728435645775872 (Row.cons 3 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 28342589847687441856440491256276943168963761634434818503471416271891127599104 (Row.cons 3 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 81587717545161882724263090281864092643750232470330449412774268726782241800192 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 123359551773096382355802021201059087205662752464656454329589327828234039984128 (Row.cons 3 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 111749743975218480682554858320833460833877499057024469078386582090044898541568 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 28689048081158426530896831907951756137265173204447391595155032605528661426176 (Row.cons 3 1 0 (Row.cons 17 0 1 Row.nil)))) (Pf.add (Pf.sq 1576312235892810083170745352040633066082310332443683699862628716005893010236637184 (Row.cons 4 1 0 Row.nil)) (Pf.sq 91254530516507301482297937982638866471773122548338187572739143317228011651072 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 69512714077022713812549659818309635866926679849833114583274090647947638210560 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 30568916443107718102527481425923340075257173647057691893834735323879309312 (Row.cons 4 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 102853027320574647605549384172060403377875104192924082863827604772858095468544 (Row.cons 4 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 123883517017957251058206839994643689100567407301623040845484154478199803215872 (Row.cons 4 1 0 (Row.cons 9 0 1 Row.nil))))))))
private def cartpoleStep9P2_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 28709405998365254070623377081320761970230671033599160026641719458018547990528 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 140818745932395650895312848386147376115912303427129531057829300088092663742464 (Row.cons 4 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 144602007754948788017485082508036861678606061003915463945149389218924105564160 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 143273363844042700535229369883823168263755976775434289655821572349780331331584 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 123914974506018813894223673665844849188445991694086379907299804572362154704896 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 103697697883067508885703455147925767421098341829439614854732286089985479671808 (Row.cons 4 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 27347679875166986877681312236606491686530395273488132627386085697584820649984 (Row.cons 4 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 2180517632258713002754371899598789315163461352475471871337225087866641616606330880 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 31066119950934645348309960783013760135496574352206427450937888548592719757312 (Row.cons 5 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 80055626550971843465941799281229907364354269383056157710506766942317664272384 (Row.cons 5 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 63075736234460947928617402431424238758445025105344435425512714808675698475008 (Row.cons 5 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 60423105240042769061427153493804962241999060980762524716128439923452229451776 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 73717166232274591542018531018652621344204957669649457254043832133043747815424 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 23327177968785692592331794165130806941612240959493828665861039811398121553920 (Row.cons 5 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 70880976392017170840337667314120225058825603850843702943838454753564112715776 (Row.cons 5 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 47511483816379305301425110660797797674164385142241497638007713506149877678080 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 29509053440630164042570182415899537287145018986786557092404498677836797706240 (Row.cons 5 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 18457788868734546123382950861618497174144410046358455839597224095781004247040 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 26471427257232110108664808197575938258061750027272408179956096459607038230528 (Row.cons 5 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 2151204379806579417612696734348936517835055675033442092756483101725219988015415296 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 36418258600958404591934715520068898725261550533509230135189102183567702622208 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 74517389212453223460352653787104331060289401499427752723182151004172157190144 (Row.cons 6 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 11454731787319443650112440218039107265076771245585580180191469178900558381056 (Row.cons 6 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 45253756944431788913024303584106288000056768570829232106536727931963756773376 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 46451679254351533488481779289609986753787802652910901760143176936440152981504 (Row.cons 6 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 20038054122773794351536737172380618583890330663280420567586566617207433854976 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 23969758160657281243197119674932247119337249009238780335692891466730731208704 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 597313611846193180507980675295550646631058300243115804660592065703028195328 (Row.cons 6 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 29226549184900128848098463259750028602476613120091049129684534829553926799360 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 38017117159655906598931851063123994441576374438002221884558052545253047533568 (Row.cons 6 1 0 (Row.cons 17 1 0 Row.nil)))) (Pf.add (Pf.sq 2371949936412241276073876552789768812151439563803735367154034635131686553577848832 (Row.cons 7 1 0 Row.nil)) (Pf.sq 111056000466206961903612656579899616555390794471193690059120177285154471936000 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil))))))))
private def cartpoleStep9P2_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 76870118622864311959287500278240083989750007585841943625584948724298875404288 (Row.cons 7 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 29819450606567519020821833396854798750994878087454318357092326635523629121536 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 75861456001266258224009060447991745827976087813995130312094166459087503491072 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 45239208063132754404560391118748608030403001633115896931678445330899987857408 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 32115613303920312058954864628943329179847194884732600771289012307112088305664 (Row.cons 7 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 21414416077008816441951237839736431253309560640734526251792120293164278874112 (Row.cons 7 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 25243779125796738574974850998573412355707009018847600671456562463298738454528 (Row.cons 7 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 112425341450141943711858649316754689790284356746817155603597197903777371258880 (Row.cons 7 1 0 (Row.cons 17 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2335643694612097438233794875891515111277361647067343061022365158666715982788034560 (Row.cons 8 1 0 Row.nil)) (Pf.sq 107256133587039868361419852783829203760136597208821729014990566973354188734464 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 13678115569445330193106971949559926460532991098752325868163966032549053988864 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 15589216034617984096411443282580297085342155624255278075675024152643302850560 (Row.cons 8 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 74189659787175873538906314404984106506679760589884241917610258541405047619584 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 11380765771720889178002501939463084383302852710730830147479792406794101325824 (Row.cons 8 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 3731486270628446914983587018775775726711836598681639710742992791989221588992 (Row.cons 8 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 34795892694203733924677577198546887460255678151857026049213268264376097308672 (Row.cons 8 1 0 (Row.cons 15 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 80744807334176962003499884262613442017934227320581203830359075961209366773760 (Row.cons 8 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 93586850318739778744831198299730990610079785099301463383219103106773090250145136640 (Row.cons 9 1 0 Row.nil))) (Pf.add (Pf.sq 52619452484146307979377998604957299657472545990326856386710387359135289049088 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 40508619983861912963940648190382551521809414972519842749425503139947698192384 (Row.cons 9 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 12387199129248929561177600343567907065855630774379632426113257176681186066432 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 6578082050111473508059215551359682066832961765811484107271622487800004214784 (Row.cons 9 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 5653774840711672365361186890390971495637258772583720864535481178069630189568 (Row.cons 9 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 29867307315736164790123905994003827645482174077067347817465823578491453440000 (Row.cons 9 1 0 (Row.cons 15 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 9276989253784883105444214527035526038937610576051797258508262097944047517696 (Row.cons 9 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 78187361748787162091384165144326777686225478070549063218080965033596792232434728960 (Row.cons 10 1 0 Row.nil))) (Pf.add (Pf.sq 80167628090687560735084290499362938933396645979456538743523944385421479247872 (Row.cons 10 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 28318327677886918187618561431565407992112214337116231451731032779371506040832 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 189763515805006551335518612433306814815143241189824778334193603533361643520 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 17824128001490789202901374639521996698802328154166731915472087006163266174976 (Row.cons 10 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 43859928564458394184460492333451855878857909760572506030561990677394817548288 (Row.cons 10 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 5676858913893908479259772565619410360277348407334447201285055237180515942400 (Row.cons 10 1 0 (Row.cons 17 1 0 Row.nil))))))))
private def cartpoleStep9P2_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 55880694828460926409977490116881886758335832662799382672372068704127025565122166784 (Row.cons 11 1 0 Row.nil)) (Pf.sq 926552545310286397899328539754828389966108928404902224644013714520831688704 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 27836703112568832274840001863228130324963818599711265366752126351462119768064 (Row.cons 11 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 61649012183042369285983305332823243665274033585927909055507102925462314156032 (Row.cons 11 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 38094672083354792164211255414748401376585567549522500518278413829955880222720 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 59634684246117149007169544157877746239438308547326640607999448968746516873216 (Row.cons 11 1 0 (Row.cons 17 1 0 Row.nil)))) (Pf.add (Pf.sq 56953035076307448537319868032453691996444785774867050385991280169958501466324860928 (Row.cons 12 1 0 Row.nil)) (Pf.sq 28324808417706554527014962667320086119012065928441099444706330389617653579776 (Row.cons 12 1 0 (Row.cons 13 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 60631094319593269404665915494963592012368376876949415253645847715266827386880 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 4316400477507246126608208359559087657141090708958164944304528787233646313472 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 39151294940316693527248579363483702588228570077616925847941020475998433443840 (Row.cons 12 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 1656111504050790753989000348492096368891966723673678225531328806259620329145366202023936 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 295455052908530812747675022044871276843626236932780045708893403149219313745920 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 871372096317968249368166063465835265859122611663816963770211945110592313884672 (Row.cons 13 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 415107183545095341940008588243302780046755084946232248082636703283698145951744 (Row.cons 13 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 60363316393491043205747196063862974589754005459945956668411249296958432745619456 (Row.cons 14 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 33084990052994673884828354452808952857921274651549754497803765278089964158976 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 6472188555912665887868604092164765665316004400851473866355763878634251616256 (Row.cons 14 1 0 (Row.cons 17 1 0 Row.nil)))) (Pf.add (Pf.sq 58290657275689504504981979671259596185047067138445169312695797189883913710862336 (Row.cons 15 1 0 Row.nil)) (Pf.sq 5304130102435484081919358575277139600717726267292385475373503116474234961920 (Row.cons 15 1 0 (Row.cons 17 1 0 Row.nil))))) (Pf.add (Pf.sq 977001274375078783396121579868645939783132576179217274681353221576529342158698708992 (Row.cons 16 1 0 Row.nil)) (Pf.sq 24304260294817525768674718672693407140286289883680982167352570770105676762762109255680 (Row.cons 17 1 0 Row.nil)))))
private def cartpoleStep9P2 : Prf := ⟨211, 292, 18, (Pf.add (Pf.add (Pf.add cartpoleStep9P2_c0 cartpoleStep9P2_c1) (Pf.add cartpoleStep9P2_c2 cartpoleStep9P2_c3)) (Pf.add cartpoleStep9P2_c4 cartpoleStep9P2_c5))⟩
private def cartpoleStep9 : Step := Step.rng 18 0 124335378512444653568 124335378512444653568 0 cartpoleStep9P1 cartpoleStep9P2
private def cartpoleStep10P1_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 631929199912280615472022107055485956645176737237460618935186239037716920532992 57) (Pf.ez 12125896103076503440364310006368685111599115153780953166381056 0 56)) (Pf.add (Pf.ez 11224077707526427400138031037428171499722096476353167362097152 0 53) (Pf.ez 13039650398283141878731286467679973601933440912613108374044672 0 50))) (Pf.add (Pf.add (Pf.ez 21162006555906593083685602144076072735505351349417836743229440 0 47) (Pf.gg 6111429778548006229867657429637278763017903847108368700276736 46 58)) (Pf.add (Pf.ez 466308430071083390267148619135017771487928415302266176298549248 0 44) (Pf.gg 4661028234552343198036939701914121523444807147501091940497048145292775363180494848 42 58)))) (Pf.add (Pf.add (Pf.add (Pf.ez 389484558649816008425557796832540852903110632062658621042851840 0 41) (Pf.ez 278811384234280761213216034617830468573120351235509885157244928 0 38)) (Pf.add (Pf.ez 283929454144065390452002440519868947553889933465278646897868800 0 35) (Pf.gg 6973787705610909427213681825418987825801461760 31 32))) (Pf.add (Pf.add (Pf.ez 599977156177343941989310631201559141862035047447061956919296 0 30) (Pf.gg 2371165523524258968982583846475533331456577709314124745277440 29 58)) (Pf.add (Pf.ez 296145990119394482133401183898888076828910907918616560140288 0 27) (Pf.ez 178406837067321830762997571295280702219616256 0 24))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 5424 11) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 29821806 0 (Row.cons 1 15340112 0 (Row.cons 2 44846856 0 (Row.cons 3 10968451 0 (Row.cons 4 0 9063 (Row.cons 5 0 19987 (Row.cons 6 18500 0 (Row.cons 7 0 19338 (Row.cons 8 31383 0 (Row.cons 9 0 95340 (Row.cons 10 91086 0 (Row.cons 11 0 238560 (Row.cons 12 242940 0 Row.nil))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 8945848 0 (Row.cons 2 26843008 0 (Row.cons 3 6735524 0 (Row.cons 4 0 8538 (Row.cons 5 0 29807 (Row.cons 6 27590 0 (Row.cons 7 0 18217 (Row.cons 8 29564 0 (Row.cons 9 0 287126 (Row.cons 10 222000 0 (Row.cons 11 0 47776 (Row.cons 12 48653 0 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 98801020 0 (Row.cons 3 295733 0 (Row.cons 4 0 3995 (Row.cons 5 0 7345 (Row.cons 6 6803 0 (Row.cons 7 0 8524 (Row.cons 8 13833 0 (Row.cons 9 0 437699 (Row.cons 10 365067 0 (Row.cons 11 0 72009 (Row.cons 12 73331 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 2807149 0 (Row.cons 4 0 26053 (Row.cons 5 0 63744 (Row.cons 6 59002 0 (Row.cons 7 0 55589 (Row.cons 8 90215 0 (Row.cons 9 0 3422467 (Row.cons 10 2850889 0 (Row.cons 11 0 2073144 (Row.cons 12 2111201 0 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 2539236 0 (Row.cons 5 0 150924 (Row.cons 6 0 360281 (Row.cons 7 0 170842 (Row.cons 8 0 783254 (Row.cons 9 1459133 0 (Row.cons 10 1470108 0 (Row.cons 11 1044238 0 (Row.cons 12 1066360 0 (Row.cons 13 79867 0 (Row.cons 14 0 160703 (Row.cons 15 0 79800 (Row.cons 16 0 17407 Row.nil))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1257838 0 (Row.cons 6 0 39251 (Row.cons 7 0 24105 (Row.cons 8 0 88128 (Row.cons 9 0 9239 (Row.cons 10 329708 0 (Row.cons 11 14890 0 (Row.cons 12 240380 0 (Row.cons 13 9583 0 (Row.cons 14 0 78206 (Row.cons 15 0 9575 (Row.cons 16 0 2089 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 1151774 0 (Row.cons 7 0 50617 (Row.cons 8 0 253925 (Row.cons 9 642429 0 (Row.cons 10 316113 0 (Row.cons 11 438754 0 (Row.cons 12 228103 0 (Row.cons 13 25310 0 (Row.cons 14 11416 0 (Row.cons 15 0 25288 (Row.cons 16 0 5516 Row.nil))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 1299961 0 (Row.cons 8 0 109628 (Row.cons 9 61941 0 (Row.cons 10 340394 0 (Row.cons 11 61253 0 (Row.cons 12 248536 0 (Row.cons 13 11659 0 (Row.cons 14 0 79120 (Row.cons 15 0 11650 (Row.cons 16 0 2541 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 1554097 0 (Row.cons 9 1054162 0 (Row.cons 10 660478 0 (Row.cons 11 729855 0 (Row.cons 12 476833 0 (Row.cons 13 45754 0 (Row.cons 14 0 41469 (Row.cons 15 0 45715 (Row.cons 16 0 9972 Row.nil))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 6649648 0 (Row.cons 10 1041685 0 (Row.cons 11 0 1465016 (Row.cons 12 763410 0 (Row.cons 13 0 27319 (Row.cons 14 39305 0 (Row.cons 15 27296 0 (Row.cons 16 5954 0 Row.nil))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 6138233 0 (Row.cons 11 865617 0 (Row.cons 12 0 1464965 (Row.cons 13 0 21880 (Row.cons 14 46509 0 (Row.cons 15 21862 0 (Row.cons 16 4769 0 Row.nil)))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 5170706 0 (Row.cons 12 1015036 0 (Row.cons 13 0 28978 (Row.cons 14 39226 0 (Row.cons 15 28954 0 (Row.cons 16 6316 0 Row.nil))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 5161590 0 (Row.cons 13 0 19324 (Row.cons 14 46283 0 (Row.cons 15 19308 0 (Row.cons 16 4212 0 Row.nil))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 593406117 0 (Row.cons 14 0 52 (Row.cons 15 20 0 (Row.cons 16 4 0 Row.nil))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 205462 0 (Row.cons 15 24862 0 (Row.cons 16 0 21468 Row.nil)))))))))
private def cartpoleStep10P1_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 160072 0 (Row.cons 16 0 12690 Row.nil))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 436614648 0 Row.nil))) (Pf.add (Pf.sq 56159205023847939268105718831168226565037072626849775036091932667973035981063323648 (Row.cons 0 1 0 Row.nil)) (Pf.sq 103321546514278111589782897182362051595699983877830243758185441210031384035328 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 70643591215442914822519096548346401031867124943744384907902056706311286947840 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 23330672974233346791468726359288544600953504502477487508649732416322578415616 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 58500829978781068546415498400585194109029474238794577660308691737527260807168 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 99392000586603934017369128886608184279221424373027104676151756518302347689984 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 19402923801733918364891177836874578243950806319519412040953111863350395928576 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 25974220856015789451566472556873906356279515380680235927391454717233464344576 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 76771081525343576590414581988148917651074560564726563282088934205411276357632 (Row.cons 0 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 99908745903490940762163469628597760945159439657174076497132931577181359833088 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 81966625797367934041794558940970809889921736856995791362100662484315651702784 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 101814459818038663359100648440867630078928307018691241795330864676141522747392 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 63968906008015269584902154363166567061690419333018151768724863997513553674240 (Row.cons 0 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3294069852787921541745302946350432524004938423271882127062348450134116635387101184 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 94950231396496337998865760205985701226895745328116715671724614227680858996736 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 13417256684613920910581988134576851852045988906835224197622743281091211165696 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 20686183897190266255629107963601210525663351482834738999290670641809526358016 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 39488953864215740194789187964767952284587444961464732124284949359688608120832 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 34046005266827585341164557316394120326420962858266740647600586666131792592896 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 27178678820731184607438226292452661105713204505575513207981647142254144389120 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 36237738421880993250266346698658477688465796410666027609944352149359780954112 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 30732776319569006986850384278517305555627483545449152538754257256980575944704 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 28978324097669033653628827303489385759780052196124177060719413506115379396608 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 48985691525641970230049326325451905101345015926292320972726287765001998434304 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 35618095213030088899624511305582649653216197146427131985422113177171241467904 (Row.cons 1 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 57618054996540605210877815680503559347480000775954274134080050688939582131342934016 (Row.cons 2 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 156906963044028315340013086586757544171082885037783230939354530624266280370176 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 10110290810746625604260220331058870645033809612186353529133249737240436801536 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 282429000880692256740961283665584602031626042120853167669056540683286217752576 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 278240595851935354053491712453673243471290988775268816709862802793558664282112 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil))))))))
private def cartpoleStep10P1_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 233757028886298225471627562585740063500724541427592684638247656659865942622208 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 247117883104303438829197795273078469594333512198570603897779559789597451878400 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 96245929205139114463822610840270353311276525122382926527619061949723108704256 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 84557496740917972344662342179582341936314201286245795383176105607036743450624 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 8179043102260082216429190221451206794932989617661342621900275966681628540928 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 359870437310072699868791132473765801695287265264489917165280422463237745803264 (Row.cons 2 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 1606877217065592526644416411388731092545880566077378560753194585045577012739047424 (Row.cons 3 1 0 Row.nil)) (Pf.sq 20459329016140857930279893345308866535312937738373464440575641816874700767232 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 35976869091194952811797486780019978296149857254511162169091844806851740827648 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 33737888933487626520634626876700242881763064413188153367625039350839675715584 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 27082950176369091701753167609840640318588425468576285049694285385850941341696 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 19434280546914468144043638683413830035407754531223980878806414868536027512832 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 31370296583083867824936332490868816396085437116826616780996702492613943492608 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 15348766588715230778508338490007075936538913769899677456461088977726264573952 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 36162783909165145141162994564557159113866253594593000302643256719704458264576 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 40493517376378117369394001933769761349466224278093569282070721046378304241664 (Row.cons 3 1 0 (Row.cons 12 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2316086710597126423731694580208884123263953125334810471349292867110444089007407104 (Row.cons 4 1 0 Row.nil)) (Pf.sq 4184126524818658924450990056544765696302869020295295324913860973367767597056 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 3183504298157729185016106075670888927309601112310249011510301258418241929216 (Row.cons 4 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 3444106830480630999809351391816646443758651123451935979855405618889320562688 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 5677074219312213752612634885787944416284560012702223556118310540372871217152 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 4003049060024065163269473938840068317312881669154688270731521169030060703744 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 2413119061473781198281410937458227064385051776198658061324420486742228860928 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 2776185399270937860164825607408286408339575407794087795791517213226390519808 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1675556749730766923219315774084498860892953596786109738350809977714001313792 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 6897922873253005983449527542072204674184476686254229258300771424224703152128 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 1154688215972774289314679986720634744586617579312805858517832394091245076480 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 1907402274717882931679483203830495282133613496034716647490723231505106075648 (Row.cons 4 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 573949226199103284563074297506957436625834222125689345927315514451149455360 (Row.cons 4 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 3201071730565320108702406580424081191491715829298306293852445885675207292365045760 (Row.cons 5 1 0 Row.nil))) (Pf.add (Pf.sq 3617571052909314380875289589480089721978606121090024624048102559477072396288 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 3107587211852266041494160609304715757246088776918410420714033319532094816256 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil))))))))
private def cartpoleStep10P1_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2380536546442307680434421122504867065008531604463065389833547530224405577728 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 8328275200955052207223432986206926120243681136737255922635621518140596289536 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 10379543232684675670486916776034280854966675234356016510695475342695985053696 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 1291323643230861275192830256587893739179054939802051494857463444797072080896 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 7403434288738769869143388265905942432589780083357451953857288109627266826240 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 99702627725736484473282483186453909686108720211973404175877824937004630016 (Row.cons 5 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 1757383329763997286632486552855126138889021585559675706872579654977515945984 (Row.cons 5 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 439296154973219385070222210633932670048513086078645104236094666844825190400 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 3378501461202836041842337081166675837331152157403014604163827882888888582144 (Row.cons 5 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 3156435540117528886152049100128254207076700999331036240167428971093200478354276352 (Row.cons 6 1 0 Row.nil))) (Pf.add (Pf.sq 1957204130769214869404535502180381154831537933437050389699543781909228158976 (Row.cons 6 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 2338718865327103654446353936735330567792130335200685017695817795952405643264 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 14508098879871323022492513385289774710368404110418620044128145708130485927936 (Row.cons 6 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 5797570457499275439902006445650635535440718303257707262134847785854765629440 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 6018136467250008277420846373497284714850150843790328475664731734998943531008 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 4274617305123776053439078347568862545051951695240645424099574865582765375488 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 4796575676092506020991406629165287148944471713478975248106851085056034734080 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 1855229387722447109446949086714627528728420957458135277065118760898318565376 (Row.cons 6 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 1319703624208864073486761972693576867839533899895616124372291744405334786048 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 1527508304964381158562635036950875827187384339938694293161680186259707789312 (Row.cons 6 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3481048034085712490195601599306184545961855332345516067976491107147369319512408064 (Row.cons 7 1 0 Row.nil)) (Pf.sq 3612677714749439871149998347573735310932818284828755819980492329802398695424 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 8870938810964153866138065535390181800493554481892096906308385310285263536128 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 7344562392400646360036569798400719405480372123824838556541751777998258831360 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6096126200968741648218859114741015102462848375175853843738068258727875575808 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 7790201252266566273227444549672084661919687779048908246022040804604755574784 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 3500565747092173952986908173346907309483202470684820060778432286311002931200 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 3090436746172207094933750557255238758666108225290634445206915171088242573312 (Row.cons 7 1 0 (Row.cons 14 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3768208568674365226099840570930148079503804025516615481001079813185715830784 (Row.cons 7 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 1411476145382138200168281921394274475280776295898565754396287829009194024960 (Row.cons 7 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 3428036893592327659782968054177965745269903010356716572640074920813682379773181952 (Row.cons 8 1 0 Row.nil)) (Pf.sq 46897366426441880935619166084172387949405285465897776642329352100716216320 (Row.cons 8 1 0 (Row.cons 9 0 1 Row.nil))))))))
private def cartpoleStep10P1_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 9498438687068005135127846103632546677604956858532856281517206850188871729152 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 218288433456291951468986458412097761010123674571804985966680316150324133888 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8151569789238173402573740931865047437584575393722777515663795410438662914048 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3324529804770933833024597290323669498292984485240642181302456943458778087424 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1993120444766197358902980655419389385616733050360157646250148833717590687744 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2567760219591695304296163744780855934457172837551131465915441324843409080320 (Row.cons 8 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 265482574975645826647465318998348061053984357723506089230881656792663719936 (Row.cons 8 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 137303819383831904516047158777376936228226107399615775847270322752195487262358634496 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 11860395732344752617846492863356163990095490077642838990744256865202809602048 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 7934661705051239563862241424625405081664941940945406607008147599133098639360 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 16183663447467055355423198804998217287561769640028313469671172364039136215040 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 3316420252813454920574361452185493993386354432198341977100140977495813914624 (Row.cons 9 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 8582905514819693426362765981030481673334321080431674431779272600703897436160 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 474847050405537579139298638080521628154088748394294765381736829121615364096 (Row.cons 9 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 6608953561520667699880411214331647201681775576244002246332864458653058465792 (Row.cons 9 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 114711186233868173039454696770633489825208526379482622509814357352460299202834989056 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 17134137445615317847409776208571697847746074112130758254115379387519656263680 (Row.cons 10 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 1086141626087124604356182399558260049503135921168398072959036762147742810112 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 4410678332604405227944567124637791824821572857518012424648048868130744696832 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 18532420167836242330850767764716591674313855158399369961840711556362496114688 (Row.cons 10 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 21420894922563098502550952291702305680568887308053451388165485133212084600832 (Row.cons 10 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 10964259183184772234558389292686390451298333186478291659648844394936261410816 (Row.cons 10 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 81985222856674069728833987513972080606668823670551903402161831093140474886375866368 (Row.cons 11 1 0 Row.nil)) (Pf.sq 11092728289683931788897699838306815003070258128886271234986639620838061506560 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 13796791097878393937431912576611779913187887917528795664979985636577282883584 (Row.cons 11 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 17696062278407275508901933723996545068490664226163641654288364865514553475072 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 5311342427367880221077227895153219092315537676168303529323647954288105226240 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 10492255652274112367699513774021126957630654294980531093527834525794851356672 (Row.cons 11 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 83557940005055430807197306856687799023726137538772087664812928616646517054913904640 (Row.cons 12 1 0 Row.nil)) (Pf.sq 544810053122953524252524758256423835165585640045185973891419337178268827648 (Row.cons 12 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 4381561416038332300278585327024868691980755905027710696147055097688929337344 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 6946159084532161065406898516250778111237631858406302992644995067179444469760 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil))))))))
private def cartpoleStep10P1_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 10368983560774086107892141599564997006024425037628595819266076680633572130816 (Row.cons 12 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 2429703025823480868694426066514808996395089700697987564868320304131110171091443721961472 (Row.cons 13 1 0 Row.nil))) (Pf.add (Pf.sq 1520787885113709677368861984180370194893101812008923443936392487283528730411008 (Row.cons 13 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 685281206796479360740855107669521924597992179091353213233616975592440989745152 (Row.cons 13 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1335863628469854330789521845155479199483844667134087837756851819636334738276352 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 87971624800920730382886064410982479316292848548529766986293543641396283860582400 (Row.cons 14 1 0 Row.nil))) (Pf.add (Pf.sq 343302209992200883491577866884931734044044934932985790638643275313233002496 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 55448630150115389468250828597533622484992209482416885584175719614003544064 (Row.cons 14 1 0 (Row.cons 16 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 86630411462731086215585238917353468465703976409549435068485542823697291681988608 (Row.cons 15 1 0 Row.nil)) (Pf.sq 206921257223127892911081415506927500089936698094640359310327638753726693376 (Row.cons 15 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.sq 1433368346993414087983699838165748655638363915163229355676245638799820525323813912576 (Row.cons 16 1 0 Row.nil))))
private def cartpoleStep10P1 : Prf := ⟨216, 292, 17, (Pf.add (Pf.add (Pf.add cartpoleStep10P1_c0 cartpoleStep10P1_c1) (Pf.add cartpoleStep10P1_c2 cartpoleStep10P1_c3)) (Pf.add cartpoleStep10P1_c4 cartpoleStep10P1_c5))⟩
private def cartpoleStep10P2_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 12134455934531970942688836240823127707187451234577966085893365917745968748429312 57) (Pf.ez 11546561097986138836522880404037277606578105071728300182732800 0 56)) (Pf.add (Pf.gg 3274484797258228093918969599242383050584163010375307472404480 55 58) (Pf.ez 11425029551746692962752429037658023783495418690108938914889728 0 53))) (Pf.add (Pf.add (Pf.gg 3305969743099060866082622264663678157366608546716249371967488 52 58) (Pf.ez 8558373533836105151734604089562313353739069432175986321915904 0 50)) (Pf.add (Pf.gg 965062447640071767394063696995552187731417877922488313184256 49 58) (Pf.ez 8452121757402403438065729297344471798525680798653116206546944 0 47)))) (Pf.add (Pf.add (Pf.add (Pf.gg 1017341288690452159432178574008919524478331821977680826335232 46 58) (Pf.ez 277764110574076201367757742865483752536831585147170823149191168 0 44)) (Pf.add (Pf.gg 18160853090405892161729192326500122342975040962326725681561271062083461731080732672 42 58) (Pf.ez 232126998493848554069999411670078375190691754509894618550632448 0 41))) (Pf.add (Pf.add (Pf.gg 15266123855909492246533236032922777855542647229573650130633491174719405960487501824 39 58) (Pf.ez 165527376809197326221537941143317417953843086591228602927284224 0 38)) (Pf.add (Pf.gg 10889616827636762521343903684926576208390123789096745249498196988373463840770228224 36 58) (Pf.ez 168705302928523142699638764599507686508874461074494238886985728 0 35))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 11074611934763984112170020081755487076800644689608061830446010303938313921325170688 33 58) (Pf.gg 4158081077076771213686800608146144618247880704 31 32)) (Pf.add (Pf.ez 357882170919196045380237557424400842383310193380048634904576 0 30) (Pf.gg 1413792635267609925331962824671055485406253180819698935136256 29 58))) (Pf.add (Pf.add (Pf.ez 176501491435849829981785747630157921749523123595632510500864 0 27) (Pf.ez 0 44601484130161227337474034328948369734500352 24)) (Pf.add (Pf.hh 7 11) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 131258218 0 (Row.cons 1 66924917 0 (Row.cons 2 195655167 0 (Row.cons 3 47852498 0 (Row.cons 4 0 29 (Row.cons 5 0 4324 (Row.cons 6 4278 0 (Row.cons 7 0 2884 (Row.cons 8 2848 0 (Row.cons 9 0 12903 (Row.cons 10 12334 0 (Row.cons 11 0 32178 (Row.cons 12 32796 0 Row.nil))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 39815955 0 (Row.cons 2 118725934 0 (Row.cons 3 29772545 0 (Row.cons 4 0 34 (Row.cons 5 0 6442 (Row.cons 6 6374 0 (Row.cons 7 0 2729 (Row.cons 8 2695 0 (Row.cons 9 0 38620 (Row.cons 10 29911 0 (Row.cons 11 0 6852 (Row.cons 12 6984 0 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 45804022 0 (Row.cons 3 12686504 0 (Row.cons 4 0 118 (Row.cons 5 0 15187 (Row.cons 6 15037 0 (Row.cons 7 0 12109 (Row.cons 8 11959 0 (Row.cons 9 0 563005 (Row.cons 10 469791 0 (Row.cons 11 0 92295 (Row.cons 12 94067 0 Row.nil))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 1195859 0 (Row.cons 4 326 0 (Row.cons 5 15871 0 (Row.cons 6 0 15815 (Row.cons 7 41018 0 (Row.cons 8 0 40509 (Row.cons 9 1116363 0 (Row.cons 10 0 936732 (Row.cons 11 0 1921198 (Row.cons 12 1958083 0 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 1891286 0 (Row.cons 5 0 395095 (Row.cons 6 0 577627 (Row.cons 7 0 202870 (Row.cons 8 0 386720 (Row.cons 9 17796 0 (Row.cons 10 0 17738 (Row.cons 11 16346 0 (Row.cons 12 0 16323 (Row.cons 13 63935 0 (Row.cons 14 0 128672 (Row.cons 15 0 63855 (Row.cons 16 0 167 Row.nil)))))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1241716 0 (Row.cons 6 0 183358 (Row.cons 7 0 65247 (Row.cons 8 0 122361 (Row.cons 9 0 15738 (Row.cons 10 12273 0 (Row.cons 11 28481 0 (Row.cons 12 0 28921 (Row.cons 13 20343 0 (Row.cons 14 0 76545 (Row.cons 15 0 20318 (Row.cons 16 0 53 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 1146198 0 (Row.cons 7 0 111923 (Row.cons 8 0 215203 (Row.cons 9 29503 0 (Row.cons 10 0 26276 (Row.cons 11 0 12345 (Row.cons 12 12769 0 (Row.cons 13 35474 0 (Row.cons 14 0 38519 (Row.cons 15 0 35430 (Row.cons 16 0 93 Row.nil))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 1050423 0 (Row.cons 8 0 103484 (Row.cons 9 0 44616 (Row.cons 10 36643 0 (Row.cons 11 77462 0 (Row.cons 12 0 78857 (Row.cons 13 17391 0 (Row.cons 14 0 75783 (Row.cons 15 0 17369 (Row.cons 16 0 46 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 962408 0 (Row.cons 9 61081 0 (Row.cons 10 0 52889 (Row.cons 11 0 63846 (Row.cons 12 65273 0 (Row.cons 13 38080 0 (Row.cons 14 0 32276 (Row.cons 15 0 38032 (Row.cons 16 0 100 Row.nil)))))))))))))))
private def cartpoleStep10P2_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 5837662 0 (Row.cons 10 225723 0 (Row.cons 11 359731 0 (Row.cons 12 0 366641 (Row.cons 13 0 585 (Row.cons 14 0 1259 (Row.cons 15 584 0 (Row.cons 16 2 0 Row.nil))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 5351668 0 (Row.cons 11 0 344469 (Row.cons 12 351086 0 (Row.cons 13 621 0 (Row.cons 14 1338 0 (Row.cons 15 0 621 (Row.cons 16 0 2 Row.nil))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 4155846 0 (Row.cons 12 971163 0 (Row.cons 13 77 0 (Row.cons 14 104 0 (Row.cons 15 0 77 Row.nil)))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 4072109 0 (Row.cons 13 0 109 (Row.cons 14 0 153 (Row.cons 15 109 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 458183014 0 (Row.cons 14 0 37 (Row.cons 15 16 0 Row.nil)))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 150975 0 (Row.cons 15 9389 0 (Row.cons 16 0 237 Row.nil))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 122725 0 (Row.cons 16 0 142 Row.nil))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 11065568 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 33485758998936892295172294046478050955427393380065599733300964079459100746540122112 (Row.cons 0 1 0 Row.nil)) (Pf.sq 392528373608455302888746519481094564208125608063852291299030802516836039524352 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))) (Pf.add (Pf.sq 226329342714624090008952532202743810771829666544469978697511966462094973337600 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 335235877999761266490515542699460863049966757625850661102946061859784612642816 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 367144031863674925320798039552151711896998983176077628991566325802614220914688 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 20870157604518211895766733883908276341381681529351513253059244771498023452672 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 421801435836512086947256353936670938846456555451841083735191790718038394798080 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 323679165563738025642561263887778646108732332301800276858398438581830070304768 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 142749677206677295977330415987943800579904058187658674600030684136620341329920 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 200790960642758205038711272052065548271550893855913673449524478508768220413952 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 194669114582399375064283517780745712469496299680175963493623042921423593013248 (Row.cons 0 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 419252468256245377326181089531681018840515405859293408657855981964723939704832 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 226927551083007225801216260770685545384196018730019088368255800338332845604864 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1962109544454897057262109001354004766018547623032609878826406939191733570085322752 (Row.cons 1 1 0 Row.nil))) (Pf.add (Pf.sq 530111735523321440673741799443859533189652028855039267827467530007749458919424 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 10063443696104535357030647809922758357272365746270236923195067006507278139392 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 252241959820928694163390698473069261557833138013223385206836424215576604311552 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 134739876788274699985468840817317371179791403199416149251950868406662099632128 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 146057001127007566674361261827061290846273123096465231179188829120770770731008 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 79271489772323863438525801760766329507682717243983939815709935919177572286464 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 44781379847059849361548674095436920562054955915972397157103572215167763611648 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 210441994269438644959960663224864444057218747898416237605793591636099283812352 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 132474345582307902133157285018024169083166237215842616708280848616581991759872 (Row.cons 1 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 309704867689364700482504375083857850594411707028350521220467951332006821888000 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil))))))))
private def cartpoleStep10P2_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 89864599646119789727927828423176668520377349269813871432571729797678198947840 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 34352951465193321355374562214118374145484515519193630112166134159280144744190050304 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 3366991824398991092561469549837064657335668389498917457100520603843295182848 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 865406942950219427490170115135277187460755727278490930963483951266572162564096 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 521297707335363303877510079602644691579272837786675542600773595982206284595200 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 483773215327999559960243620583062631491510590169167439385452241675876839718912 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 218954048808415923260960361613806786782698065775297777776159641182849875312640 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 40322202309188216679940722790860349711291296932966659047010298569142837444608 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 767736816865358957865726467150675896578315452378350430071860730023995741569024 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 239549706853599034880568175432783063780573334122292569374611269396851236798464 (Row.cons 2 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 820205716773105779545507453013223571073440811188292653176002449515805541400576 (Row.cons 2 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 153715023347317240143905494153526136839324669042493013523099364607521852489728 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 957211650137595418341172827869617217290039924182902565157193162345502021137727488 (Row.cons 3 1 0 Row.nil)) (Pf.sq 218417604107988882176117164014009762677215840210292123349372666918273053360128 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 136755715444799302513452222980389997890456832310027169597949787442323648413696 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 120421051811010157972874750872082501937256424455491670748772953143474422546432 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 52493694911502864682684396161882500045320333175923676374215822057916491366400 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 10057085053066139951324045932670737060343191454235499369830231264558896381952 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 194435829971219682970514891035356699958002261542069142884639454342175193563136 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 54551536339710650025629066680148809607403256670066767161202323494326358769664 (Row.cons 3 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 195799171920115350029425578960402521095955001203787393932584207160942220279808 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 27341125451956980074928031760348775497055221262227031774591519145314631024640 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 1379469100098172541617717439408148112829039629890093736947612480312152773212766208 (Row.cons 4 1 0 Row.nil)) (Pf.sq 2112941254422104186820852797260123892431214406546781923924169072442746077184 (Row.cons 4 1 0 (Row.cons 5 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1099381789801998020826457764622961301392110504400649969734743679826726486016 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 5242212588647352617161205717208645909937593553194891664521901681660917710848 (Row.cons 4 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 4043079371260610795398130672757084808497007797468077100520619804979101696000 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 3183915556511431897335386019003295435185058311986178460458083397214970839040 (Row.cons 4 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 931334508204233838277756929761930609016463751089156145879462904628640743424 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 3405435140076015238409409955988683130428851951831776637189232259511640653824 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 3274528217153468379793124803102406490154244249933777125376473067407586361344 (Row.cons 4 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 1046331031278951608700451295477562681262131457845681815616414858313478438912 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil))))))))
private def cartpoleStep10P2_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2960384845924839779238238633228426685084230351302371264255228836797782949888 (Row.cons 4 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 5841550972638718917137060691153086901722588412561975861355457797375221825536 (Row.cons 4 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 3815513138135267750298918387610194811954903926411871310450163754215636205568 (Row.cons 4 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1908298540004331704423059025243525991203200417271876171361959870877963574499606528 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 352492891169634464315655286154074520933035488535658152531815599682101444608 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 2584752319097493672340828113713781971121107467840614957614251459482402947072 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 4753163691571193374768442014791564658848554238044023516674878807688337162240 (Row.cons 5 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 3452998911270093387363907835944094050064909427648621756640252169360578183168 (Row.cons 5 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1154047908393196961460752962487203702929802382345582506275280837985704083456 (Row.cons 5 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 4965730577305995948857645060593834765758595943277899252187329391257131679744 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8239435921979164070151572808747696248619730462047478706897569506331851751424 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1174932592838585207481530533726453981948919438095370095991202636286920753152 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2464672529372016145623468901296801434009383788809117877126791421946518044672 (Row.cons 5 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2722483569194046163282876101701382291050221798489247191709074792892541698048 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 1172724034007612227069551411850525333804135083224275572293550628535304978432 (Row.cons 5 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1881270354380412176730276327949064598740492723988971365103261373407941653788884992 (Row.cons 6 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2174471105766181817432981616724861916074698843880974158456060044474429997056 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 2570734872267162037288548124557497332427179265518136902520716372783866576896 (Row.cons 6 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 222498498727834195379321659488086746536118851044828921765329455926841704448 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 1226833725366450247163039897810777213351351777566091402886024818449891459072 (Row.cons 6 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4485258603627824060231587096485557361860759541071285621763135104893119889408 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 3280821045156709192558772981447869096102611612119887123248612677549457145856 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2803399643363818733126761179430718137454758600078972803681800226892364644352 (Row.cons 6 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 4733193732605912975787823936156912375924633894653857893170051184018661048320 (Row.cons 6 1 0 (Row.cons 14 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 309122317126402561475415280315525692989832719754539443419174297459746668544 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 2862368164150797310126603733518013042920500875137196586409108833860505829376 (Row.cons 6 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.add (Pf.sq 2075310428610125723722017638169405621543556515009426852939197078406013723235844096 (Row.cons 7 1 0 Row.nil)) (Pf.sq 1461624234337918436647782857489579342218286053690355783106098730019319709696 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 985293308467820886294185746898668153591920316867044384615001958189587496960 (Row.cons 7 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 3448084867871178505947254289770152807942764238060436441412976452113233084416 (Row.cons 7 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 3755136661093543898286439143326995393296861625123324768865601992305839964160 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 361582491108357636823706859624693363453913599052006551624964644084845117440 (Row.cons 7 1 0 (Row.cons 12 0 1 Row.nil))))))))
private def cartpoleStep10P2_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1817091778183019633955822523420295261121327970193019372243189377641878650880 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 864687290468565839990324038921974530419975398841701354079678287297143373824 (Row.cons 7 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 4052698553089072265417901207573207068653838737349478814804879061690722811904 (Row.cons 7 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 3956343272341529204381524580979957516312168804989008048108255061002260840448 (Row.cons 7 1 0 (Row.cons 16 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2044167319584965407078253799239133985578492463138301776146901092715793206480994304 (Row.cons 8 1 0 Row.nil)) (Pf.sq 1068562878141849038389586076377040465675742946616280098403037812949726003200 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 963173211426357129355457354360070287016814512611238295705706068052310753280 (Row.cons 8 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 2472833600337937889963786112651097726384160284747899969235735966669273563136 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1304430059543416555825168857970357810513259595740203058925717078298066944000 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3879823610594662223670235442734892135120843359814554972371168154932998045696 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 2151096890300512233766500749335927027476885149055567533709866014846870355968 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 750716753633103204286853264651596612514012025120917286378138084871097024512 (Row.cons 8 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2755756888331923471302099059713419830756488594844080625291513322175478104064 (Row.cons 8 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 81874828455200778551911790339683140278822200110080064489588434093026932072684453888 (Row.cons 9 1 0 Row.nil))) (Pf.add (Pf.sq 22276670059087047668810137410089483174520110113948746298686307161817854509056 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 9577677636875507597971384535687349206824548040642344489557027790802311446528 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 8827292167067050340746328139317141891532253668752091381733537507093956788224 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 5287414072783557336426191596578704645071889681361788799136899482804193067008 (Row.cons 9 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 7608612963948676811713181234206946145288490128736629512438565829740903530496 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 5472160018994447147888245141500136062383100966328845706445489931226852622336 (Row.cons 9 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 18896726132897732399136226464947591438869395674770548083732450311366191874048 (Row.cons 9 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 68403326388113430360156159966713341360467934021049058220324743371161966822956204032 (Row.cons 10 1 0 Row.nil))) (Pf.add (Pf.sq 10059523058076690808791142016212219738787422213534420026905699419486859296768 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 514297432523792441748275702589297105640299287279220694931045817584852140032 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 13396627844691477049036445431716957977454772619322356652511662482081399701504 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 7660872987286574960711637205596107782014449925873903679434256463163511799808 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 15774348478624294179445593173830016016078704171324776524630703702422495166464 (Row.cons 10 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 13065854749275192488959847322261469255620600770722118706468943346131594641408 (Row.cons 10 1 0 (Row.cons 16 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 48887209526456317959741022681219789869275041210012358862314035643706172866167832576 (Row.cons 11 1 0 Row.nil)) (Pf.sq 4956958457699225142283815485892880666408530583774270690875717822968682774528 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 13305303937030744309001108742147308376667939545402598097613751961552087416832 (Row.cons 11 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 11171720046302853697395992789957293066046681888699633884779472515278017921024 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil))))))))
private def cartpoleStep10P2_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 11623693439635223442192630476303511125178226844333283413448402934423388946432 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 7858038517109170724694140765042405545091829729136370975472733255200478855168 (Row.cons 11 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 49826529123608366745391884290251398636650300666582871317679099726926420945944969216 (Row.cons 12 1 0 Row.nil)) (Pf.sq 9390433258487079602418279609143773506299549454227361902315468508610636546048 (Row.cons 12 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1094173989154884914653654284575233000456668194385131827240248135645671718912 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 11446201228834810513271170859793332861617541674895977582409288298959942451200 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 8724463048246217730877337711725076489316184596175724792448171058683571077120 (Row.cons 12 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 1448864361902804333307837494960888695363037420398448209725789061418802896692622460452864 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 271232670194952914520231435134805698797564206637593067367579643790508458770432 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 1193187884469504918463390148851073271196288932604485072689271391921975486054400 (Row.cons 13 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 135721489167352465929402136819528699225462377520372106211506227006265291177984 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 53087214840920423558260548623749928097160796973639951883975833198589896908865536 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 869621225841116136634942665634890761649377742248790089260186748410040156160 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 377698068828113603267367014563110217885386938502024404231269138147416473600 (Row.cons 14 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 50840863720625143138780398691454988301391702844318607385030378900735791193915392 (Row.cons 15 1 0 Row.nil)) (Pf.sq 82337833917211425984096637436964913647741730037992711603088913989925601280 (Row.cons 15 1 0 (Row.cons 16 1 0 Row.nil))))))) (Pf.sq 854738359336276462441157916370344689779223226586429132611775008749238516254999838720 (Row.cons 16 1 0 Row.nil)))
private def cartpoleStep10P2 : Prf := ⟨214, 292, 17, (Pf.add (Pf.add (Pf.add cartpoleStep10P2_c0 cartpoleStep10P2_c1) (Pf.add cartpoleStep10P2_c2 cartpoleStep10P2_c3)) (Pf.add cartpoleStep10P2_c4 cartpoleStep10P2_c5))⟩
private def cartpoleStep10 : Step := Step.rng 20 0 491033096871739392 25040013928179957760 0 cartpoleStep10P1 cartpoleStep10P2
private def cartpoleStep11P1_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 631929199912280615472022107055485956645176737237460618935186239037716920532992 60) (Pf.ez 12125896103076503440364310006368685111599115153780953166381056 0 59)) (Pf.add (Pf.ez 11224077707526427400138031037428171499722096476353167362097152 0 56) (Pf.ez 13039650398283141878731286467679973601933440912613108374044672 0 53))) (Pf.add (Pf.add (Pf.ez 21162006555906593083685602144076072735505351349417836743229440 0 50) (Pf.gg 6111429778548006229867657429637278763017903847108368700276736 49 61)) (Pf.add (Pf.ez 466308430071083390267148619135017771487928415302266176298549248 0 47) (Pf.gg 4661028234552343198036939701914121523444807147501091940497048145292775363180494848 45 61)))) (Pf.add (Pf.add (Pf.add (Pf.ez 389484558649816008425557796832540852903110632062658621042851840 0 44) (Pf.ez 278811384234280761213216034617830468573120351235509885157244928 0 41)) (Pf.add (Pf.ez 283929454144065390452002440519868947553889933465278646897868800 0 38) (Pf.gg 6973787705610909427213681825418987825801461760 34 35))) (Pf.add (Pf.add (Pf.ez 599977156177343941989310631201559141862035047447061956919296 0 33) (Pf.gg 2371165523524258968982583846475533331456577709314124745277440 32 61)) (Pf.add (Pf.ez 296145990119394482133401183898888076828910907918616560140288 0 30) (Pf.ez 178406837067321830762997571295280702219616256 0 27))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 5424 14) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 29821806 0 (Row.cons 1 15340112 0 (Row.cons 2 44846856 0 (Row.cons 3 10968451 0 (Row.cons 4 0 9063 (Row.cons 5 0 19987 (Row.cons 6 18500 0 (Row.cons 7 0 19338 (Row.cons 8 31383 0 (Row.cons 9 0 95340 (Row.cons 10 91086 0 (Row.cons 11 0 238560 (Row.cons 12 242940 0 Row.nil))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 8945848 0 (Row.cons 2 26843008 0 (Row.cons 3 6735524 0 (Row.cons 4 0 8538 (Row.cons 5 0 29807 (Row.cons 6 27590 0 (Row.cons 7 0 18217 (Row.cons 8 29564 0 (Row.cons 9 0 287126 (Row.cons 10 222000 0 (Row.cons 11 0 47776 (Row.cons 12 48653 0 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 98801020 0 (Row.cons 3 295733 0 (Row.cons 4 0 3995 (Row.cons 5 0 7345 (Row.cons 6 6803 0 (Row.cons 7 0 8524 (Row.cons 8 13833 0 (Row.cons 9 0 437699 (Row.cons 10 365067 0 (Row.cons 11 0 72009 (Row.cons 12 73331 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 2807149 0 (Row.cons 4 0 26053 (Row.cons 5 0 63744 (Row.cons 6 59002 0 (Row.cons 7 0 55589 (Row.cons 8 90215 0 (Row.cons 9 0 3422467 (Row.cons 10 2850889 0 (Row.cons 11 0 2073144 (Row.cons 12 2111201 0 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 2539236 0 (Row.cons 5 0 150924 (Row.cons 6 0 360281 (Row.cons 7 0 170842 (Row.cons 8 0 783254 (Row.cons 9 1459133 0 (Row.cons 10 1470108 0 (Row.cons 11 1044238 0 (Row.cons 12 1066360 0 (Row.cons 13 79867 0 (Row.cons 14 0 160703 (Row.cons 15 0 79800 (Row.cons 16 0 17407 Row.nil))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1257838 0 (Row.cons 6 0 39251 (Row.cons 7 0 24105 (Row.cons 8 0 88128 (Row.cons 9 0 9239 (Row.cons 10 329708 0 (Row.cons 11 14890 0 (Row.cons 12 240380 0 (Row.cons 13 9583 0 (Row.cons 14 0 78206 (Row.cons 15 0 9575 (Row.cons 16 0 2089 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 1151774 0 (Row.cons 7 0 50617 (Row.cons 8 0 253925 (Row.cons 9 642429 0 (Row.cons 10 316113 0 (Row.cons 11 438754 0 (Row.cons 12 228103 0 (Row.cons 13 25310 0 (Row.cons 14 11416 0 (Row.cons 15 0 25288 (Row.cons 16 0 5516 Row.nil))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 1299961 0 (Row.cons 8 0 109628 (Row.cons 9 61941 0 (Row.cons 10 340394 0 (Row.cons 11 61253 0 (Row.cons 12 248536 0 (Row.cons 13 11659 0 (Row.cons 14 0 79120 (Row.cons 15 0 11650 (Row.cons 16 0 2541 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 1554097 0 (Row.cons 9 1054162 0 (Row.cons 10 660478 0 (Row.cons 11 729855 0 (Row.cons 12 476833 0 (Row.cons 13 45754 0 (Row.cons 14 0 41469 (Row.cons 15 0 45715 (Row.cons 16 0 9972 Row.nil))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 6649648 0 (Row.cons 10 1041685 0 (Row.cons 11 0 1465016 (Row.cons 12 763410 0 (Row.cons 13 0 27319 (Row.cons 14 39305 0 (Row.cons 15 27296 0 (Row.cons 16 5954 0 Row.nil))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 6138233 0 (Row.cons 11 865617 0 (Row.cons 12 0 1464965 (Row.cons 13 0 21880 (Row.cons 14 46509 0 (Row.cons 15 21862 0 (Row.cons 16 4769 0 Row.nil)))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 5170706 0 (Row.cons 12 1015036 0 (Row.cons 13 0 28978 (Row.cons 14 39226 0 (Row.cons 15 28954 0 (Row.cons 16 6316 0 Row.nil))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 5161590 0 (Row.cons 13 0 19324 (Row.cons 14 46283 0 (Row.cons 15 19308 0 (Row.cons 16 4212 0 Row.nil))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 593406117 0 (Row.cons 14 0 52 (Row.cons 15 20 0 (Row.cons 16 4 0 Row.nil))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 205462 0 (Row.cons 15 24862 0 (Row.cons 16 0 21468 Row.nil)))))))))
private def cartpoleStep11P1_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 160072 0 (Row.cons 16 0 12690 Row.nil))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 436614648 0 Row.nil))) (Pf.add (Pf.sq 56159205023847939268105718831168226565037072626849775036091932667973035981063323648 (Row.cons 0 1 0 Row.nil)) (Pf.sq 103321546514278111589782897182362051595699983877830243758185441210031384035328 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 70643591215442914822519096548346401031867124943744384907902056706311286947840 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 23330672974233346791468726359288544600953504502477487508649732416322578415616 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 58500829978781068546415498400585194109029474238794577660308691737527260807168 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 99392000586603934017369128886608184279221424373027104676151756518302347689984 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 19402923801733918364891177836874578243950806319519412040953111863350395928576 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 25974220856015789451566472556873906356279515380680235927391454717233464344576 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 76771081525343576590414581988148917651074560564726563282088934205411276357632 (Row.cons 0 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 99908745903490940762163469628597760945159439657174076497132931577181359833088 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 81966625797367934041794558940970809889921736856995791362100662484315651702784 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 101814459818038663359100648440867630078928307018691241795330864676141522747392 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 63968906008015269584902154363166567061690419333018151768724863997513553674240 (Row.cons 0 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3294069852787921541745302946350432524004938423271882127062348450134116635387101184 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 94950231396496337998865760205985701226895745328116715671724614227680858996736 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 13417256684613920910581988134576851852045988906835224197622743281091211165696 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 20686183897190266255629107963601210525663351482834738999290670641809526358016 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 39488953864215740194789187964767952284587444961464732124284949359688608120832 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 34046005266827585341164557316394120326420962858266740647600586666131792592896 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 27178678820731184607438226292452661105713204505575513207981647142254144389120 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 36237738421880993250266346698658477688465796410666027609944352149359780954112 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 30732776319569006986850384278517305555627483545449152538754257256980575944704 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 28978324097669033653628827303489385759780052196124177060719413506115379396608 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 48985691525641970230049326325451905101345015926292320972726287765001998434304 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 35618095213030088899624511305582649653216197146427131985422113177171241467904 (Row.cons 1 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 57618054996540605210877815680503559347480000775954274134080050688939582131342934016 (Row.cons 2 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 156906963044028315340013086586757544171082885037783230939354530624266280370176 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 10110290810746625604260220331058870645033809612186353529133249737240436801536 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 282429000880692256740961283665584602031626042120853167669056540683286217752576 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 278240595851935354053491712453673243471290988775268816709862802793558664282112 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil))))))))
private def cartpoleStep11P1_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 233757028886298225471627562585740063500724541427592684638247656659865942622208 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 247117883104303438829197795273078469594333512198570603897779559789597451878400 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 96245929205139114463822610840270353311276525122382926527619061949723108704256 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 84557496740917972344662342179582341936314201286245795383176105607036743450624 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 8179043102260082216429190221451206794932989617661342621900275966681628540928 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 359870437310072699868791132473765801695287265264489917165280422463237745803264 (Row.cons 2 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 1606877217065592526644416411388731092545880566077378560753194585045577012739047424 (Row.cons 3 1 0 Row.nil)) (Pf.sq 20459329016140857930279893345308866535312937738373464440575641816874700767232 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 35976869091194952811797486780019978296149857254511162169091844806851740827648 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 33737888933487626520634626876700242881763064413188153367625039350839675715584 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 27082950176369091701753167609840640318588425468576285049694285385850941341696 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 19434280546914468144043638683413830035407754531223980878806414868536027512832 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 31370296583083867824936332490868816396085437116826616780996702492613943492608 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 15348766588715230778508338490007075936538913769899677456461088977726264573952 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 36162783909165145141162994564557159113866253594593000302643256719704458264576 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 40493517376378117369394001933769761349466224278093569282070721046378304241664 (Row.cons 3 1 0 (Row.cons 12 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2316086710597126423731694580208884123263953125334810471349292867110444089007407104 (Row.cons 4 1 0 Row.nil)) (Pf.sq 4184126524818658924450990056544765696302869020295295324913860973367767597056 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 3183504298157729185016106075670888927309601112310249011510301258418241929216 (Row.cons 4 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 3444106830480630999809351391816646443758651123451935979855405618889320562688 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 5677074219312213752612634885787944416284560012702223556118310540372871217152 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 4003049060024065163269473938840068317312881669154688270731521169030060703744 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 2413119061473781198281410937458227064385051776198658061324420486742228860928 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 2776185399270937860164825607408286408339575407794087795791517213226390519808 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1675556749730766923219315774084498860892953596786109738350809977714001313792 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 6897922873253005983449527542072204674184476686254229258300771424224703152128 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 1154688215972774289314679986720634744586617579312805858517832394091245076480 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 1907402274717882931679483203830495282133613496034716647490723231505106075648 (Row.cons 4 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 573949226199103284563074297506957436625834222125689345927315514451149455360 (Row.cons 4 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 3201071730565320108702406580424081191491715829298306293852445885675207292365045760 (Row.cons 5 1 0 Row.nil))) (Pf.add (Pf.sq 3617571052909314380875289589480089721978606121090024624048102559477072396288 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 3107587211852266041494160609304715757246088776918410420714033319532094816256 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil))))))))
private def cartpoleStep11P1_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2380536546442307680434421122504867065008531604463065389833547530224405577728 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 8328275200955052207223432986206926120243681136737255922635621518140596289536 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 10379543232684675670486916776034280854966675234356016510695475342695985053696 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 1291323643230861275192830256587893739179054939802051494857463444797072080896 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 7403434288738769869143388265905942432589780083357451953857288109627266826240 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 99702627725736484473282483186453909686108720211973404175877824937004630016 (Row.cons 5 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 1757383329763997286632486552855126138889021585559675706872579654977515945984 (Row.cons 5 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 439296154973219385070222210633932670048513086078645104236094666844825190400 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 3378501461202836041842337081166675837331152157403014604163827882888888582144 (Row.cons 5 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 3156435540117528886152049100128254207076700999331036240167428971093200478354276352 (Row.cons 6 1 0 Row.nil))) (Pf.add (Pf.sq 1957204130769214869404535502180381154831537933437050389699543781909228158976 (Row.cons 6 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 2338718865327103654446353936735330567792130335200685017695817795952405643264 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 14508098879871323022492513385289774710368404110418620044128145708130485927936 (Row.cons 6 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 5797570457499275439902006445650635535440718303257707262134847785854765629440 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 6018136467250008277420846373497284714850150843790328475664731734998943531008 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 4274617305123776053439078347568862545051951695240645424099574865582765375488 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 4796575676092506020991406629165287148944471713478975248106851085056034734080 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 1855229387722447109446949086714627528728420957458135277065118760898318565376 (Row.cons 6 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 1319703624208864073486761972693576867839533899895616124372291744405334786048 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 1527508304964381158562635036950875827187384339938694293161680186259707789312 (Row.cons 6 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3481048034085712490195601599306184545961855332345516067976491107147369319512408064 (Row.cons 7 1 0 Row.nil)) (Pf.sq 3612677714749439871149998347573735310932818284828755819980492329802398695424 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 8870938810964153866138065535390181800493554481892096906308385310285263536128 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 7344562392400646360036569798400719405480372123824838556541751777998258831360 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6096126200968741648218859114741015102462848375175853843738068258727875575808 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 7790201252266566273227444549672084661919687779048908246022040804604755574784 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 3500565747092173952986908173346907309483202470684820060778432286311002931200 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 3090436746172207094933750557255238758666108225290634445206915171088242573312 (Row.cons 7 1 0 (Row.cons 14 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3768208568674365226099840570930148079503804025516615481001079813185715830784 (Row.cons 7 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 1411476145382138200168281921394274475280776295898565754396287829009194024960 (Row.cons 7 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 3428036893592327659782968054177965745269903010356716572640074920813682379773181952 (Row.cons 8 1 0 Row.nil)) (Pf.sq 46897366426441880935619166084172387949405285465897776642329352100716216320 (Row.cons 8 1 0 (Row.cons 9 0 1 Row.nil))))))))
private def cartpoleStep11P1_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 9498438687068005135127846103632546677604956858532856281517206850188871729152 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 218288433456291951468986458412097761010123674571804985966680316150324133888 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8151569789238173402573740931865047437584575393722777515663795410438662914048 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3324529804770933833024597290323669498292984485240642181302456943458778087424 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1993120444766197358902980655419389385616733050360157646250148833717590687744 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2567760219591695304296163744780855934457172837551131465915441324843409080320 (Row.cons 8 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 265482574975645826647465318998348061053984357723506089230881656792663719936 (Row.cons 8 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 137303819383831904516047158777376936228226107399615775847270322752195487262358634496 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 11860395732344752617846492863356163990095490077642838990744256865202809602048 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 7934661705051239563862241424625405081664941940945406607008147599133098639360 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 16183663447467055355423198804998217287561769640028313469671172364039136215040 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 3316420252813454920574361452185493993386354432198341977100140977495813914624 (Row.cons 9 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 8582905514819693426362765981030481673334321080431674431779272600703897436160 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 474847050405537579139298638080521628154088748394294765381736829121615364096 (Row.cons 9 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 6608953561520667699880411214331647201681775576244002246332864458653058465792 (Row.cons 9 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 114711186233868173039454696770633489825208526379482622509814357352460299202834989056 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 17134137445615317847409776208571697847746074112130758254115379387519656263680 (Row.cons 10 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 1086141626087124604356182399558260049503135921168398072959036762147742810112 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 4410678332604405227944567124637791824821572857518012424648048868130744696832 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 18532420167836242330850767764716591674313855158399369961840711556362496114688 (Row.cons 10 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 21420894922563098502550952291702305680568887308053451388165485133212084600832 (Row.cons 10 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 10964259183184772234558389292686390451298333186478291659648844394936261410816 (Row.cons 10 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 81985222856674069728833987513972080606668823670551903402161831093140474886375866368 (Row.cons 11 1 0 Row.nil)) (Pf.sq 11092728289683931788897699838306815003070258128886271234986639620838061506560 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 13796791097878393937431912576611779913187887917528795664979985636577282883584 (Row.cons 11 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 17696062278407275508901933723996545068490664226163641654288364865514553475072 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 5311342427367880221077227895153219092315537676168303529323647954288105226240 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 10492255652274112367699513774021126957630654294980531093527834525794851356672 (Row.cons 11 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 83557940005055430807197306856687799023726137538772087664812928616646517054913904640 (Row.cons 12 1 0 Row.nil)) (Pf.sq 544810053122953524252524758256423835165585640045185973891419337178268827648 (Row.cons 12 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 4381561416038332300278585327024868691980755905027710696147055097688929337344 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 6946159084532161065406898516250778111237631858406302992644995067179444469760 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil))))))))
private def cartpoleStep11P1_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 10368983560774086107892141599564997006024425037628595819266076680633572130816 (Row.cons 12 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 2429703025823480868694426066514808996395089700697987564868320304131110171091443721961472 (Row.cons 13 1 0 Row.nil))) (Pf.add (Pf.sq 1520787885113709677368861984180370194893101812008923443936392487283528730411008 (Row.cons 13 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 685281206796479360740855107669521924597992179091353213233616975592440989745152 (Row.cons 13 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1335863628469854330789521845155479199483844667134087837756851819636334738276352 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 87971624800920730382886064410982479316292848548529766986293543641396283860582400 (Row.cons 14 1 0 Row.nil))) (Pf.add (Pf.sq 343302209992200883491577866884931734044044934932985790638643275313233002496 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 55448630150115389468250828597533622484992209482416885584175719614003544064 (Row.cons 14 1 0 (Row.cons 16 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 86630411462731086215585238917353468465703976409549435068485542823697291681988608 (Row.cons 15 1 0 Row.nil)) (Pf.sq 206921257223127892911081415506927500089936698094640359310327638753726693376 (Row.cons 15 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.sq 1433368346993414087983699838165748655638363915163229355676245638799820525323813912576 (Row.cons 16 1 0 Row.nil))))
private def cartpoleStep11P1 : Prf := ⟨216, 292, 17, (Pf.add (Pf.add (Pf.add cartpoleStep11P1_c0 cartpoleStep11P1_c1) (Pf.add cartpoleStep11P1_c2 cartpoleStep11P1_c3)) (Pf.add cartpoleStep11P1_c4 cartpoleStep11P1_c5))⟩
private def cartpoleStep11P2_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 12134455934531970942688836240823127707187451234577966085893365917745968748429312 60) (Pf.ez 11546561097986138836522880404037277606578105071728300182732800 0 59)) (Pf.add (Pf.gg 3274484797258228093918969599242383050584163010375307472404480 58 61) (Pf.ez 11425029551746692962752429037658023783495418690108938914889728 0 56))) (Pf.add (Pf.add (Pf.gg 3305969743099060866082622264663678157366608546716249371967488 55 61) (Pf.ez 8558373533836105151734604089562313353739069432175986321915904 0 53)) (Pf.add (Pf.gg 965062447640071767394063696995552187731417877922488313184256 52 61) (Pf.ez 8452121757402403438065729297344471798525680798653116206546944 0 50)))) (Pf.add (Pf.add (Pf.add (Pf.gg 1017341288690452159432178574008919524478331821977680826335232 49 61) (Pf.ez 277764110574076201367757742865483752536831585147170823149191168 0 47)) (Pf.add (Pf.gg 18160853090405892161729192326500122342975040962326725681561271062083461731080732672 45 61) (Pf.ez 232126998493848554069999411670078375190691754509894618550632448 0 44))) (Pf.add (Pf.add (Pf.gg 15266123855909492246533236032922777855542647229573650130633491174719405960487501824 42 61) (Pf.ez 165527376809197326221537941143317417953843086591228602927284224 0 41)) (Pf.add (Pf.gg 10889616827636762521343903684926576208390123789096745249498196988373463840770228224 39 61) (Pf.ez 168705302928523142699638764599507686508874461074494238886985728 0 38))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 11074611934763984112170020081755487076800644689608061830446010303938313921325170688 36 61) (Pf.gg 4158081077076771213686800608146144618247880704 34 35)) (Pf.add (Pf.ez 357882170919196045380237557424400842383310193380048634904576 0 33) (Pf.gg 1413792635267609925331962824671055485406253180819698935136256 32 61))) (Pf.add (Pf.add (Pf.ez 176501491435849829981785747630157921749523123595632510500864 0 30) (Pf.ez 0 44601484130161227337474034328948369734500352 27)) (Pf.add (Pf.hh 7 14) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 131258218 0 (Row.cons 1 66924917 0 (Row.cons 2 195655167 0 (Row.cons 3 47852498 0 (Row.cons 4 0 29 (Row.cons 5 0 4324 (Row.cons 6 4278 0 (Row.cons 7 0 2884 (Row.cons 8 2848 0 (Row.cons 9 0 12903 (Row.cons 10 12334 0 (Row.cons 11 0 32178 (Row.cons 12 32796 0 Row.nil))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 39815955 0 (Row.cons 2 118725934 0 (Row.cons 3 29772545 0 (Row.cons 4 0 34 (Row.cons 5 0 6442 (Row.cons 6 6374 0 (Row.cons 7 0 2729 (Row.cons 8 2695 0 (Row.cons 9 0 38620 (Row.cons 10 29911 0 (Row.cons 11 0 6852 (Row.cons 12 6984 0 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 45804022 0 (Row.cons 3 12686504 0 (Row.cons 4 0 118 (Row.cons 5 0 15187 (Row.cons 6 15037 0 (Row.cons 7 0 12109 (Row.cons 8 11959 0 (Row.cons 9 0 563005 (Row.cons 10 469791 0 (Row.cons 11 0 92295 (Row.cons 12 94067 0 Row.nil))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 1195859 0 (Row.cons 4 326 0 (Row.cons 5 15871 0 (Row.cons 6 0 15815 (Row.cons 7 41018 0 (Row.cons 8 0 40509 (Row.cons 9 1116363 0 (Row.cons 10 0 936732 (Row.cons 11 0 1921198 (Row.cons 12 1958083 0 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 1891286 0 (Row.cons 5 0 395095 (Row.cons 6 0 577627 (Row.cons 7 0 202870 (Row.cons 8 0 386720 (Row.cons 9 17796 0 (Row.cons 10 0 17738 (Row.cons 11 16346 0 (Row.cons 12 0 16323 (Row.cons 13 63935 0 (Row.cons 14 0 128672 (Row.cons 15 0 63855 (Row.cons 16 0 167 Row.nil)))))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1241716 0 (Row.cons 6 0 183358 (Row.cons 7 0 65247 (Row.cons 8 0 122361 (Row.cons 9 0 15738 (Row.cons 10 12273 0 (Row.cons 11 28481 0 (Row.cons 12 0 28921 (Row.cons 13 20343 0 (Row.cons 14 0 76545 (Row.cons 15 0 20318 (Row.cons 16 0 53 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 1146198 0 (Row.cons 7 0 111923 (Row.cons 8 0 215203 (Row.cons 9 29503 0 (Row.cons 10 0 26276 (Row.cons 11 0 12345 (Row.cons 12 12769 0 (Row.cons 13 35474 0 (Row.cons 14 0 38519 (Row.cons 15 0 35430 (Row.cons 16 0 93 Row.nil))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 1050423 0 (Row.cons 8 0 103484 (Row.cons 9 0 44616 (Row.cons 10 36643 0 (Row.cons 11 77462 0 (Row.cons 12 0 78857 (Row.cons 13 17391 0 (Row.cons 14 0 75783 (Row.cons 15 0 17369 (Row.cons 16 0 46 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 962408 0 (Row.cons 9 61081 0 (Row.cons 10 0 52889 (Row.cons 11 0 63846 (Row.cons 12 65273 0 (Row.cons 13 38080 0 (Row.cons 14 0 32276 (Row.cons 15 0 38032 (Row.cons 16 0 100 Row.nil)))))))))))))))
private def cartpoleStep11P2_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 5837662 0 (Row.cons 10 225723 0 (Row.cons 11 359731 0 (Row.cons 12 0 366641 (Row.cons 13 0 585 (Row.cons 14 0 1259 (Row.cons 15 584 0 (Row.cons 16 2 0 Row.nil))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 5351668 0 (Row.cons 11 0 344469 (Row.cons 12 351086 0 (Row.cons 13 621 0 (Row.cons 14 1338 0 (Row.cons 15 0 621 (Row.cons 16 0 2 Row.nil))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 4155846 0 (Row.cons 12 971163 0 (Row.cons 13 77 0 (Row.cons 14 104 0 (Row.cons 15 0 77 Row.nil)))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 4072109 0 (Row.cons 13 0 109 (Row.cons 14 0 153 (Row.cons 15 109 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 458183014 0 (Row.cons 14 0 37 (Row.cons 15 16 0 Row.nil)))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 150975 0 (Row.cons 15 9389 0 (Row.cons 16 0 237 Row.nil))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 122725 0 (Row.cons 16 0 142 Row.nil))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 11065568 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 33485758998936892295172294046478050955427393380065599733300964079459100746540122112 (Row.cons 0 1 0 Row.nil)) (Pf.sq 392528373608455302888746519481094564208125608063852291299030802516836039524352 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))) (Pf.add (Pf.sq 226329342714624090008952532202743810771829666544469978697511966462094973337600 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 335235877999761266490515542699460863049966757625850661102946061859784612642816 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 367144031863674925320798039552151711896998983176077628991566325802614220914688 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 20870157604518211895766733883908276341381681529351513253059244771498023452672 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 421801435836512086947256353936670938846456555451841083735191790718038394798080 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 323679165563738025642561263887778646108732332301800276858398438581830070304768 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 142749677206677295977330415987943800579904058187658674600030684136620341329920 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 200790960642758205038711272052065548271550893855913673449524478508768220413952 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 194669114582399375064283517780745712469496299680175963493623042921423593013248 (Row.cons 0 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 419252468256245377326181089531681018840515405859293408657855981964723939704832 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 226927551083007225801216260770685545384196018730019088368255800338332845604864 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1962109544454897057262109001354004766018547623032609878826406939191733570085322752 (Row.cons 1 1 0 Row.nil))) (Pf.add (Pf.sq 530111735523321440673741799443859533189652028855039267827467530007749458919424 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 10063443696104535357030647809922758357272365746270236923195067006507278139392 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 252241959820928694163390698473069261557833138013223385206836424215576604311552 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 134739876788274699985468840817317371179791403199416149251950868406662099632128 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 146057001127007566674361261827061290846273123096465231179188829120770770731008 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 79271489772323863438525801760766329507682717243983939815709935919177572286464 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 44781379847059849361548674095436920562054955915972397157103572215167763611648 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 210441994269438644959960663224864444057218747898416237605793591636099283812352 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 132474345582307902133157285018024169083166237215842616708280848616581991759872 (Row.cons 1 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 309704867689364700482504375083857850594411707028350521220467951332006821888000 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil))))))))
private def cartpoleStep11P2_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 89864599646119789727927828423176668520377349269813871432571729797678198947840 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 34352951465193321355374562214118374145484515519193630112166134159280144744190050304 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 3366991824398991092561469549837064657335668389498917457100520603843295182848 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 865406942950219427490170115135277187460755727278490930963483951266572162564096 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 521297707335363303877510079602644691579272837786675542600773595982206284595200 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 483773215327999559960243620583062631491510590169167439385452241675876839718912 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 218954048808415923260960361613806786782698065775297777776159641182849875312640 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 40322202309188216679940722790860349711291296932966659047010298569142837444608 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 767736816865358957865726467150675896578315452378350430071860730023995741569024 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 239549706853599034880568175432783063780573334122292569374611269396851236798464 (Row.cons 2 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 820205716773105779545507453013223571073440811188292653176002449515805541400576 (Row.cons 2 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 153715023347317240143905494153526136839324669042493013523099364607521852489728 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 957211650137595418341172827869617217290039924182902565157193162345502021137727488 (Row.cons 3 1 0 Row.nil)) (Pf.sq 218417604107988882176117164014009762677215840210292123349372666918273053360128 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 136755715444799302513452222980389997890456832310027169597949787442323648413696 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 120421051811010157972874750872082501937256424455491670748772953143474422546432 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 52493694911502864682684396161882500045320333175923676374215822057916491366400 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 10057085053066139951324045932670737060343191454235499369830231264558896381952 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 194435829971219682970514891035356699958002261542069142884639454342175193563136 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 54551536339710650025629066680148809607403256670066767161202323494326358769664 (Row.cons 3 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 195799171920115350029425578960402521095955001203787393932584207160942220279808 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 27341125451956980074928031760348775497055221262227031774591519145314631024640 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 1379469100098172541617717439408148112829039629890093736947612480312152773212766208 (Row.cons 4 1 0 Row.nil)) (Pf.sq 2112941254422104186820852797260123892431214406546781923924169072442746077184 (Row.cons 4 1 0 (Row.cons 5 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1099381789801998020826457764622961301392110504400649969734743679826726486016 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 5242212588647352617161205717208645909937593553194891664521901681660917710848 (Row.cons 4 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 4043079371260610795398130672757084808497007797468077100520619804979101696000 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 3183915556511431897335386019003295435185058311986178460458083397214970839040 (Row.cons 4 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 931334508204233838277756929761930609016463751089156145879462904628640743424 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 3405435140076015238409409955988683130428851951831776637189232259511640653824 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 3274528217153468379793124803102406490154244249933777125376473067407586361344 (Row.cons 4 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 1046331031278951608700451295477562681262131457845681815616414858313478438912 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil))))))))
private def cartpoleStep11P2_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2960384845924839779238238633228426685084230351302371264255228836797782949888 (Row.cons 4 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 5841550972638718917137060691153086901722588412561975861355457797375221825536 (Row.cons 4 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 3815513138135267750298918387610194811954903926411871310450163754215636205568 (Row.cons 4 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1908298540004331704423059025243525991203200417271876171361959870877963574499606528 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 352492891169634464315655286154074520933035488535658152531815599682101444608 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 2584752319097493672340828113713781971121107467840614957614251459482402947072 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 4753163691571193374768442014791564658848554238044023516674878807688337162240 (Row.cons 5 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 3452998911270093387363907835944094050064909427648621756640252169360578183168 (Row.cons 5 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1154047908393196961460752962487203702929802382345582506275280837985704083456 (Row.cons 5 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 4965730577305995948857645060593834765758595943277899252187329391257131679744 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8239435921979164070151572808747696248619730462047478706897569506331851751424 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1174932592838585207481530533726453981948919438095370095991202636286920753152 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2464672529372016145623468901296801434009383788809117877126791421946518044672 (Row.cons 5 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2722483569194046163282876101701382291050221798489247191709074792892541698048 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 1172724034007612227069551411850525333804135083224275572293550628535304978432 (Row.cons 5 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1881270354380412176730276327949064598740492723988971365103261373407941653788884992 (Row.cons 6 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2174471105766181817432981616724861916074698843880974158456060044474429997056 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 2570734872267162037288548124557497332427179265518136902520716372783866576896 (Row.cons 6 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 222498498727834195379321659488086746536118851044828921765329455926841704448 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 1226833725366450247163039897810777213351351777566091402886024818449891459072 (Row.cons 6 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4485258603627824060231587096485557361860759541071285621763135104893119889408 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 3280821045156709192558772981447869096102611612119887123248612677549457145856 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2803399643363818733126761179430718137454758600078972803681800226892364644352 (Row.cons 6 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 4733193732605912975787823936156912375924633894653857893170051184018661048320 (Row.cons 6 1 0 (Row.cons 14 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 309122317126402561475415280315525692989832719754539443419174297459746668544 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 2862368164150797310126603733518013042920500875137196586409108833860505829376 (Row.cons 6 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.add (Pf.sq 2075310428610125723722017638169405621543556515009426852939197078406013723235844096 (Row.cons 7 1 0 Row.nil)) (Pf.sq 1461624234337918436647782857489579342218286053690355783106098730019319709696 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 985293308467820886294185746898668153591920316867044384615001958189587496960 (Row.cons 7 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 3448084867871178505947254289770152807942764238060436441412976452113233084416 (Row.cons 7 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 3755136661093543898286439143326995393296861625123324768865601992305839964160 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 361582491108357636823706859624693363453913599052006551624964644084845117440 (Row.cons 7 1 0 (Row.cons 12 0 1 Row.nil))))))))
private def cartpoleStep11P2_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1817091778183019633955822523420295261121327970193019372243189377641878650880 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 864687290468565839990324038921974530419975398841701354079678287297143373824 (Row.cons 7 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 4052698553089072265417901207573207068653838737349478814804879061690722811904 (Row.cons 7 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 3956343272341529204381524580979957516312168804989008048108255061002260840448 (Row.cons 7 1 0 (Row.cons 16 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2044167319584965407078253799239133985578492463138301776146901092715793206480994304 (Row.cons 8 1 0 Row.nil)) (Pf.sq 1068562878141849038389586076377040465675742946616280098403037812949726003200 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 963173211426357129355457354360070287016814512611238295705706068052310753280 (Row.cons 8 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 2472833600337937889963786112651097726384160284747899969235735966669273563136 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1304430059543416555825168857970357810513259595740203058925717078298066944000 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3879823610594662223670235442734892135120843359814554972371168154932998045696 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 2151096890300512233766500749335927027476885149055567533709866014846870355968 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 750716753633103204286853264651596612514012025120917286378138084871097024512 (Row.cons 8 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2755756888331923471302099059713419830756488594844080625291513322175478104064 (Row.cons 8 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 81874828455200778551911790339683140278822200110080064489588434093026932072684453888 (Row.cons 9 1 0 Row.nil))) (Pf.add (Pf.sq 22276670059087047668810137410089483174520110113948746298686307161817854509056 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 9577677636875507597971384535687349206824548040642344489557027790802311446528 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 8827292167067050340746328139317141891532253668752091381733537507093956788224 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 5287414072783557336426191596578704645071889681361788799136899482804193067008 (Row.cons 9 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 7608612963948676811713181234206946145288490128736629512438565829740903530496 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 5472160018994447147888245141500136062383100966328845706445489931226852622336 (Row.cons 9 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 18896726132897732399136226464947591438869395674770548083732450311366191874048 (Row.cons 9 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 68403326388113430360156159966713341360467934021049058220324743371161966822956204032 (Row.cons 10 1 0 Row.nil))) (Pf.add (Pf.sq 10059523058076690808791142016212219738787422213534420026905699419486859296768 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 514297432523792441748275702589297105640299287279220694931045817584852140032 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 13396627844691477049036445431716957977454772619322356652511662482081399701504 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 7660872987286574960711637205596107782014449925873903679434256463163511799808 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 15774348478624294179445593173830016016078704171324776524630703702422495166464 (Row.cons 10 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 13065854749275192488959847322261469255620600770722118706468943346131594641408 (Row.cons 10 1 0 (Row.cons 16 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 48887209526456317959741022681219789869275041210012358862314035643706172866167832576 (Row.cons 11 1 0 Row.nil)) (Pf.sq 4956958457699225142283815485892880666408530583774270690875717822968682774528 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 13305303937030744309001108742147308376667939545402598097613751961552087416832 (Row.cons 11 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 11171720046302853697395992789957293066046681888699633884779472515278017921024 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil))))))))
private def cartpoleStep11P2_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 11623693439635223442192630476303511125178226844333283413448402934423388946432 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 7858038517109170724694140765042405545091829729136370975472733255200478855168 (Row.cons 11 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 49826529123608366745391884290251398636650300666582871317679099726926420945944969216 (Row.cons 12 1 0 Row.nil)) (Pf.sq 9390433258487079602418279609143773506299549454227361902315468508610636546048 (Row.cons 12 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1094173989154884914653654284575233000456668194385131827240248135645671718912 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 11446201228834810513271170859793332861617541674895977582409288298959942451200 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 8724463048246217730877337711725076489316184596175724792448171058683571077120 (Row.cons 12 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 1448864361902804333307837494960888695363037420398448209725789061418802896692622460452864 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 271232670194952914520231435134805698797564206637593067367579643790508458770432 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 1193187884469504918463390148851073271196288932604485072689271391921975486054400 (Row.cons 13 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 135721489167352465929402136819528699225462377520372106211506227006265291177984 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 53087214840920423558260548623749928097160796973639951883975833198589896908865536 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 869621225841116136634942665634890761649377742248790089260186748410040156160 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 377698068828113603267367014563110217885386938502024404231269138147416473600 (Row.cons 14 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 50840863720625143138780398691454988301391702844318607385030378900735791193915392 (Row.cons 15 1 0 Row.nil)) (Pf.sq 82337833917211425984096637436964913647741730037992711603088913989925601280 (Row.cons 15 1 0 (Row.cons 16 1 0 Row.nil))))))) (Pf.sq 854738359336276462441157916370344689779223226586429132611775008749238516254999838720 (Row.cons 16 1 0 Row.nil)))
private def cartpoleStep11P2 : Prf := ⟨214, 292, 17, (Pf.add (Pf.add (Pf.add cartpoleStep11P2_c0 cartpoleStep11P2_c1) (Pf.add cartpoleStep11P2_c2 cartpoleStep11P2_c3)) (Pf.add cartpoleStep11P2_c4 cartpoleStep11P2_c5))⟩
private def cartpoleStep11 : Step := Step.rng 22 0 491033096871739392 25040013928179957760 0 cartpoleStep11P1 cartpoleStep11P2
private def cartpoleStep12P1_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 631929199912280615472022107055485956645176737237460618935186239037716920532992 63) (Pf.ez 12125896103076503440364310006368685111599115153780953166381056 0 62)) (Pf.add (Pf.ez 11224077707526427400138031037428171499722096476353167362097152 0 59) (Pf.ez 13039650398283141878731286467679973601933440912613108374044672 0 56))) (Pf.add (Pf.add (Pf.ez 21162006555906593083685602144076072735505351349417836743229440 0 53) (Pf.gg 6111429778548006229867657429637278763017903847108368700276736 52 64)) (Pf.add (Pf.ez 466308430071083390267148619135017771487928415302266176298549248 0 50) (Pf.gg 4661028234552343198036939701914121523444807147501091940497048145292775363180494848 48 64)))) (Pf.add (Pf.add (Pf.add (Pf.ez 389484558649816008425557796832540852903110632062658621042851840 0 47) (Pf.ez 278811384234280761213216034617830468573120351235509885157244928 0 44)) (Pf.add (Pf.ez 283929454144065390452002440519868947553889933465278646897868800 0 41) (Pf.gg 6973787705610909427213681825418987825801461760 37 38))) (Pf.add (Pf.add (Pf.ez 599977156177343941989310631201559141862035047447061956919296 0 36) (Pf.gg 2371165523524258968982583846475533331456577709314124745277440 35 64)) (Pf.add (Pf.ez 296145990119394482133401183898888076828910907918616560140288 0 33) (Pf.ez 178406837067321830762997571295280702219616256 0 30))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 5424 17) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 29821806 0 (Row.cons 1 15340112 0 (Row.cons 2 44846856 0 (Row.cons 3 10968451 0 (Row.cons 4 0 9063 (Row.cons 5 0 19987 (Row.cons 6 18500 0 (Row.cons 7 0 19338 (Row.cons 8 31383 0 (Row.cons 9 0 95340 (Row.cons 10 91086 0 (Row.cons 11 0 238560 (Row.cons 12 242940 0 Row.nil))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 8945848 0 (Row.cons 2 26843008 0 (Row.cons 3 6735524 0 (Row.cons 4 0 8538 (Row.cons 5 0 29807 (Row.cons 6 27590 0 (Row.cons 7 0 18217 (Row.cons 8 29564 0 (Row.cons 9 0 287126 (Row.cons 10 222000 0 (Row.cons 11 0 47776 (Row.cons 12 48653 0 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 98801020 0 (Row.cons 3 295733 0 (Row.cons 4 0 3995 (Row.cons 5 0 7345 (Row.cons 6 6803 0 (Row.cons 7 0 8524 (Row.cons 8 13833 0 (Row.cons 9 0 437699 (Row.cons 10 365067 0 (Row.cons 11 0 72009 (Row.cons 12 73331 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 2807149 0 (Row.cons 4 0 26053 (Row.cons 5 0 63744 (Row.cons 6 59002 0 (Row.cons 7 0 55589 (Row.cons 8 90215 0 (Row.cons 9 0 3422467 (Row.cons 10 2850889 0 (Row.cons 11 0 2073144 (Row.cons 12 2111201 0 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 2539236 0 (Row.cons 5 0 150924 (Row.cons 6 0 360281 (Row.cons 7 0 170842 (Row.cons 8 0 783254 (Row.cons 9 1459133 0 (Row.cons 10 1470108 0 (Row.cons 11 1044238 0 (Row.cons 12 1066360 0 (Row.cons 13 79867 0 (Row.cons 14 0 160703 (Row.cons 15 0 79800 (Row.cons 16 0 17407 Row.nil))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1257838 0 (Row.cons 6 0 39251 (Row.cons 7 0 24105 (Row.cons 8 0 88128 (Row.cons 9 0 9239 (Row.cons 10 329708 0 (Row.cons 11 14890 0 (Row.cons 12 240380 0 (Row.cons 13 9583 0 (Row.cons 14 0 78206 (Row.cons 15 0 9575 (Row.cons 16 0 2089 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 1151774 0 (Row.cons 7 0 50617 (Row.cons 8 0 253925 (Row.cons 9 642429 0 (Row.cons 10 316113 0 (Row.cons 11 438754 0 (Row.cons 12 228103 0 (Row.cons 13 25310 0 (Row.cons 14 11416 0 (Row.cons 15 0 25288 (Row.cons 16 0 5516 Row.nil))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 1299961 0 (Row.cons 8 0 109628 (Row.cons 9 61941 0 (Row.cons 10 340394 0 (Row.cons 11 61253 0 (Row.cons 12 248536 0 (Row.cons 13 11659 0 (Row.cons 14 0 79120 (Row.cons 15 0 11650 (Row.cons 16 0 2541 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 1554097 0 (Row.cons 9 1054162 0 (Row.cons 10 660478 0 (Row.cons 11 729855 0 (Row.cons 12 476833 0 (Row.cons 13 45754 0 (Row.cons 14 0 41469 (Row.cons 15 0 45715 (Row.cons 16 0 9972 Row.nil))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 6649648 0 (Row.cons 10 1041685 0 (Row.cons 11 0 1465016 (Row.cons 12 763410 0 (Row.cons 13 0 27319 (Row.cons 14 39305 0 (Row.cons 15 27296 0 (Row.cons 16 5954 0 Row.nil))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 6138233 0 (Row.cons 11 865617 0 (Row.cons 12 0 1464965 (Row.cons 13 0 21880 (Row.cons 14 46509 0 (Row.cons 15 21862 0 (Row.cons 16 4769 0 Row.nil)))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 5170706 0 (Row.cons 12 1015036 0 (Row.cons 13 0 28978 (Row.cons 14 39226 0 (Row.cons 15 28954 0 (Row.cons 16 6316 0 Row.nil))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 5161590 0 (Row.cons 13 0 19324 (Row.cons 14 46283 0 (Row.cons 15 19308 0 (Row.cons 16 4212 0 Row.nil))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 593406117 0 (Row.cons 14 0 52 (Row.cons 15 20 0 (Row.cons 16 4 0 Row.nil))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 205462 0 (Row.cons 15 24862 0 (Row.cons 16 0 21468 Row.nil)))))))))
private def cartpoleStep12P1_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 160072 0 (Row.cons 16 0 12690 Row.nil))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 436614648 0 Row.nil))) (Pf.add (Pf.sq 56159205023847939268105718831168226565037072626849775036091932667973035981063323648 (Row.cons 0 1 0 Row.nil)) (Pf.sq 103321546514278111589782897182362051595699983877830243758185441210031384035328 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 70643591215442914822519096548346401031867124943744384907902056706311286947840 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 23330672974233346791468726359288544600953504502477487508649732416322578415616 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 58500829978781068546415498400585194109029474238794577660308691737527260807168 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 99392000586603934017369128886608184279221424373027104676151756518302347689984 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 19402923801733918364891177836874578243950806319519412040953111863350395928576 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 25974220856015789451566472556873906356279515380680235927391454717233464344576 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 76771081525343576590414581988148917651074560564726563282088934205411276357632 (Row.cons 0 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 99908745903490940762163469628597760945159439657174076497132931577181359833088 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 81966625797367934041794558940970809889921736856995791362100662484315651702784 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 101814459818038663359100648440867630078928307018691241795330864676141522747392 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 63968906008015269584902154363166567061690419333018151768724863997513553674240 (Row.cons 0 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3294069852787921541745302946350432524004938423271882127062348450134116635387101184 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 94950231396496337998865760205985701226895745328116715671724614227680858996736 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 13417256684613920910581988134576851852045988906835224197622743281091211165696 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 20686183897190266255629107963601210525663351482834738999290670641809526358016 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 39488953864215740194789187964767952284587444961464732124284949359688608120832 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 34046005266827585341164557316394120326420962858266740647600586666131792592896 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 27178678820731184607438226292452661105713204505575513207981647142254144389120 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 36237738421880993250266346698658477688465796410666027609944352149359780954112 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 30732776319569006986850384278517305555627483545449152538754257256980575944704 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 28978324097669033653628827303489385759780052196124177060719413506115379396608 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 48985691525641970230049326325451905101345015926292320972726287765001998434304 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 35618095213030088899624511305582649653216197146427131985422113177171241467904 (Row.cons 1 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 57618054996540605210877815680503559347480000775954274134080050688939582131342934016 (Row.cons 2 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 156906963044028315340013086586757544171082885037783230939354530624266280370176 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 10110290810746625604260220331058870645033809612186353529133249737240436801536 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 282429000880692256740961283665584602031626042120853167669056540683286217752576 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 278240595851935354053491712453673243471290988775268816709862802793558664282112 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil))))))))
private def cartpoleStep12P1_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 233757028886298225471627562585740063500724541427592684638247656659865942622208 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 247117883104303438829197795273078469594333512198570603897779559789597451878400 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 96245929205139114463822610840270353311276525122382926527619061949723108704256 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 84557496740917972344662342179582341936314201286245795383176105607036743450624 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 8179043102260082216429190221451206794932989617661342621900275966681628540928 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 359870437310072699868791132473765801695287265264489917165280422463237745803264 (Row.cons 2 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 1606877217065592526644416411388731092545880566077378560753194585045577012739047424 (Row.cons 3 1 0 Row.nil)) (Pf.sq 20459329016140857930279893345308866535312937738373464440575641816874700767232 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 35976869091194952811797486780019978296149857254511162169091844806851740827648 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 33737888933487626520634626876700242881763064413188153367625039350839675715584 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 27082950176369091701753167609840640318588425468576285049694285385850941341696 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 19434280546914468144043638683413830035407754531223980878806414868536027512832 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 31370296583083867824936332490868816396085437116826616780996702492613943492608 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 15348766588715230778508338490007075936538913769899677456461088977726264573952 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 36162783909165145141162994564557159113866253594593000302643256719704458264576 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 40493517376378117369394001933769761349466224278093569282070721046378304241664 (Row.cons 3 1 0 (Row.cons 12 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2316086710597126423731694580208884123263953125334810471349292867110444089007407104 (Row.cons 4 1 0 Row.nil)) (Pf.sq 4184126524818658924450990056544765696302869020295295324913860973367767597056 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 3183504298157729185016106075670888927309601112310249011510301258418241929216 (Row.cons 4 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 3444106830480630999809351391816646443758651123451935979855405618889320562688 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 5677074219312213752612634885787944416284560012702223556118310540372871217152 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 4003049060024065163269473938840068317312881669154688270731521169030060703744 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 2413119061473781198281410937458227064385051776198658061324420486742228860928 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 2776185399270937860164825607408286408339575407794087795791517213226390519808 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1675556749730766923219315774084498860892953596786109738350809977714001313792 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 6897922873253005983449527542072204674184476686254229258300771424224703152128 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 1154688215972774289314679986720634744586617579312805858517832394091245076480 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 1907402274717882931679483203830495282133613496034716647490723231505106075648 (Row.cons 4 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 573949226199103284563074297506957436625834222125689345927315514451149455360 (Row.cons 4 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 3201071730565320108702406580424081191491715829298306293852445885675207292365045760 (Row.cons 5 1 0 Row.nil))) (Pf.add (Pf.sq 3617571052909314380875289589480089721978606121090024624048102559477072396288 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 3107587211852266041494160609304715757246088776918410420714033319532094816256 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil))))))))
private def cartpoleStep12P1_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2380536546442307680434421122504867065008531604463065389833547530224405577728 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 8328275200955052207223432986206926120243681136737255922635621518140596289536 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 10379543232684675670486916776034280854966675234356016510695475342695985053696 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 1291323643230861275192830256587893739179054939802051494857463444797072080896 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 7403434288738769869143388265905942432589780083357451953857288109627266826240 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 99702627725736484473282483186453909686108720211973404175877824937004630016 (Row.cons 5 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 1757383329763997286632486552855126138889021585559675706872579654977515945984 (Row.cons 5 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 439296154973219385070222210633932670048513086078645104236094666844825190400 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 3378501461202836041842337081166675837331152157403014604163827882888888582144 (Row.cons 5 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 3156435540117528886152049100128254207076700999331036240167428971093200478354276352 (Row.cons 6 1 0 Row.nil))) (Pf.add (Pf.sq 1957204130769214869404535502180381154831537933437050389699543781909228158976 (Row.cons 6 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 2338718865327103654446353936735330567792130335200685017695817795952405643264 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 14508098879871323022492513385289774710368404110418620044128145708130485927936 (Row.cons 6 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 5797570457499275439902006445650635535440718303257707262134847785854765629440 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 6018136467250008277420846373497284714850150843790328475664731734998943531008 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 4274617305123776053439078347568862545051951695240645424099574865582765375488 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 4796575676092506020991406629165287148944471713478975248106851085056034734080 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 1855229387722447109446949086714627528728420957458135277065118760898318565376 (Row.cons 6 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 1319703624208864073486761972693576867839533899895616124372291744405334786048 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 1527508304964381158562635036950875827187384339938694293161680186259707789312 (Row.cons 6 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3481048034085712490195601599306184545961855332345516067976491107147369319512408064 (Row.cons 7 1 0 Row.nil)) (Pf.sq 3612677714749439871149998347573735310932818284828755819980492329802398695424 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 8870938810964153866138065535390181800493554481892096906308385310285263536128 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 7344562392400646360036569798400719405480372123824838556541751777998258831360 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6096126200968741648218859114741015102462848375175853843738068258727875575808 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 7790201252266566273227444549672084661919687779048908246022040804604755574784 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 3500565747092173952986908173346907309483202470684820060778432286311002931200 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 3090436746172207094933750557255238758666108225290634445206915171088242573312 (Row.cons 7 1 0 (Row.cons 14 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3768208568674365226099840570930148079503804025516615481001079813185715830784 (Row.cons 7 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 1411476145382138200168281921394274475280776295898565754396287829009194024960 (Row.cons 7 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 3428036893592327659782968054177965745269903010356716572640074920813682379773181952 (Row.cons 8 1 0 Row.nil)) (Pf.sq 46897366426441880935619166084172387949405285465897776642329352100716216320 (Row.cons 8 1 0 (Row.cons 9 0 1 Row.nil))))))))
private def cartpoleStep12P1_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 9498438687068005135127846103632546677604956858532856281517206850188871729152 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 218288433456291951468986458412097761010123674571804985966680316150324133888 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8151569789238173402573740931865047437584575393722777515663795410438662914048 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3324529804770933833024597290323669498292984485240642181302456943458778087424 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1993120444766197358902980655419389385616733050360157646250148833717590687744 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2567760219591695304296163744780855934457172837551131465915441324843409080320 (Row.cons 8 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 265482574975645826647465318998348061053984357723506089230881656792663719936 (Row.cons 8 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 137303819383831904516047158777376936228226107399615775847270322752195487262358634496 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 11860395732344752617846492863356163990095490077642838990744256865202809602048 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 7934661705051239563862241424625405081664941940945406607008147599133098639360 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 16183663447467055355423198804998217287561769640028313469671172364039136215040 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 3316420252813454920574361452185493993386354432198341977100140977495813914624 (Row.cons 9 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 8582905514819693426362765981030481673334321080431674431779272600703897436160 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 474847050405537579139298638080521628154088748394294765381736829121615364096 (Row.cons 9 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 6608953561520667699880411214331647201681775576244002246332864458653058465792 (Row.cons 9 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 114711186233868173039454696770633489825208526379482622509814357352460299202834989056 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 17134137445615317847409776208571697847746074112130758254115379387519656263680 (Row.cons 10 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 1086141626087124604356182399558260049503135921168398072959036762147742810112 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 4410678332604405227944567124637791824821572857518012424648048868130744696832 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 18532420167836242330850767764716591674313855158399369961840711556362496114688 (Row.cons 10 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 21420894922563098502550952291702305680568887308053451388165485133212084600832 (Row.cons 10 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 10964259183184772234558389292686390451298333186478291659648844394936261410816 (Row.cons 10 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 81985222856674069728833987513972080606668823670551903402161831093140474886375866368 (Row.cons 11 1 0 Row.nil)) (Pf.sq 11092728289683931788897699838306815003070258128886271234986639620838061506560 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 13796791097878393937431912576611779913187887917528795664979985636577282883584 (Row.cons 11 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 17696062278407275508901933723996545068490664226163641654288364865514553475072 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 5311342427367880221077227895153219092315537676168303529323647954288105226240 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 10492255652274112367699513774021126957630654294980531093527834525794851356672 (Row.cons 11 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 83557940005055430807197306856687799023726137538772087664812928616646517054913904640 (Row.cons 12 1 0 Row.nil)) (Pf.sq 544810053122953524252524758256423835165585640045185973891419337178268827648 (Row.cons 12 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 4381561416038332300278585327024868691980755905027710696147055097688929337344 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 6946159084532161065406898516250778111237631858406302992644995067179444469760 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil))))))))
private def cartpoleStep12P1_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 10368983560774086107892141599564997006024425037628595819266076680633572130816 (Row.cons 12 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 2429703025823480868694426066514808996395089700697987564868320304131110171091443721961472 (Row.cons 13 1 0 Row.nil))) (Pf.add (Pf.sq 1520787885113709677368861984180370194893101812008923443936392487283528730411008 (Row.cons 13 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 685281206796479360740855107669521924597992179091353213233616975592440989745152 (Row.cons 13 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1335863628469854330789521845155479199483844667134087837756851819636334738276352 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 87971624800920730382886064410982479316292848548529766986293543641396283860582400 (Row.cons 14 1 0 Row.nil))) (Pf.add (Pf.sq 343302209992200883491577866884931734044044934932985790638643275313233002496 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 55448630150115389468250828597533622484992209482416885584175719614003544064 (Row.cons 14 1 0 (Row.cons 16 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 86630411462731086215585238917353468465703976409549435068485542823697291681988608 (Row.cons 15 1 0 Row.nil)) (Pf.sq 206921257223127892911081415506927500089936698094640359310327638753726693376 (Row.cons 15 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.sq 1433368346993414087983699838165748655638363915163229355676245638799820525323813912576 (Row.cons 16 1 0 Row.nil))))
private def cartpoleStep12P1 : Prf := ⟨216, 292, 17, (Pf.add (Pf.add (Pf.add cartpoleStep12P1_c0 cartpoleStep12P1_c1) (Pf.add cartpoleStep12P1_c2 cartpoleStep12P1_c3)) (Pf.add cartpoleStep12P1_c4 cartpoleStep12P1_c5))⟩
private def cartpoleStep12P2_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 12134455934531970942688836240823127707187451234577966085893365917745968748429312 63) (Pf.ez 11546561097986138836522880404037277606578105071728300182732800 0 62)) (Pf.add (Pf.gg 3274484797258228093918969599242383050584163010375307472404480 61 64) (Pf.ez 11425029551746692962752429037658023783495418690108938914889728 0 59))) (Pf.add (Pf.add (Pf.gg 3305969743099060866082622264663678157366608546716249371967488 58 64) (Pf.ez 8558373533836105151734604089562313353739069432175986321915904 0 56)) (Pf.add (Pf.gg 965062447640071767394063696995552187731417877922488313184256 55 64) (Pf.ez 8452121757402403438065729297344471798525680798653116206546944 0 53)))) (Pf.add (Pf.add (Pf.add (Pf.gg 1017341288690452159432178574008919524478331821977680826335232 52 64) (Pf.ez 277764110574076201367757742865483752536831585147170823149191168 0 50)) (Pf.add (Pf.gg 18160853090405892161729192326500122342975040962326725681561271062083461731080732672 48 64) (Pf.ez 232126998493848554069999411670078375190691754509894618550632448 0 47))) (Pf.add (Pf.add (Pf.gg 15266123855909492246533236032922777855542647229573650130633491174719405960487501824 45 64) (Pf.ez 165527376809197326221537941143317417953843086591228602927284224 0 44)) (Pf.add (Pf.gg 10889616827636762521343903684926576208390123789096745249498196988373463840770228224 42 64) (Pf.ez 168705302928523142699638764599507686508874461074494238886985728 0 41))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 11074611934763984112170020081755487076800644689608061830446010303938313921325170688 39 64) (Pf.gg 4158081077076771213686800608146144618247880704 37 38)) (Pf.add (Pf.ez 357882170919196045380237557424400842383310193380048634904576 0 36) (Pf.gg 1413792635267609925331962824671055485406253180819698935136256 35 64))) (Pf.add (Pf.add (Pf.ez 176501491435849829981785747630157921749523123595632510500864 0 33) (Pf.ez 0 44601484130161227337474034328948369734500352 30)) (Pf.add (Pf.hh 7 17) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 131258218 0 (Row.cons 1 66924917 0 (Row.cons 2 195655167 0 (Row.cons 3 47852498 0 (Row.cons 4 0 29 (Row.cons 5 0 4324 (Row.cons 6 4278 0 (Row.cons 7 0 2884 (Row.cons 8 2848 0 (Row.cons 9 0 12903 (Row.cons 10 12334 0 (Row.cons 11 0 32178 (Row.cons 12 32796 0 Row.nil))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 39815955 0 (Row.cons 2 118725934 0 (Row.cons 3 29772545 0 (Row.cons 4 0 34 (Row.cons 5 0 6442 (Row.cons 6 6374 0 (Row.cons 7 0 2729 (Row.cons 8 2695 0 (Row.cons 9 0 38620 (Row.cons 10 29911 0 (Row.cons 11 0 6852 (Row.cons 12 6984 0 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 45804022 0 (Row.cons 3 12686504 0 (Row.cons 4 0 118 (Row.cons 5 0 15187 (Row.cons 6 15037 0 (Row.cons 7 0 12109 (Row.cons 8 11959 0 (Row.cons 9 0 563005 (Row.cons 10 469791 0 (Row.cons 11 0 92295 (Row.cons 12 94067 0 Row.nil))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 1195859 0 (Row.cons 4 326 0 (Row.cons 5 15871 0 (Row.cons 6 0 15815 (Row.cons 7 41018 0 (Row.cons 8 0 40509 (Row.cons 9 1116363 0 (Row.cons 10 0 936732 (Row.cons 11 0 1921198 (Row.cons 12 1958083 0 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 1891286 0 (Row.cons 5 0 395095 (Row.cons 6 0 577627 (Row.cons 7 0 202870 (Row.cons 8 0 386720 (Row.cons 9 17796 0 (Row.cons 10 0 17738 (Row.cons 11 16346 0 (Row.cons 12 0 16323 (Row.cons 13 63935 0 (Row.cons 14 0 128672 (Row.cons 15 0 63855 (Row.cons 16 0 167 Row.nil)))))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1241716 0 (Row.cons 6 0 183358 (Row.cons 7 0 65247 (Row.cons 8 0 122361 (Row.cons 9 0 15738 (Row.cons 10 12273 0 (Row.cons 11 28481 0 (Row.cons 12 0 28921 (Row.cons 13 20343 0 (Row.cons 14 0 76545 (Row.cons 15 0 20318 (Row.cons 16 0 53 Row.nil))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 1146198 0 (Row.cons 7 0 111923 (Row.cons 8 0 215203 (Row.cons 9 29503 0 (Row.cons 10 0 26276 (Row.cons 11 0 12345 (Row.cons 12 12769 0 (Row.cons 13 35474 0 (Row.cons 14 0 38519 (Row.cons 15 0 35430 (Row.cons 16 0 93 Row.nil))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 1050423 0 (Row.cons 8 0 103484 (Row.cons 9 0 44616 (Row.cons 10 36643 0 (Row.cons 11 77462 0 (Row.cons 12 0 78857 (Row.cons 13 17391 0 (Row.cons 14 0 75783 (Row.cons 15 0 17369 (Row.cons 16 0 46 Row.nil))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 962408 0 (Row.cons 9 61081 0 (Row.cons 10 0 52889 (Row.cons 11 0 63846 (Row.cons 12 65273 0 (Row.cons 13 38080 0 (Row.cons 14 0 32276 (Row.cons 15 0 38032 (Row.cons 16 0 100 Row.nil)))))))))))))))
private def cartpoleStep12P2_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 5837662 0 (Row.cons 10 225723 0 (Row.cons 11 359731 0 (Row.cons 12 0 366641 (Row.cons 13 0 585 (Row.cons 14 0 1259 (Row.cons 15 584 0 (Row.cons 16 2 0 Row.nil))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 5351668 0 (Row.cons 11 0 344469 (Row.cons 12 351086 0 (Row.cons 13 621 0 (Row.cons 14 1338 0 (Row.cons 15 0 621 (Row.cons 16 0 2 Row.nil))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 4155846 0 (Row.cons 12 971163 0 (Row.cons 13 77 0 (Row.cons 14 104 0 (Row.cons 15 0 77 Row.nil)))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 4072109 0 (Row.cons 13 0 109 (Row.cons 14 0 153 (Row.cons 15 109 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 458183014 0 (Row.cons 14 0 37 (Row.cons 15 16 0 Row.nil)))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 150975 0 (Row.cons 15 9389 0 (Row.cons 16 0 237 Row.nil))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 122725 0 (Row.cons 16 0 142 Row.nil))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 11065568 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 33485758998936892295172294046478050955427393380065599733300964079459100746540122112 (Row.cons 0 1 0 Row.nil)) (Pf.sq 392528373608455302888746519481094564208125608063852291299030802516836039524352 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))) (Pf.add (Pf.sq 226329342714624090008952532202743810771829666544469978697511966462094973337600 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 335235877999761266490515542699460863049966757625850661102946061859784612642816 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 367144031863674925320798039552151711896998983176077628991566325802614220914688 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 20870157604518211895766733883908276341381681529351513253059244771498023452672 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 421801435836512086947256353936670938846456555451841083735191790718038394798080 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 323679165563738025642561263887778646108732332301800276858398438581830070304768 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 142749677206677295977330415987943800579904058187658674600030684136620341329920 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 200790960642758205038711272052065548271550893855913673449524478508768220413952 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 194669114582399375064283517780745712469496299680175963493623042921423593013248 (Row.cons 0 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 419252468256245377326181089531681018840515405859293408657855981964723939704832 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 226927551083007225801216260770685545384196018730019088368255800338332845604864 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1962109544454897057262109001354004766018547623032609878826406939191733570085322752 (Row.cons 1 1 0 Row.nil))) (Pf.add (Pf.sq 530111735523321440673741799443859533189652028855039267827467530007749458919424 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 10063443696104535357030647809922758357272365746270236923195067006507278139392 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 252241959820928694163390698473069261557833138013223385206836424215576604311552 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 134739876788274699985468840817317371179791403199416149251950868406662099632128 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 146057001127007566674361261827061290846273123096465231179188829120770770731008 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 79271489772323863438525801760766329507682717243983939815709935919177572286464 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 44781379847059849361548674095436920562054955915972397157103572215167763611648 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 210441994269438644959960663224864444057218747898416237605793591636099283812352 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 132474345582307902133157285018024169083166237215842616708280848616581991759872 (Row.cons 1 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 309704867689364700482504375083857850594411707028350521220467951332006821888000 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil))))))))
private def cartpoleStep12P2_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 89864599646119789727927828423176668520377349269813871432571729797678198947840 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 34352951465193321355374562214118374145484515519193630112166134159280144744190050304 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 3366991824398991092561469549837064657335668389498917457100520603843295182848 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 865406942950219427490170115135277187460755727278490930963483951266572162564096 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 521297707335363303877510079602644691579272837786675542600773595982206284595200 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 483773215327999559960243620583062631491510590169167439385452241675876839718912 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 218954048808415923260960361613806786782698065775297777776159641182849875312640 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 40322202309188216679940722790860349711291296932966659047010298569142837444608 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 767736816865358957865726467150675896578315452378350430071860730023995741569024 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 239549706853599034880568175432783063780573334122292569374611269396851236798464 (Row.cons 2 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 820205716773105779545507453013223571073440811188292653176002449515805541400576 (Row.cons 2 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 153715023347317240143905494153526136839324669042493013523099364607521852489728 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 957211650137595418341172827869617217290039924182902565157193162345502021137727488 (Row.cons 3 1 0 Row.nil)) (Pf.sq 218417604107988882176117164014009762677215840210292123349372666918273053360128 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 136755715444799302513452222980389997890456832310027169597949787442323648413696 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 120421051811010157972874750872082501937256424455491670748772953143474422546432 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 52493694911502864682684396161882500045320333175923676374215822057916491366400 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 10057085053066139951324045932670737060343191454235499369830231264558896381952 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 194435829971219682970514891035356699958002261542069142884639454342175193563136 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 54551536339710650025629066680148809607403256670066767161202323494326358769664 (Row.cons 3 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 195799171920115350029425578960402521095955001203787393932584207160942220279808 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 27341125451956980074928031760348775497055221262227031774591519145314631024640 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 1379469100098172541617717439408148112829039629890093736947612480312152773212766208 (Row.cons 4 1 0 Row.nil)) (Pf.sq 2112941254422104186820852797260123892431214406546781923924169072442746077184 (Row.cons 4 1 0 (Row.cons 5 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1099381789801998020826457764622961301392110504400649969734743679826726486016 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 5242212588647352617161205717208645909937593553194891664521901681660917710848 (Row.cons 4 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 4043079371260610795398130672757084808497007797468077100520619804979101696000 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 3183915556511431897335386019003295435185058311986178460458083397214970839040 (Row.cons 4 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 931334508204233838277756929761930609016463751089156145879462904628640743424 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 3405435140076015238409409955988683130428851951831776637189232259511640653824 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 3274528217153468379793124803102406490154244249933777125376473067407586361344 (Row.cons 4 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 1046331031278951608700451295477562681262131457845681815616414858313478438912 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil))))))))
private def cartpoleStep12P2_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2960384845924839779238238633228426685084230351302371264255228836797782949888 (Row.cons 4 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 5841550972638718917137060691153086901722588412561975861355457797375221825536 (Row.cons 4 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 3815513138135267750298918387610194811954903926411871310450163754215636205568 (Row.cons 4 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1908298540004331704423059025243525991203200417271876171361959870877963574499606528 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 352492891169634464315655286154074520933035488535658152531815599682101444608 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 2584752319097493672340828113713781971121107467840614957614251459482402947072 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 4753163691571193374768442014791564658848554238044023516674878807688337162240 (Row.cons 5 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 3452998911270093387363907835944094050064909427648621756640252169360578183168 (Row.cons 5 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1154047908393196961460752962487203702929802382345582506275280837985704083456 (Row.cons 5 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 4965730577305995948857645060593834765758595943277899252187329391257131679744 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 8239435921979164070151572808747696248619730462047478706897569506331851751424 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1174932592838585207481530533726453981948919438095370095991202636286920753152 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2464672529372016145623468901296801434009383788809117877126791421946518044672 (Row.cons 5 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2722483569194046163282876101701382291050221798489247191709074792892541698048 (Row.cons 5 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 1172724034007612227069551411850525333804135083224275572293550628535304978432 (Row.cons 5 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1881270354380412176730276327949064598740492723988971365103261373407941653788884992 (Row.cons 6 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2174471105766181817432981616724861916074698843880974158456060044474429997056 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 2570734872267162037288548124557497332427179265518136902520716372783866576896 (Row.cons 6 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 222498498727834195379321659488086746536118851044828921765329455926841704448 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 1226833725366450247163039897810777213351351777566091402886024818449891459072 (Row.cons 6 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4485258603627824060231587096485557361860759541071285621763135104893119889408 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 3280821045156709192558772981447869096102611612119887123248612677549457145856 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2803399643363818733126761179430718137454758600078972803681800226892364644352 (Row.cons 6 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 4733193732605912975787823936156912375924633894653857893170051184018661048320 (Row.cons 6 1 0 (Row.cons 14 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 309122317126402561475415280315525692989832719754539443419174297459746668544 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 2862368164150797310126603733518013042920500875137196586409108833860505829376 (Row.cons 6 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.add (Pf.sq 2075310428610125723722017638169405621543556515009426852939197078406013723235844096 (Row.cons 7 1 0 Row.nil)) (Pf.sq 1461624234337918436647782857489579342218286053690355783106098730019319709696 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 985293308467820886294185746898668153591920316867044384615001958189587496960 (Row.cons 7 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 3448084867871178505947254289770152807942764238060436441412976452113233084416 (Row.cons 7 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 3755136661093543898286439143326995393296861625123324768865601992305839964160 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 361582491108357636823706859624693363453913599052006551624964644084845117440 (Row.cons 7 1 0 (Row.cons 12 0 1 Row.nil))))))))
private def cartpoleStep12P2_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1817091778183019633955822523420295261121327970193019372243189377641878650880 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 864687290468565839990324038921974530419975398841701354079678287297143373824 (Row.cons 7 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 4052698553089072265417901207573207068653838737349478814804879061690722811904 (Row.cons 7 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 3956343272341529204381524580979957516312168804989008048108255061002260840448 (Row.cons 7 1 0 (Row.cons 16 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2044167319584965407078253799239133985578492463138301776146901092715793206480994304 (Row.cons 8 1 0 Row.nil)) (Pf.sq 1068562878141849038389586076377040465675742946616280098403037812949726003200 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 963173211426357129355457354360070287016814512611238295705706068052310753280 (Row.cons 8 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 2472833600337937889963786112651097726384160284747899969235735966669273563136 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1304430059543416555825168857970357810513259595740203058925717078298066944000 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 3879823610594662223670235442734892135120843359814554972371168154932998045696 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 2151096890300512233766500749335927027476885149055567533709866014846870355968 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 750716753633103204286853264651596612514012025120917286378138084871097024512 (Row.cons 8 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2755756888331923471302099059713419830756488594844080625291513322175478104064 (Row.cons 8 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 81874828455200778551911790339683140278822200110080064489588434093026932072684453888 (Row.cons 9 1 0 Row.nil))) (Pf.add (Pf.sq 22276670059087047668810137410089483174520110113948746298686307161817854509056 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 9577677636875507597971384535687349206824548040642344489557027790802311446528 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 8827292167067050340746328139317141891532253668752091381733537507093956788224 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 5287414072783557336426191596578704645071889681361788799136899482804193067008 (Row.cons 9 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 7608612963948676811713181234206946145288490128736629512438565829740903530496 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 5472160018994447147888245141500136062383100966328845706445489931226852622336 (Row.cons 9 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 18896726132897732399136226464947591438869395674770548083732450311366191874048 (Row.cons 9 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 68403326388113430360156159966713341360467934021049058220324743371161966822956204032 (Row.cons 10 1 0 Row.nil))) (Pf.add (Pf.sq 10059523058076690808791142016212219738787422213534420026905699419486859296768 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 514297432523792441748275702589297105640299287279220694931045817584852140032 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 13396627844691477049036445431716957977454772619322356652511662482081399701504 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 7660872987286574960711637205596107782014449925873903679434256463163511799808 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 15774348478624294179445593173830016016078704171324776524630703702422495166464 (Row.cons 10 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 13065854749275192488959847322261469255620600770722118706468943346131594641408 (Row.cons 10 1 0 (Row.cons 16 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 48887209526456317959741022681219789869275041210012358862314035643706172866167832576 (Row.cons 11 1 0 Row.nil)) (Pf.sq 4956958457699225142283815485892880666408530583774270690875717822968682774528 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 13305303937030744309001108742147308376667939545402598097613751961552087416832 (Row.cons 11 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 11171720046302853697395992789957293066046681888699633884779472515278017921024 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil))))))))
private def cartpoleStep12P2_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 11623693439635223442192630476303511125178226844333283413448402934423388946432 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 7858038517109170724694140765042405545091829729136370975472733255200478855168 (Row.cons 11 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 49826529123608366745391884290251398636650300666582871317679099726926420945944969216 (Row.cons 12 1 0 Row.nil)) (Pf.sq 9390433258487079602418279609143773506299549454227361902315468508610636546048 (Row.cons 12 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1094173989154884914653654284575233000456668194385131827240248135645671718912 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 11446201228834810513271170859793332861617541674895977582409288298959942451200 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 8724463048246217730877337711725076489316184596175724792448171058683571077120 (Row.cons 12 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 1448864361902804333307837494960888695363037420398448209725789061418802896692622460452864 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 271232670194952914520231435134805698797564206637593067367579643790508458770432 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 1193187884469504918463390148851073271196288932604485072689271391921975486054400 (Row.cons 13 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 135721489167352465929402136819528699225462377520372106211506227006265291177984 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 53087214840920423558260548623749928097160796973639951883975833198589896908865536 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 869621225841116136634942665634890761649377742248790089260186748410040156160 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 377698068828113603267367014563110217885386938502024404231269138147416473600 (Row.cons 14 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 50840863720625143138780398691454988301391702844318607385030378900735791193915392 (Row.cons 15 1 0 Row.nil)) (Pf.sq 82337833917211425984096637436964913647741730037992711603088913989925601280 (Row.cons 15 1 0 (Row.cons 16 1 0 Row.nil))))))) (Pf.sq 854738359336276462441157916370344689779223226586429132611775008749238516254999838720 (Row.cons 16 1 0 Row.nil)))
private def cartpoleStep12P2 : Prf := ⟨214, 292, 17, (Pf.add (Pf.add (Pf.add cartpoleStep12P2_c0 cartpoleStep12P2_c1) (Pf.add cartpoleStep12P2_c2 cartpoleStep12P2_c3)) (Pf.add cartpoleStep12P2_c4 cartpoleStep12P2_c5))⟩
private def cartpoleStep12 : Step := Step.rng 24 0 491033096871739392 25040013928179957760 0 cartpoleStep12P1 cartpoleStep12P2
private def cartpoleMainPrf_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 14276595086210475092050164535640437867671164909028509987256993793273583632384 66) (Pf.ez 13967325357687953857403654310586024310868199257649027359521346907174600704 0 65)) (Pf.add (Pf.gg 1177782328944518994811493101808717209037509703508190221292717802385023930887831552 63 67) (Pf.gg 8105433273740744835739195402772384920571787965753734891465853070475264 64 67))) (Pf.add (Pf.add (Pf.ez 14137033894523115603363296687450728619230043469516298818950943467808751616 0 62) (Pf.gg 1177782501673866614116004527521490186571602761800101373454728686492178236303212544 60 67)) (Pf.add (Pf.gg 9174991945551091096696536140723050273958618332426278070546355690930176 61 67) (Pf.ez 16137934034697756299487239827728091263370887051855986674273981904413786112 0 59)))) (Pf.add (Pf.add (Pf.add (Pf.gg 1177782401641516423769851021292122051406833951803287869501554497090008551109165056 57 67) (Pf.gg 12576234298787220344887199466704247197283209298301128241862974273224704 58 67)) (Pf.add (Pf.ez 16290771334143146774308069667754906994787383712107391783835558746259456000 0 56) (Pf.gg 1177782451076909921922293504788606186099900789457403685713327925041145244930801664 54 67))) (Pf.add (Pf.add (Pf.gg 14508823584797433145868102270342887032274276400726952872962092911558656 55 67) (Pf.ez 1310808846296173557098856310178451511537616887901428201277484496322560 0 53)) (Pf.add (Pf.gg 8525345596128812743952553005332192750305369159728119393230826091022160676270543623684096 51 67) (Pf.gg 11698908819109658785990799784400406964538034584505121702412288 52 67))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.ez 1272551695310629659654403850735823737596476515510407419127021130743808 0 50) (Pf.gg 9208500693955748703276924479899315597964714670237676489143498763638806531870952622391296 48 67)) (Pf.add (Pf.gg 11647616586655587240463772489734985589083581476625699259285504 49 67) (Pf.ez 1283825333292078349038642931329082982453800609581721298096100936253440 0 47))) (Pf.add (Pf.add (Pf.gg 8603784656923665864999196972530475948827033636477289293074069135292579182724021531705344 45 67) (Pf.gg 11647599683500538531606636606413720030975386786883123397263360 46 67)) (Pf.add (Pf.ez 1224039584497205493111171149632943925941158365566993040888795219623936 0 44) (Pf.gg 8629512562984997074849408125855071000961457505455593096545557763445856426153726412062720 42 67)))) (Pf.add (Pf.add (Pf.add (Pf.gg 11647611775195833555073494390848755186831080329441956736270336 43 67) (Pf.gg 1327713457392864773555929357403066954002644704615625808806936576 40 67)) (Pf.add (Pf.gg 1327952370652622161611384162393915816567184152738212024254726144 41 67) (Pf.gg 20391588962783142465554710424688368742804777598976 40 41))) (Pf.add (Pf.add (Pf.ez 639524075113579255086945001990197243623018118720475797831511877061967872 0 39) (Pf.gg 191360879125903808053423536988895045545670174752409890727043526812076811178999808 37 67)) (Pf.add (Pf.gg 2038772265099746783803398743381073916930917160373152460849866667458560 38 67) (Pf.ez 222235334847319517030173934361519692926435998145099841138604756302823424 0 36))))))
private def cartpoleMainPrf_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 191360901273996832181693463975392042307401409327396501180449760608312656524214272 34 67) (Pf.gg 1103864375783262106383895720670324379682931379495528415876476552871936 35 67)) (Pf.add (Pf.ez 198448074546619439807149480863070544723968 0 33) (Pf.hh 1733145 20))) (Pf.add (Pf.add (Pf.ez 0 28374334238129851029756539903334359760896 32) (Pf.hh 543581534 17)) (Pf.add (Pf.ez 2637512619492927052064208766627741696000 0 31) (Pf.hh 374 14)))) (Pf.add (Pf.add (Pf.add (Pf.ez 0 674254188930513716058241571895765893120 30) (Pf.hh 7781 11)) (Pf.add (Pf.ez 196293546709318796595637772267435193270272 0 29) (Pf.hh 21835328 8))) (Pf.add (Pf.add (Pf.ez 2532346883510176603419361806868268711936 0 28) (Pf.hh 2609890 5)) (Pf.add (Pf.ez 0 565888515702414232751215896911576825856 27) (Pf.hh 6444 2))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 23378798432245136246589141211309827642563201545011200 26 64) (Pf.gg 23608112559868559411025882704264860313222532193845248 25 61)) (Pf.add (Pf.gg 26770491546689268833129443579950876570818377347497984 24 58) (Pf.gg 26966984222682635179061524329070992148226461562568704 23 55))) (Pf.add (Pf.add (Pf.gg 984031389293345098710990492219924309693385435774976 22 38) (Pf.gg 310406392984942880984899685469052228208726263201792 21 35)) (Pf.add (Pf.gg 1812375200936128921523182020645717923216563145466875400002157412841311192943165440 63 60) (Pf.gg 6473781008276353104411359863771612089457290090212785442596653386170368 63 61)))) (Pf.add (Pf.add (Pf.add (Pf.gg 1812150480643662695976470138264369531453075348265748908087301994679059428021370880 63 57) (Pf.gg 77876400427654923725580469764382142840173908971121458241928543535628288 63 58)) (Pf.add (Pf.gg 1812339700418609626340558457821940920557675328468165497774612811471330802281742336 63 54) (Pf.gg 13581595355442047287651336658518525958538579518496104278788361578086400 63 55))) (Pf.add (Pf.add (Pf.gg 12314836229683333372325963859500040039475441622531895688905978095775639769295587966451712 63 51) (Pf.gg 18005867916685222830489557248562262146821118786609869070794752 63 52)) (Pf.add (Pf.gg 16695585266460352050189359870016110666046932267286085863320923903698717877705711741304832 63 48) (Pf.gg 17917345756339868672472881269394865326870341460802849401208832 63 49))))))
private def cartpoleMainPrf_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 11940731360466355266217228080427387272111826851617085806334242695937404326107044590387200 63 45) (Pf.gg 17927103422750565989398953655164479869776849418508856438292480 63 46)) (Pf.add (Pf.gg 16897126934581358205217322512664560175108938704781753991894972339054755555904479595331584 63 42) (Pf.gg 17917074791994020373480628330570138567041518400621284314578944 63 43))) (Pf.add (Pf.add (Pf.gg 294428965838050502006755699433385177135247365350820098592833333084237226800316416 63 37) (Pf.gg 193815086046055138492980279315887538359194617340406971489290051133636608 63 38)) (Pf.add (Pf.gg 294462327753003292610937267606320188923899282385274532851327758069033851909308416 63 34) (Pf.gg 1009431372451895280517329560136287692902247206114811904145379542695936 63 35)))) (Pf.add (Pf.add (Pf.add (Pf.gg 5745578183658715746402763151776274781830701971733122389847916563922944 64 60) (Pf.gg 2484296235327396263832762330985700253987162845872128 64 61)) (Pf.add (Pf.gg 40625021225180486265351609136305510955121328355893336632134544876634112 64 57) (Pf.gg 3113804060089552036448348983083067933789092405313536 64 58))) (Pf.add (Pf.add (Pf.gg 7258296739720970123928969384791138040465327129204194106956595710656512 64 54) (Pf.gg 2740346464266361497124571696993719137070136636211200 64 55)) (Pf.add (Pf.gg 6434348436346718175734093645730014282684706069762883599199278838317056 64 51) (Pf.gg 8587735859187699653289174599795636020003020472320 64 52))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 8057260169861575610416228305718364890599016066448202880956507046805504 64 48) (Pf.gg 19622286788840231582387405260274616209930784342016 64 49)) (Pf.add (Pf.gg 7286662180357919089733151773824679121448359037520813776541827769303040 64 45) (Pf.gg 7507392549133747692543327740125360796374036119552 64 46))) (Pf.add (Pf.add (Pf.gg 7253823492570158922860475537630837917657648892817217467569257339420672 64 42) (Pf.gg 27077065605830364202423761017613778721649811521536 64 43)) (Pf.add (Pf.gg 14281762489848020430957719757354496892926478834452917100347002298826752 64 37) (Pf.gg 511499099258307024879688533818392118011428557815808 64 38)))) (Pf.add (Pf.add (Pf.add (Pf.gg 1067658791739192268756788812341628235569445760551568255814123097423872 64 34) (Pf.gg 344553060493880966262500787677191246639406637907968 64 35)) (Pf.add (Pf.gg 1812339882124596903454131244875993138020496961183429271266294999915707961094176768 60 57) (Pf.gg 11104360294770410119507423476697600708721188745689869707656620568215552 60 58))) (Pf.add (Pf.add (Pf.gg 1812150837683768435195897387122052285375748737412500328666997863092020153587597312 60 54) (Pf.gg 65728148917128202289442815594451052076102680267129003569424441335087104 60 55)) (Pf.add (Pf.gg 13861133756702923355919255945997314941064398353118109998475955551651390318689073533812736 60 51) (Pf.gg 17996185785686509997697428923608741342925430979944002351005696 60 52))))))
private def cartpoleMainPrf_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 12279276360602157192371722496332848080117105200940966310946056271477561715469403289550848 60 48) (Pf.gg 17926860280214061344266140896174226306138788888355436115263488 60 49)) (Pf.add (Pf.gg 14677588036870637924423490533442374934103003708405146705120649836210004957870885638766592 60 45) (Pf.gg 17917052616586054753210785468255506310509006791808407471915008 60 46))) (Pf.add (Pf.add (Pf.gg 10924586350654025391467500170886066256172241703133169378540599920316223318594291467550720 60 42) (Pf.gg 17927116687337810760285696125222663623044118987258231219290112 60 43)) (Pf.add (Pf.gg 294462208984971754570428200864436228052954871687724030882098319471536317497606144 60 37) (Pf.gg 1830281458782221919672281735076612790208143779001217656627668633780224 60 38)))) (Pf.add (Pf.add (Pf.add (Pf.gg 294428919589784968215797971437552736910418344683278543146616282723398062471905280 60 34) (Pf.gg 127448044794922296671892268204068383520324486444940821723940231426605056 60 35)) (Pf.add (Pf.gg 8401363150954030852882856161597109931785967637134079741933569808793600 61 57) (Pf.gg 2639419027562191535919011082812563898196320560611328 61 58))) (Pf.add (Pf.add (Pf.gg 40360283474958758126752938465108372576375790727208301862981746074583040 61 54) (Pf.gg 3105747943390037413408901113413680287670220565250048 61 55)) (Pf.add (Pf.gg 6787082759941161746159814059156538278203026188316333024352129182072832 61 51) (Pf.gg 22244616621376084646783105396250918925999915663360 61 52))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 8177389181787188526835382128759663663210211822975624287112483856973824 61 48) (Pf.gg 8077207765214027982695395837319926522924083707904 61 49)) (Pf.add (Pf.gg 6031343882606987663215321653524280812670870248525141494552390252101632 61 45) (Pf.gg 35843156775429129840585491874514207458954491985920 61 46))) (Pf.add (Pf.add (Pf.gg 9677450402439593692163829487624776202256861495885382377029044084408320 61 42) (Pf.gg 6902889748083519127136803990401564483758629847040 61 43)) (Pf.add (Pf.gg 1187066331277166312397257571657676309298760645840902459652716443467776 61 37) (Pf.gg 558342938906086729266264385743313175261742549172224 61 38)))) (Pf.add (Pf.add (Pf.add (Pf.gg 19046440790137598605406532087603786303382923963784607633179668247478272 61 34) (Pf.gg 323539052392573880169048824004579318272843296276480 61 35)) (Pf.add (Pf.gg 1812314204764923399237108605798940380397544823997049448408415587220677225439297536 57 54) (Pf.gg 10322316451323454214981439461167438001486682892611534459907159397236736 57 55))) (Pf.add (Pf.add (Pf.gg 8842444389102332306007706652188551408663494405016425726186478348510033452407010141143040 57 51) (Pf.gg 18004571073852606435564527836643115263479763596196836446044160 57 52)) (Pf.add (Pf.gg 23430695029386049389312524587922836859989365490373138157077513423494644492235765572435968 57 48) (Pf.gg 17918609239590512982799738605228531095043900201901963679367168 57 49))))))
private def cartpoleMainPrf_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 9845801557908821698201551808162959347368867635531406385485716081397355879580468246478848 57 45) (Pf.gg 17925739611155050666895715048397847714436396343253777820680192 57 46)) (Pf.add (Pf.gg 18217296961120177993531105715357458449551085008406488941687690487961765505942756880547840 57 42) (Pf.gg 17918426972421339238160578403901748308845257720869889190658048 57 43))) (Pf.add (Pf.add (Pf.gg 294433483030925530865023453071458041248767237539408487134641818900749118733287424 57 37) (Pf.gg 157173616208081548398418963887554780646050221446988043585477694334173184 57 38)) (Pf.add (Pf.gg 294457810851778176022175918501507599194024157557636321952535070801652576411451392 57 34) (Pf.gg 913208769899069162506994799954023236110967036144416703825947081572352 57 35)))) (Pf.add (Pf.add (Pf.add (Pf.gg 8921852001279897052356606992067113787382856036326565224302133750267904 58 54) (Pf.gg 4072644721364287312378260943884462119598625591918592 58 55)) (Pf.add (Pf.gg 8198071630060135614765807332814424021715141761461479195315071310888960 58 51) (Pf.gg 8859252079320123994928927394316659143576802820096 58 52))) (Pf.add (Pf.add (Pf.gg 6952322575880937110973460185598092152744845782197134869021333718564864 58 48) (Pf.gg 21363726018016784794825890896071713314823592738816 58 49)) (Pf.add (Pf.gg 5849499910918100133144116248470204635287065236125592822383278775336960 58 45) (Pf.gg 14057590016905114975403564531518475985699783835648 58 46))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 9900503493102904195160800151132439960571921118474352163623307562713088 58 42) (Pf.gg 11328331993133469447182360283129945282154437017600 58 43)) (Pf.add (Pf.gg 32867955082226715767986916637926697028749277872461685976317528249466880 58 37) (Pf.gg 539285410008802643246403817903078610493622993289216 58 38))) (Pf.add (Pf.add (Pf.gg 1666619251313201183823967163523039623185861106142871902089044211793920 58 34) (Pf.gg 453942483996227307721516636540007458553149570154496 58 35)) (Pf.add (Pf.gg 24518389943483753809137665684475763424342420733024955766692366236415358887548922540064768 54 51) (Pf.gg 17997481398248408276437419187245914353518521368204124484534272 54 52)))) (Pf.add (Pf.add (Pf.add (Pf.gg 10080924760133550177126616172647677651074805180033019112867067091180113760767225913933824 54 48) (Pf.gg 17925596458484864409152856929451588724094206846131778502000640 54 49)) (Pf.add (Pf.gg 19983407699577185669099147550287138145561533937672088479467081800762217860237389841039360 54 45) (Pf.gg 17918415016388269529125088852502443788438157366543971870834688 54 46))) (Pf.add (Pf.add (Pf.gg 10426577710373566669810298725106496603077976737978894357644297383595491694833355930468352 54 42) (Pf.gg 17925764090238989810338361390522606853724122238193111532568576 54 43)) (Pf.add (Pf.gg 294457697939936650930752937522257936134444913013924131857635127918080479864029184 54 37) (Pf.gg 1647804299513939560318857345815799703054216982964173841320195865444352 54 38))))))
private def cartpoleMainPrf_c5 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 294433439617468480434121629243840028704190219802034101511472208980358347792318464 54 34) (Pf.gg 107245099046157709077965811234621963491670383229544267148695228351774720 54 35)) (Pf.add (Pf.gg 6004599592892003982168007400541134613045029135941993599674307307372544 55 51) (Pf.gg 31580945776178546981481958260621256052555022073856 55 52))) (Pf.add (Pf.add (Pf.gg 12178174862671125029828606451024040741552317550177270746805027991453696 55 48) (Pf.gg 8590119333933062474816467935237407030851881926656 55 49)) (Pf.add (Pf.gg 8378134527547935363820476316953799344932095141852627727285466693632000 55 45) (Pf.gg 13855744057110892570617494254258902797435858321408 55 46)))) (Pf.add (Pf.add (Pf.add (Pf.gg 7731373687397641816116478285000903823034809756533230885999337334112256 55 42) (Pf.gg 13604507986465353873979864695794983625312362823680 55 43)) (Pf.add (Pf.gg 1891975089621607991872407077911669817203182388046460392114646427893760 55 37) (Pf.gg 759819373005955515132475928096675578805568481001472 55 38))) (Pf.add (Pf.add (Pf.gg 39294300691053795237422065008118659257852766145709173839975107509878784 55 34) (Pf.gg 351744630499339589659928189646922703148379308818432 55 35)) (Pf.add (Pf.gg 794765066818031173387538420796521099922340332703921163489894075700917395576429504563773440 51 48) (Pf.gg 5037391111328577992047966947047635677336855618523777323930778337280 51 49))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 3567290702138953676604818960043879842546638879803350538193142588534537334773608544731136 51 45) (Pf.gg 132095728747443525223634221921286737937803477937100072798904593154048 51 46)) (Pf.add (Pf.gg 121553967657767692771755703659225100838685073555016005852999157837118064764686010897399808 51 42) (Pf.gg 5696844751814627078469666845055324042706815768767711286852696670208 51 43))) (Pf.add (Pf.add (Pf.gg 1265539805814693711803586892703287366760340909418164895773827691862058014123588333862912 51 37) (Pf.gg 8509236669096741548615358520204222286119496948853288121052568496373760 51 38)) (Pf.add (Pf.gg 6024328936686997374853062034028890752925424863731735841465703193940469395484579333144576 51 34) (Pf.gg 156327971698755610118555377165802108262884680479052199559351106535424 51 35)))) (Pf.add (Pf.add (Pf.add (Pf.gg 9335666218755890495429888331090391848645725420335647239061217738752 52 48) (Pf.gg 178198405649528959290753904724963462479872 52 49)) (Pf.add (Pf.gg 185773891817448071591699612991052724142545719138832366323659305910272 52 45) (Pf.gg 177825194925213844249233882231491564404736 52 46))) (Pf.add (Pf.add (Pf.gg 10732920130886542382385071222724956656210325205711013992484265000960 52 42) (Pf.gg 178206927581953389876327041787922269339648 52 43)) (Pf.add (Pf.gg 2925349863019335633887432731896598474575622196429814820241408 52 37) (Pf.gg 1198664902721598832136098123624613565933144768512 52 38))))))
private def cartpoleMainPrf_c6 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 2924100220652495720740492421948628738145260213233085906419712 52 34) (Pf.gg 4957908833516984454487136837805464931143434371072 52 35)) (Pf.add (Pf.gg 128962686610170591563466762731586896714166403918546407715030178011616208728584265847013376 48 45) (Pf.gg 11318015581421842493738311034419896472592540310817192900369080909824 48 46))) (Pf.add (Pf.add (Pf.gg 7426042221452576861500862106267592841918301319471304301127535701811918518997504474742784 48 42) (Pf.gg 132017768738905467106786475906205357833399376768357979287647892275200 48 43)) (Pf.add (Pf.gg 4371178136636399580442068926774569995093315927093936098777876289152257527992819002638336 48 37) (Pf.gg 531616643996638795791218875890931615275692884943217607626187008376832 48 38)))) (Pf.add (Pf.add (Pf.add (Pf.gg 1573622524657359859354640061022657933744646107044728165399158067513551138209691898740736 48 34) (Pf.gg 4943089843389643101789520649993436610848589872660407100479045048991744 48 35)) (Pf.add (Pf.gg 5601538009599348003896764091560491817983101205411340368373031632896 49 45) (Pf.gg 177423219542829982852679887909248057737216 49 46))) (Pf.add (Pf.add (Pf.gg 195650395842986369472681395014643536948811293875788315408308952367104 49 42) (Pf.gg 177039836545661985166956869081404461285376 49 43)) (Pf.add (Pf.gg 2911288790682013979855173334373328001264985225702323383173120 49 37) (Pf.gg 9529577078093815696393600257687285912914005852160 49 38))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 2912523840046326160306573517557876435078652441218924341624832 49 34) (Pf.gg 479907893583063262601240813690053613817889292288 49 35)) (Pf.add (Pf.gg 731682194488187857216642670318657879523028388403555058469887640568391860321284632059314176 45 42) (Pf.gg 5698905180008206466717189302783782266127448169248072265824915685376 45 43))) (Pf.add (Pf.add (Pf.gg 1333669893556118200241568499282989419919369277556830776082407320453722184398100253114368 45 37) (Pf.gg 6062099159027658794202443007513821977899376775428142253297899801673728 45 38)) (Pf.add (Pf.gg 5211823874503281590967709539611887823298416128951926679384744993350993850931391479414784 45 34) (Pf.gg 168464452558010168783133364931086212994075534755852175336151581720576 45 35)))) (Pf.add (Pf.add (Pf.add (Pf.gg 10744616243088896950804291224905849176264818977829111170738581143552 46 42) (Pf.gg 177434401632632590550738773959829838888960 46 43)) (Pf.add (Pf.gg 2912544642446217496393415265570884849948810511996468850589696 46 37) (Pf.gg 1246717614276593718673543593018363492452324605952 46 38))) (Pf.add (Pf.add (Pf.gg 2911250703991970602491634791174333654550086889095892347912192 46 34) (Pf.gg 3751322531797512214863449579813442840075937251328 46 35)) (Pf.add (Pf.gg 3670884230568306211225806409980488313504226137554308207282875035441648836918947814047744 42 37) (Pf.gg 553017004535338463047935291123533645338700819577853295977919584141312 42 38))))))
private def cartpoleMainPrf_c7 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 1541019390486602026569007490781936806774851437778765809592493101172795010669644930351104 42 34) (Pf.gg 4166263771496269315676123646583154488213748254534734046237027230285824 42 35)) (Pf.add (Pf.gg 2911255456717460249666205267443896022558538592925889018724352 43 37) (Pf.gg 6538748472187955481237288762121055840094174314496 43 38))) (Pf.add (Pf.add (Pf.gg 2912555077276669227045520713901390577856092313431323858436096 43 34) (Pf.gg 471899251819439218353635869880300189803320705024 43 35)) (Pf.add (Pf.gg 47842363666747803241526519673018810439861041211633079577987834147324583603077120 37 34) (Pf.gg 125116231477356432245125009975820417073899863415147931682483310952448 37 35)))) (Pf.add (Pf.add (Pf.add (Pf.gg 248481958189574990800610490963437091802344785669869442115090388090880 38 34) (Pf.gg 88733360394257747463116484939882152865636074651648 38 35)) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 0 1785076704627 0 (Row.cons 1 1573829910186 0 (Row.cons 2 7036802510923 0 (Row.cons 3 1667822225764 0 (Row.cons 4 0 7745757430 (Row.cons 5 0 792457832726 (Row.cons 6 799796956771 0 (Row.cons 7 0 836714382901 (Row.cons 8 845124825576 0 (Row.cons 9 567631693 0 (Row.cons 10 0 835007179 (Row.cons 11 568533054 0 (Row.cons 12 0 773506055 (Row.cons 13 4050893650 0 (Row.cons 14 0 1050125454 (Row.cons 15 427644739 0 (Row.cons 17 24537963 0 (Row.cons 19 89020 0 (Row.cons 20 0 68287336 (Row.cons 21 0 341436 (Row.cons 22 0 296926 Row.nil)))))))))))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 1 148148337840 0 (Row.cons 2 226685419713 0 (Row.cons 3 137654538305 0 (Row.cons 4 0 3507587125 (Row.cons 5 0 787667769675 (Row.cons 6 796727089163 0 (Row.cons 7 872771415601 0 (Row.cons 8 0 877714448428 (Row.cons 9 0 679684852 (Row.cons 10 851780597 0 (Row.cons 11 0 976860376 (Row.cons 12 861585551 0 (Row.cons 13 0 2640477164 (Row.cons 14 967429671 0 (Row.cons 15 0 759329677 (Row.cons 17 0 45312275 (Row.cons 19 0 26740 (Row.cons 20 126100711 0 (Row.cons 21 630503 0 (Row.cons 22 617133 0 Row.nil))))))))))))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 2 17624557239 0 (Row.cons 3 1814688283 0 (Row.cons 4 0 60555817210 (Row.cons 5 79573351461 0 (Row.cons 6 0 11963460375 (Row.cons 7 19378649919 0 (Row.cons 8 3855457388 0 (Row.cons 9 0 1177691746 (Row.cons 10 762077568 0 (Row.cons 11 7976458078 0 (Row.cons 12 0 7991979455 (Row.cons 13 21219186894 0 (Row.cons 14 0 10579887821 (Row.cons 15 10958910225 0 (Row.cons 16 0 107 (Row.cons 17 0 25681094181 (Row.cons 18 0 2 (Row.cons 19 0 1124253 (Row.cons 20 8672623682 0 (Row.cons 21 43363076 0 (Row.cons 22 38581002 0 Row.nil)))))))))))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 3 2109252510 0 (Row.cons 4 0 64016007849 (Row.cons 5 57095187684 0 (Row.cons 6 0 60128212019 (Row.cons 7 99121722827 0 (Row.cons 8 0 51707307092 (Row.cons 9 7586347759 0 (Row.cons 10 0 7565909792 (Row.cons 11 2730384549 0 (Row.cons 12 0 3090313211 (Row.cons 13 46137230105 0 (Row.cons 14 0 18686716206 (Row.cons 15 27479825668 0 (Row.cons 16 93 0 (Row.cons 17 18107479886 0 (Row.cons 18 2 0 (Row.cons 19 1125762 0 (Row.cons 20 3634516983 0 (Row.cons 21 18172567 0 (Row.cons 22 22529614 0 Row.nil)))))))))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 4 2332042410423 0 (Row.cons 5 0 234141803815 (Row.cons 6 0 583931649766 (Row.cons 7 0 295908588028 (Row.cons 8 0 644849516932 (Row.cons 9 36581039300 0 (Row.cons 10 0 28579773246 (Row.cons 11 35889228934 0 (Row.cons 12 0 28933013837 (Row.cons 13 123676072254 0 (Row.cons 14 0 209174581528 (Row.cons 15 0 88068836260 (Row.cons 16 13 0 (Row.cons 17 0 173707734 (Row.cons 19 0 40739 (Row.cons 20 308456057 0 (Row.cons 21 1679284 0 (Row.cons 22 1771827 0 Row.nil))))))))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 5 1185809903861 0 (Row.cons 6 653539992799 0 (Row.cons 7 90853679187 0 (Row.cons 8 0 440978402817 (Row.cons 9 48791683957 0 (Row.cons 10 0 47897564404 (Row.cons 11 47504190330 0 (Row.cons 12 0 47682702259 (Row.cons 13 178509208038 0 (Row.cons 14 0 212959114896 (Row.cons 15 0 29003621308 (Row.cons 16 5 0 (Row.cons 17 803470107 0 (Row.cons 19 54924 0 (Row.cons 20 0 657938570 (Row.cons 21 0 3262638 (Row.cons 22 0 3112387 Row.nil)))))))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 6 705221429680 0 (Row.cons 7 0 867929006103 (Row.cons 8 0 174760171793 (Row.cons 9 0 61745848075 (Row.cons 10 60961926946 0 (Row.cons 11 0 61188948208 (Row.cons 12 60511560791 0 (Row.cons 13 0 223644385979 (Row.cons 14 148120040426 0 (Row.cons 15 0 93289768690 (Row.cons 16 12 0 (Row.cons 17 243155508 0 (Row.cons 19 0 78468 (Row.cons 20 1257117457 0 (Row.cons 21 6373953 0 (Row.cons 22 6566331 0 Row.nil))))))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 7 874041227290 0 (Row.cons 8 867533898853 0 (Row.cons 9 2538033758 0 (Row.cons 10 0 2183023001 (Row.cons 11 2812178097 0 (Row.cons 12 0 2579457893 (Row.cons 13 12715375004 0 (Row.cons 14 0 142295318339 (Row.cons 15 0 140668122205 (Row.cons 16 8 0 (Row.cons 17 0 1316252845 (Row.cons 19 0 88243 (Row.cons 20 625396387 0 (Row.cons 21 3258304 0 (Row.cons 22 3132918 0 Row.nil))))))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 8 43016097467 0 (Row.cons 9 4666932615 0 (Row.cons 10 0 4624693702 (Row.cons 11 0 7098713583 (Row.cons 12 6800524971 0 (Row.cons 13 0 988562943 (Row.cons 14 0 244145271 (Row.cons 15 0 6744920468 (Row.cons 16 266 0 (Row.cons 17 55827425684 0 (Row.cons 18 5 0 (Row.cons 19 572620 0 (Row.cons 20 0 2120173022 (Row.cons 21 0 10559207 (Row.cons 22 197415 0 Row.nil)))))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 9 9354651532 0 (Row.cons 10 0 1639224055 (Row.cons 11 0 5204596845 (Row.cons 12 0 2825785283 (Row.cons 13 0 12993318874 (Row.cons 14 0 444839782 (Row.cons 15 444839938 0 (Row.cons 16 0 223 (Row.cons 17 0 47323550628 (Row.cons 18 0 4 (Row.cons 19 0 1968665 (Row.cons 20 9568815758 0 (Row.cons 21 47694078 0 (Row.cons 22 38346830 0 Row.nil))))))))))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 10 9150871382 0 (Row.cons 11 0 3761137423 (Row.cons 12 0 6088286139 (Row.cons 13 10445465197 0 (Row.cons 14 359885042 0 (Row.cons 15 0 359885166 (Row.cons 16 170 0 (Row.cons 17 38582507871 0 (Row.cons 18 3 0 (Row.cons 19 1633693 0 (Row.cons 20 0 7798605020 (Row.cons 21 0 38986709 (Row.cons 22 0 31454984 Row.nil)))))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 11 5085265892 0 (Row.cons 12 0 4532476353 (Row.cons 13 0 19074084593 (Row.cons 14 0 415526003 (Row.cons 15 415526273 0 (Row.cons 16 385 0 (Row.cons 17 85955898191 0 (Row.cons 18 8 0 (Row.cons 19 15758 0 (Row.cons 20 4292561817 0 (Row.cons 21 21143201 0 (Row.cons 22 37644149 0 Row.nil)))))))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 12 1764677409 0 (Row.cons 13 1242765203 0 (Row.cons 14 56907824 0 (Row.cons 15 0 56908113 (Row.cons 16 0 169 (Row.cons 17 0 12998264679 (Row.cons 18 0 1 (Row.cons 19 627494 0 (Row.cons 20 0 1750698452 (Row.cons 21 0 9814398 (Row.cons 22 0 13072070 Row.nil)))))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 13 22903270813 0 (Row.cons 14 0 97216313 (Row.cons 15 97215635 0 (Row.cons 16 51 0 (Row.cons 17 15344016990 0 (Row.cons 18 2 0 (Row.cons 19 0 4028472 (Row.cons 20 12624345110 0 (Row.cons 21 62666298 0 (Row.cons 22 64233077 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 14 232094337 0 (Row.cons 15 0 231908443 (Row.cons 16 16746 0 (Row.cons 17 0 22250844390 (Row.cons 18 0 73 (Row.cons 19 42043317 0 (Row.cons 20 0 15817436816 (Row.cons 21 92570551 0 (Row.cons 22 259980078 0 Row.nil)))))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 15 9256268 0 (Row.cons 16 0 270939 (Row.cons 17 446799165 0 (Row.cons 18 0 3595 (Row.cons 19 0 843662 (Row.cons 20 317592123 0 (Row.cons 21 0 1861559 (Row.cons 22 0 5219540 Row.nil)))))))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 16 7797230613 0 (Row.cons 17 54028 0 (Row.cons 19 0 103 (Row.cons 20 45235 0 (Row.cons 21 0 262 (Row.cons 22 0 740 Row.nil))))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 17 54737315738 0 (Row.cons 18 0 24 (Row.cons 19 13801858 0 (Row.cons 20 1795160491 0 (Row.cons 21 78987015 0 (Row.cons 22 92012233 0 Row.nil))))))))) (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 18 29506607 0 (Row.cons 19 12 0 (Row.cons 20 1866 0 (Row.cons 21 71 0 (Row.cons 22 78 0 Row.nil)))))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 19 511385338 0 (Row.cons 20 1491832737 0 (Row.cons 21 0 3742407211 (Row.cons 22 0 22195802 Row.nil)))))) (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 20 8195662901 0 (Row.cons 21 572266525 0 (Row.cons 22 225422668 0 Row.nil)))) (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 21 8493921246 0 (Row.cons 22 0 29909739 Row.nil))))))))
private def cartpoleMainPrf_c8 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 6901746346790563787434755862277025452451108972170386555162524223799296 (Row.cons 22 286930915 0 Row.nil)) (Pf.sq 49373486428773295668086746631359915779962886641214765019551784691987629754392548212736 (Row.cons 0 1 0 Row.nil))) (Pf.add (Pf.sq 3023137583549769750881903660453984107635615277440175105828161897976066570369105920 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil))) (Pf.sq 2272794761305701109504302277644198373990684153655900670267527204893949769430335488 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 5057149426648799129533782177973320703274009424174439663511819526718249673879977984 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 5139880297090644540004914925351302523965366493919716143920115455978567467404361728 (Row.cons 0 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 3418719233822427960775823706757780907891002205548703962258120424532784682620682240 (Row.cons 0 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 5099955129613448097631361293696688220427831627056702508219636607540379249213964288 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 4094238983993818540623805182296067960687753272381081032396856250627530025861120000 (Row.cons 0 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 1594890333959749419947685426254018285038101519450695809900941236995750386657656832 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 1488075028216527709572448803370041196917869104531136130666305140545813719203971072 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 2556419998449496776210143757405753574646222242679689947411731237498494105258295296 (Row.cons 0 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3527478404762989695917563032558522935979784804564028226185491208902298965249097728 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 3954529510740444579745709206708811127858489294001907518759777845805507506692161536 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 1342933831026468713508888382279109810800715246900491459619182296843357859124084736 (Row.cons 0 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 212920179625429391146895133886292798066771009533356971538760234572803023963160576 (Row.cons 0 1 0 (Row.cons 14 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 3061863260253439427509164298228849978165716959920912472282180955729676851180732416 (Row.cons 0 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 5248858067591712623243360783032349437573293315755910261619325052764385173928148992 (Row.cons 0 1 0 (Row.cons 17 0 1 Row.nil)))) (Pf.add (Pf.sq 3763581380709193979946013080481596086300296240113743279008532719149128010193436672 (Row.cons 0 1 0 (Row.cons 19 1 0 Row.nil))) (Pf.sq 1562004187799981113668692514426489223658679361999386043994887699969307112848228352 (Row.cons 0 1 0 (Row.cons 20 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4257919164991629086797384185805795775599844575253135664725693036720062246617612288 (Row.cons 0 1 0 (Row.cons 21 0 1 Row.nil))) (Pf.sq 2376128474637032096824377645564997732449696455196264025221426677145498241520893952 (Row.cons 0 1 0 (Row.cons 22 0 1 Row.nil)))) (Pf.add (Pf.sq 2822325564775915415134273791087220495655084499955407614846438694680657995716515332096 (Row.cons 1 1 0 Row.nil)) (Pf.sq 17746414094337681585546358203245195727781815804272290850773570188995915648335872000 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 617751732066776345970524886547291479454250618213441084155877428766825185988837376 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 4414269393166984735151629788594429917736080288721165852758535712498712490268426240 (Row.cons 1 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 3344717229519958264543566028380380682424592834928290834953328952920886753791836160 (Row.cons 1 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 5195145467997179684189800053334170893958467204229662197281347263619687581724180480 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1673434062762036873026315846781735970970124551055506508907044088897223332051550208 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 6323354647048962423076324689933737616806950602877691031315847734978570058301702144 (Row.cons 1 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 1348497747225557197389836828619262429125487320759566918415885846379051766494789632 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 2672196097263858938410010122509801663956417001319984799024631898953376962835382272 (Row.cons 1 1 0 (Row.cons 10 0 1 Row.nil))))))))
private def cartpoleMainPrf_c9 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 3120308707164094922169066024649230542101065332813714888982818925526088233301049344 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 3264571825304992589055224560270482137740974539413843899065290753695909492639662080 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 1267500653135683209358851390173406876527477022887896275995842151825168968494088192 (Row.cons 1 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 302087841042729984694041888347141112148450750874337669789858848312662399142330368 (Row.cons 1 1 0 (Row.cons 14 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2253129032441941113702828139280685617060106475298250251156500782629255056302538752 (Row.cons 1 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 4567228496688015686794162695985226182403202437742558511313900673391064476777709568 (Row.cons 1 1 0 (Row.cons 17 0 1 Row.nil)))) (Pf.add (Pf.sq 3445276548443119448708736219863171897383179281530756588579251979593351538289934336 (Row.cons 1 1 0 (Row.cons 19 1 0 Row.nil))) (Pf.sq 1835417410862635857747037271551409046627363242942332310420817567270647848161509376 (Row.cons 1 1 0 (Row.cons 20 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 3814449942759218092068448817422955684992670931879176244538128061198066292310933504 (Row.cons 1 1 0 (Row.cons 21 0 1 Row.nil))) (Pf.sq 2091811668537658367714080707491369736301081291113797950248502071401390523165966336 (Row.cons 1 1 0 (Row.cons 22 0 1 Row.nil)))) (Pf.add (Pf.sq 50446291212926788199567610190892012616537913565197284704643353292877603729860022239232 (Row.cons 2 1 0 Row.nil)) (Pf.sq 12419718847310667156086953330411888200459776120391220164292175022992633768206925824 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 20011984844832406646786140434933801284136027438700456126821669556103338906638876672 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 11147154070849126202052079635180414464475204039796194041873045086094047508518928384 (Row.cons 2 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 18406625483277616996550542111286020726706932002198133460355778447890465269127053312 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 9819971738719812489692584397815865550296255865823032746444372375002063444023181312 (Row.cons 2 1 0 (Row.cons 7 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 11931974100630374163914237367844715326494965922230724941734369293452940920789925888 (Row.cons 2 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 5877629011938215492518394257858637530874807958283120859649661411754473483598299136 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 10669386268714090320749201742482064789302264224237555890276513066331396244169031680 (Row.cons 2 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 13897593493008124885282480259453111827787627139209167904676118860953527866569523200 (Row.cons 2 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 15184535529757649240859288170639335091523395743659249493246846416842287481855410176 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 5385873717718934340058051883078973916922088081163965361086569412780117700334583808 (Row.cons 2 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 42331722069528306772739157094644224346727466818767257496269323015772985112920064 (Row.cons 2 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 11385872940592920907184856380395939420381621922413112852793178955952660510798774272 (Row.cons 2 1 0 (Row.cons 15 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 17803531617768963574425451991291975488861494719985864362970536687495763271352320 (Row.cons 2 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 20587120143501321783464466434537306124119139311542890472554318938322636197217697792 (Row.cons 2 1 0 (Row.cons 17 0 1 Row.nil)))) (Pf.add (Pf.sq 8337152288930849193091262174186720723835424997403577008347682397919608683102208 (Row.cons 2 1 0 (Row.cons 18 1 0 Row.nil))) (Pf.sq 15062234646553377692837090156865186187281101296758845214100021141297467663092547584 (Row.cons 2 1 0 (Row.cons 19 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 6818436870316436643755944301282386373307850580158594024599192846625724610843246592 (Row.cons 2 1 0 (Row.cons 20 1 0 Row.nil))) (Pf.sq 16874774568424962078758870149553570919067592831003258352708370052134094735042150400 (Row.cons 2 1 0 (Row.cons 21 0 1 Row.nil)))) (Pf.add (Pf.sq 9348184454660876865698192796150042706750680164824151455943317213904312377429458944 (Row.cons 2 1 0 (Row.cons 22 0 1 Row.nil))) (Pf.sq 1351959095980061584424357828356362401395875866609805235169304086082356695919392456704 (Row.cons 3 1 0 Row.nil)))))))
private def cartpoleMainPrf_c10 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 4656022315246792207031963913319431296436249070625224688621917174887836658792660992 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 2962425917995417264268047412685343762717156365110712176176806049247337089947664384 (Row.cons 3 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 4736204100829891650100255767942254489945542367980877419078773161959567705411420160 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 6756581133626916182287100277969438518796124377072843742945601090414827968883851264 (Row.cons 3 1 0 (Row.cons 7 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1912559934699455705369236721643547578870353194045205200758326680928027029723414528 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 1449268135877259360294056608874014527345431320415639763891209442517544811850891264 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 2792106109178277683430287272890839789210737893425785634649627866368594950269960192 (Row.cons 3 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 3298544195320076172223725451305930803019677467566810322258239873306560939058790400 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 3478525634440924036859495914775310087035451060221272195316620483358656666697465856 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1242291507635622315124856010373486933064084856969177487652476504204027580391620608 (Row.cons 3 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 289273476892033408665163298783416317443967232975909690655412780870775998454431744 (Row.cons 3 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 2407632321623432377804880291289945025211753993555575744405369731772427214042169344 (Row.cons 3 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 701588084193111961932680022242291868192428004077137470049274899199971920183296 (Row.cons 3 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 4748542136726147722177962734111351076191545106161102509827162632409920766828609536 (Row.cons 3 1 0 (Row.cons 17 0 1 Row.nil)))) (Pf.add (Pf.sq 4066015155184872705879822347010700924521172339360268855825283614704429258768384 (Row.cons 3 1 0 (Row.cons 18 0 1 Row.nil))) (Pf.sq 3631012848151642621062107562038700295749392233793821327571946428751770012008579072 (Row.cons 3 1 0 (Row.cons 19 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1864141659576165117773194751567001789830093356394464242939578109636321293031702528 (Row.cons 3 1 0 (Row.cons 20 1 0 Row.nil))) (Pf.sq 4032002540468074747149410772769104072693007786956433854320104212018246882944876544 (Row.cons 3 1 0 (Row.cons 21 0 1 Row.nil)))) (Pf.add (Pf.sq 2209845040903384232497460353757027442292438985538005542214595085497462722907865088 (Row.cons 3 1 0 (Row.cons 22 0 1 Row.nil))) (Pf.sq 1924590104015252477734504174114560255825378143493888017086847693076743020042667425792 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 2756779344527496076219916712368731979830991821972906048877842107321241908212137984 (Row.cons 4 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 2625467270759388789963819542948754257551932123483229740368855701550784358878543872 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 8513862365646231695943465438726530171398638891027164785316575720824751802525155328 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 7589102473943801962724443186161313486812138677040310617252304756840137101787791360 (Row.cons 4 1 0 (Row.cons 8 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 72011875365087368695762739396499951789049144235583892826858024074288385293811712 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 6383671218008628743586101074158293973383837166414332570556477184572892436095827968 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 875477553520657086986436567444274488432251806731872121936006607687679018784522240 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 7573998160635200464960163778330492965650124577024836813338465035648978914520334336 (Row.cons 4 1 0 (Row.cons 12 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 747165497005870773366771113401240901690134170671444554040204179939401467529527296 (Row.cons 4 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 4925499840742709318732885327530396322144667302291438756744690339020366008050253824 (Row.cons 4 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 6825743410191314549777187304739330190938860327424497649929249343998905564469919744 (Row.cons 4 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 3119299215754733987418359697973283288553705968745931461764658772999102894406893568 (Row.cons 4 1 0 (Row.cons 16 1 0 Row.nil))))))))
private def cartpoleMainPrf_c11 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 5688487826285344511233123133601218897068746129876545133884688939279263944629288960 (Row.cons 4 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 871276297627740989842131714576327019119559149550179132387083618659896564973043712 (Row.cons 4 1 0 (Row.cons 18 0 1 Row.nil)))) (Pf.add (Pf.sq 818803726738519468872807669046706217265622257639209435513273710120596399192014848 (Row.cons 4 1 0 (Row.cons 19 1 0 Row.nil))) (Pf.sq 4480656329238128178095371978537774301841760837183656862848892624310414877707468800 (Row.cons 4 1 0 (Row.cons 20 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4175404228072166319055922342681849677928743238143397829126236777263960735464030208 (Row.cons 4 1 0 (Row.cons 21 0 1 Row.nil))) (Pf.sq 5434172924586181464919100895890300441238844465935881919536662121578119357003726848 (Row.cons 4 1 0 (Row.cons 22 1 0 Row.nil)))) (Pf.add (Pf.sq 2753692166380450782093849348865559188272058389982635092427846699060651335157150646272 (Row.cons 5 1 0 Row.nil)) (Pf.sq 778928617985330482383250301175347396953080068552455437510685867307199790170767360 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 1279927805860213412257766442009962316045968486877658664887792103192584417204764672 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 3520074019051416516360352898992700147241989682965789093847801527502343685468585984 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 2376841514008370312007503393041855479140229667057855536592789268626851670049947648 (Row.cons 5 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 5496881201123152067867998505971530849613371291981977302822497587059623273194061824 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3845033398658698994907369458285767093855388160588857129500415740741578762664017920 (Row.cons 5 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 2022194586758638420501692264104129456624646086564397280010786909469634392187994112 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 1259893400352612467456234327235708963578913760931895930545995048051503074633580544 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 203780820126399044305790683051427033327273888542859848121185136518701546108616704 (Row.cons 5 1 0 (Row.cons 14 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 885699896191514226118188448555822893432042283122411237708728849794657065214410752 (Row.cons 5 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 2203659157044468280250226587853585942740586811977473986030391815519676192501268480 (Row.cons 5 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.add (Pf.sq 3246836518954023394169186772662545859807796727191197096169476987681683534698774528 (Row.cons 5 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 310277169460939462264247713948547668529187107123440168272684128710580753330601984 (Row.cons 5 1 0 (Row.cons 18 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 5380425826006942273310824588122383047624114314124266563334870832405667927329603584 (Row.cons 5 1 0 (Row.cons 19 0 1 Row.nil))) (Pf.sq 700199280176074344245600753951250099772395884898448750824924801293002942982389760 (Row.cons 5 1 0 (Row.cons 20 0 1 Row.nil)))) (Pf.add (Pf.sq 6119478652463179892217095807600942249230796023208646190058966807852216400675340288 (Row.cons 5 1 0 (Row.cons 21 1 0 Row.nil))) (Pf.sq 2530853612833850472932486079989940553996168444291720997942906302117945981060251648 (Row.cons 5 1 0 (Row.cons 22 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2708873634036602321484472174388218071919624039730409523417365408020624402675805454336 (Row.cons 6 1 0 Row.nil)) (Pf.sq 1115792473293524406986526009976472716468896248474989328480349761339907004025536512 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 856920276066332360999903085515549862231397262148504133210159377414286225837129728 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 4325110904122908150803209498101405084149433387640263117942044565133486110768365568 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3103977992938782978350559306687943453514872650388454684887046061338962224463478784 (Row.cons 6 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 617126062243813773230476399312555883681716816622704382650865220211768473296044032 (Row.cons 6 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 1781792638753740172996666349700289692359974197962713564691564467362178504081801216 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 635972012168377117057409764709109588334805130249301172190111288471985189814272000 (Row.cons 6 1 0 (Row.cons 13 1 0 Row.nil))))))))
private def cartpoleMainPrf_c12 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2839398687065856053664560947754579445259390365164300179064784799483912201298771968 (Row.cons 6 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 1460348246759550629822540232167071787537881221485667401651763266291817322253385728 (Row.cons 6 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 1191157110793956040505812444259867375663410592190148178594715832679163836990750720 (Row.cons 6 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 4800568866863759054545913720391558517954553108126318071577945554442089613372686336 (Row.cons 6 1 0 (Row.cons 17 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 664841797406103602609070047920691998488748789393933552161759370590853931884085248 (Row.cons 6 1 0 (Row.cons 18 1 0 Row.nil))) (Pf.sq 1037844887059556727404575029372005771262046644749248462964020204850611007025840128 (Row.cons 6 1 0 (Row.cons 19 1 0 Row.nil)))) (Pf.add (Pf.sq 5886096693427775982322495969468309150763614167706647245820627139749614413426982912 (Row.cons 6 1 0 (Row.cons 20 1 0 Row.nil))) (Pf.sq 2077435221077029272573408933045947415912640867290804715611978154566904383826558976 (Row.cons 6 1 0 (Row.cons 21 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 3218779022826364736768394398354916014149779319481528005933010791530492992046497792 (Row.cons 6 1 0 (Row.cons 22 0 1 Row.nil))) (Pf.sq 3005118854551381442217598634598829970822759531170507301030433528990411963606876815360 (Row.cons 7 1 0 Row.nil))) (Pf.add (Pf.sq 2836958115879229586489660925424625786973588183438160493023466750869019785923919872 (Row.cons 7 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 651104742463877122515548772329311808474236322768155452455674986906635579898724352 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3212767090792328351556901718640096190117262157970324870245266296090399752727822336 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 2308389268033432868259476903595217999831176431409729894491946466257184945493508096 (Row.cons 7 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 114339291205088985414362401896450724835464952380702220804887930758959251461242880 (Row.cons 7 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 1330216931747290571448680578433232764599402282326912402855320186096742699836112896 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 314873739265578040198985231064832268749033642987899033512929742344058436767973376 (Row.cons 7 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 5520928015175707359368596033277325519441300051916819348790401091612784995036299264 (Row.cons 7 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 2273733251844680333346423801394971697352928159837234094736914354143291452547923968 (Row.cons 7 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 7587780419323632758864163189196262299134476242083759132431440245321450602708860928 (Row.cons 7 1 0 (Row.cons 17 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1100732924249285159815668702037474495096360940146472156133736265935486739374145536 (Row.cons 7 1 0 (Row.cons 18 0 1 Row.nil))) (Pf.sq 3052512960866097267329653609883780949065259405137664131210772609056752472283938816 (Row.cons 7 1 0 (Row.cons 19 0 1 Row.nil)))) (Pf.add (Pf.sq 200123173167075399943585505408535478259937252640470350781345033643099555914317824 (Row.cons 7 1 0 (Row.cons 20 0 1 Row.nil))) (Pf.sq 3191034193435275861610272731596213790000280952568430549130660719611727425086423040 (Row.cons 7 1 0 (Row.cons 21 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 677662945458817380364165098586268201165028264970949006102569311941299691279351808 (Row.cons 7 1 0 (Row.cons 22 1 0 Row.nil))) (Pf.sq 2940702810219630219990404985734993854601386977972229459682329215247578234963785416704 (Row.cons 8 1 0 Row.nil))) (Pf.add (Pf.sq 185579999881914648857432463245277263164375144357388367739362314013961686798565376 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 4189588430406714133568491703029946439947724102510736246259333719088126224001662976 (Row.cons 8 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1156564838719887568362457822937260205980039727103181258493815957096610656711344128 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 4769907840797629525731866977860024567658079125982446906630220282379081851649130496 (Row.cons 8 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2401907053039928159614548260831492011683461033095125947886187992359464354638200832 (Row.cons 8 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 6372418190919097764823957358080836009033793796394704151820428887581656830665818112 (Row.cons 8 1 0 (Row.cons 14 1 0 Row.nil))))))))
private def cartpoleMainPrf_c13 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 3513308382162270560657862343005341579965511930478886453510254514759798562060500992 (Row.cons 8 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 3286486145268576981042513858560231443016713525117467997958997080522129033314435072 (Row.cons 8 1 0 (Row.cons 16 0 1 Row.nil)))) (Pf.add (Pf.sq 2108252404768697531260601062468014609550673418098448607980116373645903818534158336 (Row.cons 8 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 717470754195421373365562393691295413628370574924561567749579847044985000034304000 (Row.cons 8 1 0 (Row.cons 18 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 986454884821834401442997525055154196661044729276410137495442769974484093986930688 (Row.cons 8 1 0 (Row.cons 19 1 0 Row.nil))) (Pf.sq 4006345695371704344436938479270980645800113732603306281233023357421052204886786048 (Row.cons 8 1 0 (Row.cons 20 0 1 Row.nil)))) (Pf.add (Pf.sq 356067323712819711279607124443947175029774705104055138703828591724070663255752704 (Row.cons 8 1 0 (Row.cons 21 1 0 Row.nil))) (Pf.sq 5345707829010163297735513419866531267026999543857435316832214086575628212800323584 (Row.cons 8 1 0 (Row.cons 22 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 120841911627912746150292424113781082184625902955597195311438115208059537129973806530560 (Row.cons 9 1 0 Row.nil)) (Pf.sq 109122034465538449474918880920368211249358362306110857323674347204746200655855616 (Row.cons 9 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 38917349672017388831153349021760477459369999453952559377015473257627424133218304 (Row.cons 9 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 125717109557156689804914447688347283968407372666964001590721979096741543745159168 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 25744711430046166291807216107956747935714018520368847995379334380162066614845440 (Row.cons 9 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 766163972355971388359023194354833102155637729623616428928553208329576748945506304 (Row.cons 9 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 577508079499618175231133848252924194153374232849298486136177580602832484418191360 (Row.cons 9 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 98514380201024714748655468072500880519332626665035615304099764097034864975413248 (Row.cons 9 1 0 (Row.cons 16 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 542517394359400040622139842200669512435231227246519554716432068858278500680859648 (Row.cons 9 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 23770552759074772288606147456784843255791058195577340665224613658070670504886272 (Row.cons 9 1 0 (Row.cons 18 0 1 Row.nil)))) (Pf.add (Pf.sq 163777380908153602048945920256376044103866082992798416747743423521912245222113280 (Row.cons 9 1 0 (Row.cons 19 0 1 Row.nil))) (Pf.sq 71685865725721824020335240170227490619142755304811390477371357669270523480113152 (Row.cons 9 1 0 (Row.cons 20 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 6087514650490728924111544209635196878109934290722462826469662546565493361213440 (Row.cons 9 1 0 (Row.cons 21 1 0 Row.nil))) (Pf.sq 285772169835196164281223532848321214305048576144086327959190281785418152862023680 (Row.cons 9 1 0 (Row.cons 22 1 0 Row.nil)))) (Pf.add (Pf.sq 100931319703799015559506929728249103194492403252776483404800175717717944857425726144512 (Row.cons 10 1 0 Row.nil)) (Pf.sq 111153386549529145202497696583487909655350771420264020312420332996331091504660480 (Row.cons 10 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 269212947424191363056145473124338223644949153263256551870526180783890082174074880 (Row.cons 10 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 636452146322276852588310119104222674865138145527076924996624767218276019300466688 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 112652097552679308211205938883178802624892909221561656944956166289119304050802688 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 302499506595408661767968325920586377668239344437962361047462995044844451110322176 (Row.cons 10 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 61485788982888792453493997659791571682252566141869713997641033977904823829266432 (Row.cons 10 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 389668055810199129832555076592244386301203071127732382163104299602550944973193216 (Row.cons 10 1 0 (Row.cons 17 0 1 Row.nil)))) (Pf.add (Pf.sq 39822613065338814922208108105568867030262123011771174792215997380095648930463744 (Row.cons 10 1 0 (Row.cons 18 1 0 Row.nil))) (Pf.sq 163407565075365289464119886128832029434777024177613585143862889516829957867700224 (Row.cons 10 1 0 (Row.cons 19 1 0 Row.nil))))))))
private def cartpoleMainPrf_c14 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 84165562956737465800165333478379896476125444660280216806247155166727216805445632 (Row.cons 10 1 0 (Row.cons 20 1 0 Row.nil))) (Pf.sq 17322570670517219557946958134116818352736333759419524106952225079996453264293888 (Row.cons 10 1 0 (Row.cons 21 1 0 Row.nil)))) (Pf.add (Pf.sq 309466571050968968357419121574434418449354866279288464200585501240974085355208704 (Row.cons 10 1 0 (Row.cons 22 0 1 Row.nil))) (Pf.sq 72132868110101572996812129486824625619800625894508507977899705793554604892412711010304 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 150806906097975198178783946180909537266272281717114929594931657693083815232143360 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 68838162357699955566191358868791864488518495283762716667462725391068125275881472 (Row.cons 11 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 770349186427388882057355984204079351362409815388161795025186135469547795855179776 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 537324637865759696411189397222138299713083482646825457299108215410138294299656192 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 113485327873185953456157779593759471710281611322869168171147463006000393066905600 (Row.cons 11 1 0 (Row.cons 16 1 0 Row.nil))) (Pf.sq 186490337408666960673769855328763038183175401313225224088496850077011410524569600 (Row.cons 11 1 0 (Row.cons 17 1 0 Row.nil)))) (Pf.add (Pf.sq 29203961660185582353436667060935902162075714612028993829175404002301069024559104 (Row.cons 11 1 0 (Row.cons 18 0 1 Row.nil))) (Pf.sq 127890870273922381136422597586618008547770394536869149272770330850914906027327488 (Row.cons 11 1 0 (Row.cons 19 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 9539976543779324884497715534660403015101413950033068977502444075078741944958976 (Row.cons 11 1 0 (Row.cons 20 1 0 Row.nil))) (Pf.sq 88835900495132173276190026484452972534944419894973139639959007646349221894815744 (Row.cons 11 1 0 (Row.cons 21 0 1 Row.nil)))) (Pf.add (Pf.sq 360686064816984271825760395755537735663310922810836243608871259336649129930522624 (Row.cons 11 1 0 (Row.cons 22 1 0 Row.nil))) (Pf.sq 73507415756814117112756195795370790812222412198566783865773577841391950361339239596032 (Row.cons 12 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 528730367755628637119286499292565099985775110823649060103964915388697709908066304 (Row.cons 12 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 240277640701119483145708806608931476384970726512433117505126812483649423626207232 (Row.cons 12 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 510083418419197772526472957841087178620579642281477462290218580819178265639911424 (Row.cons 12 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 134931121694609899572811248621709912820244346658026127805768243230340313155371008 (Row.cons 12 1 0 (Row.cons 16 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 351548094975939345242455207401628212915163948397764971381915635771123923735805952 (Row.cons 12 1 0 (Row.cons 17 0 1 Row.nil))) (Pf.sq 8145773530112480017340958538023010634683970641130224520775106043532410670284800 (Row.cons 12 1 0 (Row.cons 18 1 0 Row.nil)))) (Pf.add (Pf.sq 130287379228258226959845472317485685392594413834977713812711482583799384468619264 (Row.cons 12 1 0 (Row.cons 19 1 0 Row.nil))) (Pf.sq 104204684972920006362055772855665573459609982178749683353404628970982750677893120 (Row.cons 12 1 0 (Row.cons 20 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 36260708668746711044711114408624000262002552030695997916263348124372809898000384 (Row.cons 12 1 0 (Row.cons 21 1 0 Row.nil))) (Pf.sq 288724512608695150429374465989203045928002930448888114817755380311159693989904384 (Row.cons 12 1 0 (Row.cons 22 0 1 Row.nil)))) (Pf.add (Pf.sq 2138755417548425384445349677533882084972750736130457454582350519262984262108602089301082112 (Row.cons 13 1 0 Row.nil)) (Pf.sq 933079596779645458795469574025034437114144902751873192156098650251461691137064960 (Row.cons 13 1 0 (Row.cons 14 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 776744398731369861733006730008488499418744652437850209173834575571201728261914624 (Row.cons 13 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 252375307760586942900098492359703241309865719993031564220010410414382353064394752 (Row.cons 13 1 0 (Row.cons 16 1 0 Row.nil)))) (Pf.add (Pf.sq 1703802418143615388081526413125316734295614957583299452447199485035400079609954304 (Row.cons 13 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 139236123938025421083324508481962449969850714360516753356676921108818354931499008 (Row.cons 13 1 0 (Row.cons 18 0 1 Row.nil))))))))
private def cartpoleMainPrf_c15 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 590589964127287945012267356096606075632016906355066570726846796065944413176594432 (Row.cons 13 1 0 (Row.cons 19 0 1 Row.nil))) (Pf.sq 101302110126384526532549801169656640760477165719755281434317109884092039921926144 (Row.cons 13 1 0 (Row.cons 20 0 1 Row.nil)))) (Pf.add (Pf.sq 53182837559201442634270399680838418627366611374955402102627429911045804335824896 (Row.cons 13 1 0 (Row.cons 21 0 1 Row.nil))) (Pf.sq 1118457480158105639156154808430251462034502556319904573541333124969586392372871168 (Row.cons 13 1 0 (Row.cons 22 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 56287076541668112549504081911580865364206541335941092134427399402452686388389216256 (Row.cons 14 1 0 Row.nil)) (Pf.sq 788740834656083301341062490521423798131437137020834665720332130151991678397841408 (Row.cons 14 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 391550441159394673481369225952283913349549836572192299091470183841185671883522048 (Row.cons 14 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 1931839190423431285076525410777693066503351225522725556177871811838151893415100416 (Row.cons 14 1 0 (Row.cons 17 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 242208533179289771879042540497124108368371163419629115873907939276488321076822016 (Row.cons 14 1 0 (Row.cons 18 1 0 Row.nil))) (Pf.sq 732780102648829935322009028040362876588697322252511439774824072718747040139444224 (Row.cons 14 1 0 (Row.cons 19 1 0 Row.nil)))) (Pf.add (Pf.sq 458627122677430562276761602229406629368239561387974111803254513331308093140631552 (Row.cons 14 1 0 (Row.cons 20 1 0 Row.nil))) (Pf.sq 359210444110223169650583682923114937142279058553743576196476366658842389976711168 (Row.cons 14 1 0 (Row.cons 21 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 883486763607968326237398371104070747529329786281497748550696928062464277449015296 (Row.cons 14 1 0 (Row.cons 22 0 1 Row.nil))) (Pf.sq 35340874952425135699629989065190039645193461529986644638361737543578713698055749632 (Row.cons 15 1 0 Row.nil))) (Pf.add (Pf.sq 36420389523780888304828283293342908566752744403201639978530916332265283143073792 (Row.cons 15 1 0 (Row.cons 16 0 1 Row.nil))) (Pf.sq 435458279225900878767719591169239422376357763694539167682041862312528581117345792 (Row.cons 15 1 0 (Row.cons 17 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 112589597892099769811401266229688033186499807421631953453183242049710820444602368 (Row.cons 15 1 0 (Row.cons 18 1 0 Row.nil))) (Pf.sq 103851627180334909013273003102212088587418983597578754952934579181472236565430272 (Row.cons 15 1 0 (Row.cons 19 1 0 Row.nil)))) (Pf.add (Pf.sq 473116199002862651823050887350986078775891095042263709460403956808494220983664640 (Row.cons 15 1 0 (Row.cons 20 1 0 Row.nil))) (Pf.sq 504858868709061180033471552776834781491782788421910284918850766331161227449860096 (Row.cons 15 1 0 (Row.cons 21 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 395652253415403919616388115296730077140918448209738299178564501648178217257795584 (Row.cons 15 1 0 (Row.cons 22 1 0 Row.nil))) (Pf.sq 1261717343189031674277932030167635000912779557931795569521106331019995579808144141844480 (Row.cons 16 1 0 Row.nil))) (Pf.add (Pf.sq 94806676490136912160649418997531726455524919544196356901957496092369040598630400 (Row.cons 16 1 0 (Row.cons 17 1 0 Row.nil))) (Pf.sq 6714086000149814724602182242997630315602091157417651258723285296272652715950080 (Row.cons 16 1 0 (Row.cons 18 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2546397129691767219946997873862158132043562993752413417650494255998262338125824 (Row.cons 16 1 0 (Row.cons 19 0 1 Row.nil))) (Pf.sq 72425244196401281141659092415198612912157265156012964924043925396321655062528000 (Row.cons 16 1 0 (Row.cons 20 1 0 Row.nil)))) (Pf.add (Pf.sq 19372888627085801019521707339292120866252355517579140528827463614304028641460224 (Row.cons 16 1 0 (Row.cons 21 0 1 Row.nil))) (Pf.sq 14238197737866998409002694461240838274849506028220040751720783451704503660707840 (Row.cons 16 1 0 (Row.cons 22 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 31387236540186026003500233399546110722278227163344948295249358637164488914940673824653312 (Row.cons 17 1 0 Row.nil)) (Pf.sq 702521981395598736620634435757302492152555557208806911781812292666916266798219264 (Row.cons 17 1 0 (Row.cons 18 0 1 Row.nil)))) (Pf.add (Pf.sq 99978633566737746927281834094686491636149190424016169912620038329591560887336960 (Row.cons 17 1 0 (Row.cons 19 1 0 Row.nil))) (Pf.sq 17269779638637069289261249181537999725164352661607315401080102773414257242406912 (Row.cons 17 1 0 (Row.cons 20 0 1 Row.nil))))))))
private def cartpoleMainPrf_c16 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 75821681538848016996463496222507978982286158693709670709479729515210195540639744 (Row.cons 17 1 0 (Row.cons 21 1 0 Row.nil))) (Pf.sq 145588272908258322734788409403750796682590582818264903357415849940446724147380224 (Row.cons 17 1 0 (Row.cons 22 1 0 Row.nil)))) (Pf.add (Pf.sq 976832599368650893289868592361108522467923881185229656856111991207744017306182746112 (Row.cons 18 1 0 Row.nil)) (Pf.sq 12299353701746979265291130770952845085896833059381847746039148568360668626944 (Row.cons 18 1 0 (Row.cons 19 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 26892025677223102426871013500625944507869238788050168352693617122038917810356224 (Row.cons 18 1 0 (Row.cons 20 0 1 Row.nil))) (Pf.sq 188515880216150874329100244181327134647078201769816565386230318866901220982784 (Row.cons 18 1 0 (Row.cons 21 0 1 Row.nil)))) (Pf.add (Pf.sq 295020689695879121916619949441988861416460971255927826120825893453252618354688 (Row.cons 18 1 0 (Row.cons 22 0 1 Row.nil))) (Pf.sq 47617264591807706799121168779875169651853353299539388473360362838638032850907415183360 (Row.cons 19 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 59384441550842705162138253358586894674904227677474074571115423631657635051208704 (Row.cons 19 1 0 (Row.cons 20 1 0 Row.nil))) (Pf.sq 11673426159668430412575124729281949485017546818718758108147847082563221386690560 (Row.cons 19 1 0 (Row.cons 21 1 0 Row.nil)))) (Pf.add (Pf.sq 749788334238442962102534323520583326897782038509666319090984965014657718812672 (Row.cons 19 1 0 (Row.cons 22 1 0 Row.nil))) (Pf.sq 5766806661154155678266309838695017989330679692206978564091812232696447174786489822216192 (Row.cons 20 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 86536888006353663299842254177663159845934969779864647535853542372444398382219264 (Row.cons 20 1 0 (Row.cons 21 1 0 Row.nil))) (Pf.sq 14401308231580215862669358309694201489767063962340836059322513376266420257554432 (Row.cons 20 1 0 (Row.cons 22 0 1 Row.nil)))) (Pf.add (Pf.sq 36728853572726308341079848809531082457606274055197537290856666685086221392889015414292480 (Row.cons 21 1 0 Row.nil)) (Pf.sq 18710447692823299262546938060651878307893335557612048452906318574851485696262144 (Row.cons 21 1 0 (Row.cons 22 0 1 Row.nil))))))) (Pf.sq 38675989511940385958881666740592160685820779014264637275140096069331316601012684324864 (Row.cons 22 1 0 Row.nil)))
private def cartpoleMainPrf : Prf := ⟨136, 321, 23, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add cartpoleMainPrf_c0 cartpoleMainPrf_c1) (Pf.add cartpoleMainPrf_c2 cartpoleMainPrf_c3)) (Pf.add (Pf.add cartpoleMainPrf_c4 cartpoleMainPrf_c5) (Pf.add cartpoleMainPrf_c6 cartpoleMainPrf_c7))) (Pf.add (Pf.add (Pf.add cartpoleMainPrf_c8 cartpoleMainPrf_c9) (Pf.add cartpoleMainPrf_c10 cartpoleMainPrf_c11)) (Pf.add (Pf.add cartpoleMainPrf_c12 cartpoleMainPrf_c13) (Pf.add cartpoleMainPrf_c14 cartpoleMainPrf_c15)))) cartpoleMainPrf_c16)⟩
private def cartpoleSafe0Prf : Prf := ⟨0, 78, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 1143517350720029 66) (Pf.sq 17179869184 (Row.cons 0 807204 0 (Row.cons 1 411996 0 (Row.cons 2 1204470 0 (Row.cons 3 294584 0 (Row.cons 4 0 42566 Row.nil))))))) (Pf.add (Pf.sq 17179869184 (Row.cons 1 244546 0 (Row.cons 2 729727 0 (Row.cons 3 183004 0 (Row.cons 4 71713 0 Row.nil))))) (Pf.sq 17179869184 (Row.cons 2 499304 0 (Row.cons 3 43883 0 (Row.cons 4 0 2125 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 17179869184 (Row.cons 3 64654 0 (Row.cons 4 0 7597 Row.nil))) (Pf.sq 17179869184 (Row.cons 4 8847 0 Row.nil))) (Pf.add (Pf.sq 14691830014193296640 (Row.cons 0 1 0 Row.nil)) (Pf.sq 4886477015291648 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 4741280448092672 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 2369479753520896 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 5032052403470336 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 845666263113416960 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 4800925446480128 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 1100083314188544 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 1813541350801408 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 15065911576281445120 (Row.cons 2 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 7517003436020224 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 7238411463163904 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 412229690495518720 (Row.cons 3 1 0 Row.nil)) (Pf.sq 1296994224046080 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil))))) (Pf.sq 591435118191083658 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleSafe1Prf : Prf := ⟨0, 78, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 1143517350720029 66) (Pf.sq 17179869184 (Row.cons 0 807204 0 (Row.cons 1 411996 0 (Row.cons 2 1204470 0 (Row.cons 3 294584 0 (Row.cons 4 42566 0 Row.nil))))))) (Pf.add (Pf.sq 17179869184 (Row.cons 1 244546 0 (Row.cons 2 729727 0 (Row.cons 3 183004 0 (Row.cons 4 0 71713 Row.nil))))) (Pf.sq 17179869184 (Row.cons 2 499304 0 (Row.cons 3 43883 0 (Row.cons 4 2125 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 17179869184 (Row.cons 3 64654 0 (Row.cons 4 7597 0 Row.nil))) (Pf.sq 17179869184 (Row.cons 4 8847 0 Row.nil))) (Pf.add (Pf.sq 14691830014193296640 (Row.cons 0 1 0 Row.nil)) (Pf.sq 4886477015291648 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 4741280448092672 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 2369479753520896 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 5032052403470336 (Row.cons 0 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 845666263113416960 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 4800925446480128 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 1100083314188544 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 1813541350801408 (Row.cons 1 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 15065911576281445120 (Row.cons 2 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 7517003436020224 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 7238411463163904 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 412229690495518720 (Row.cons 3 1 0 Row.nil)) (Pf.sq 1296994224046080 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))))) (Pf.sq 591435118191083658 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleSafe2Prf : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 4892429976383055 66) (Pf.sq 17179869184 (Row.cons 0 1669977 0 (Row.cons 1 852015 0 (Row.cons 2 2490869 0 (Row.cons 3 609206 0 Row.nil)))))) (Pf.add (Pf.sq 17179869184 (Row.cons 1 506175 0 (Row.cons 2 1510013 0 (Row.cons 3 378678 0 (Row.cons 4 0 67881 Row.nil))))) (Pf.sq 17179869184 (Row.cons 2 1033604 0 (Row.cons 3 90836 0 (Row.cons 4 99169 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 17179869184 (Row.cons 3 133941 0 (Row.cons 4 124659 0 Row.nil))) (Pf.sq 17179869184 (Row.cons 4 17414 0 Row.nil))) (Pf.add (Pf.sq 43879064137260144384 (Row.cons 0 1 0 Row.nil)) (Pf.sq 3534519394947840 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 16719230009098752 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 3612945382871808 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 2560078750681262848 (Row.cons 1 1 0 Row.nil)) (Pf.sq 21603277140706560 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4561638896597760 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 1257446165184512 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 45003365998112920320 (Row.cons 2 1 0 Row.nil)) (Pf.sq 6520149821957632 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 4855426168389632 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 1243686594761585152 (Row.cons 3 1 0 Row.nil))) (Pf.add (Pf.sq 430957018480640 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 1803065666380614926 (Row.cons 4 1 0 Row.nil)))))⟩
private def cartpoleSafe3Prf : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 4892429976383055 66) (Pf.sq 17179869184 (Row.cons 0 1669977 0 (Row.cons 1 852015 0 (Row.cons 2 2490869 0 (Row.cons 3 609206 0 Row.nil)))))) (Pf.add (Pf.sq 17179869184 (Row.cons 1 506175 0 (Row.cons 2 1510013 0 (Row.cons 3 378678 0 (Row.cons 4 67881 0 Row.nil))))) (Pf.sq 17179869184 (Row.cons 2 1033604 0 (Row.cons 3 90836 0 (Row.cons 4 0 99169 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 17179869184 (Row.cons 3 133941 0 (Row.cons 4 0 124659 Row.nil))) (Pf.sq 17179869184 (Row.cons 4 17414 0 Row.nil))) (Pf.add (Pf.sq 43879064137260144384 (Row.cons 0 1 0 Row.nil)) (Pf.sq 3534519394947840 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 16719230009098752 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 3612945382871808 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil)))) (Pf.add (Pf.sq 2560078750681262848 (Row.cons 1 1 0 Row.nil)) (Pf.sq 21603277140706560 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4561638896597760 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 1257446165184512 (Row.cons 1 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 45003365998112920320 (Row.cons 2 1 0 Row.nil)) (Pf.sq 6520149821957632 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 4855426168389632 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 1243686594761585152 (Row.cons 3 1 0 Row.nil))) (Pf.add (Pf.sq 430957018480640 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 1803065666380614926 (Row.cons 4 1 0 Row.nil)))))⟩
private def cartpoleSafe4Prf : Prf := ⟨0, 78, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 1134731788820478 66) (Pf.sq 17179869184 (Row.cons 0 804166 0 (Row.cons 1 410375 0 (Row.cons 2 1199731 0 (Row.cons 3 293425 0 Row.nil)))))) (Pf.add (Pf.sq 17179869184 (Row.cons 1 243678 0 (Row.cons 2 727049 0 (Row.cons 3 182331 0 Row.nil)))) (Pf.sq 17179869184 (Row.cons 2 497555 0 (Row.cons 3 43728 0 (Row.cons 4 0 69057 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 17179869184 (Row.cons 3 64449 0 (Row.cons 4 46855 0 Row.nil))) (Pf.sq 17179869184 (Row.cons 4 8556 0 Row.nil))) (Pf.add (Pf.sq 12677149519151312384 (Row.cons 0 1 0 Row.nil)) (Pf.sq 2697179482847744 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 11101941685959680 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 3309694818122240 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 717736954134577664 (Row.cons 1 1 0 Row.nil)) (Pf.sq 11615179025765888 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4105448872225280 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 12983837926998571520 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 2789566254281728 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 1421342117199872 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 350009234319799296 (Row.cons 3 1 0 Row.nil)) (Pf.sq 573790450876416 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.sq 521016115941705436 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleSafe5Prf : Prf := ⟨0, 78, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 1134731788820478 66) (Pf.sq 17179869184 (Row.cons 0 804166 0 (Row.cons 1 410375 0 (Row.cons 2 1199731 0 (Row.cons 3 293425 0 Row.nil)))))) (Pf.add (Pf.sq 17179869184 (Row.cons 1 243678 0 (Row.cons 2 727049 0 (Row.cons 3 182331 0 Row.nil)))) (Pf.sq 17179869184 (Row.cons 2 497555 0 (Row.cons 3 43728 0 (Row.cons 4 69057 0 Row.nil)))))) (Pf.add (Pf.add (Pf.sq 17179869184 (Row.cons 3 64449 0 (Row.cons 4 0 46855 Row.nil))) (Pf.sq 17179869184 (Row.cons 4 8556 0 Row.nil))) (Pf.add (Pf.sq 12677149519151312384 (Row.cons 0 1 0 Row.nil)) (Pf.sq 2697179482847744 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 11101941685959680 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 3309694818122240 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 717736954134577664 (Row.cons 1 1 0 Row.nil)) (Pf.sq 11615179025765888 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4105448872225280 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 12983837926998571520 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 2789566254281728 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 1421342117199872 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 350009234319799296 (Row.cons 3 1 0 Row.nil)) (Pf.sq 573790450876416 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.sq 521016115941705436 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleSafe6Prf : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 7248737428692717 66) (Pf.sq 68719476736 (Row.cons 0 1016393 0 (Row.cons 1 518530 0 (Row.cons 2 1515924 0 (Row.cons 3 370758 0 Row.nil)))))) (Pf.add (Pf.sq 68719476736 (Row.cons 1 308094 0 (Row.cons 2 919063 0 (Row.cons 3 230480 0 Row.nil)))) (Pf.sq 68719476736 (Row.cons 2 629134 0 (Row.cons 3 55290 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 68719476736 (Row.cons 3 81536 0 (Row.cons 4 0 105351 Row.nil))) (Pf.sq 68719476736 (Row.cons 4 10590 0 Row.nil))) (Pf.add (Pf.sq 61005158977446717696 (Row.cons 0 1 0 Row.nil)) (Pf.sq 99281919117056 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 14490635669915136 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 8031247310866176 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 3543767578191213312 (Row.cons 1 1 0 Row.nil)) (Pf.sq 20452119496995072 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3788089240096512 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 62536946026576935680 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 4815973285137920 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 1730277565662039552 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.sq 2436517767151616 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 2514746560493145898 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleSafe7Prf : Prf := ⟨0, 80, 5, (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 7248737428692717 66) (Pf.sq 68719476736 (Row.cons 0 1016393 0 (Row.cons 1 518530 0 (Row.cons 2 1515924 0 (Row.cons 3 370758 0 Row.nil)))))) (Pf.add (Pf.sq 68719476736 (Row.cons 1 308094 0 (Row.cons 2 919063 0 (Row.cons 3 230480 0 Row.nil)))) (Pf.sq 68719476736 (Row.cons 2 629134 0 (Row.cons 3 55290 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 68719476736 (Row.cons 3 81536 0 (Row.cons 4 105351 0 Row.nil))) (Pf.sq 68719476736 (Row.cons 4 10590 0 Row.nil))) (Pf.add (Pf.sq 61005158977446717696 (Row.cons 0 1 0 Row.nil)) (Pf.sq 99281919117056 (Row.cons 0 1 0 (Row.cons 1 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 14490635669915136 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 8031247310866176 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil)))) (Pf.add (Pf.sq 3543767578191213312 (Row.cons 1 1 0 Row.nil)) (Pf.sq 20452119496995072 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3788089240096512 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 62536946026576935680 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 4815973285137920 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 1730277565662039552 (Row.cons 3 1 0 Row.nil)))))) (Pf.add (Pf.sq 2436517767151616 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 2514746560493145898 (Row.cons 4 1 0 Row.nil))))⟩
private def cartpoleSafe8Prf_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 579572917020794949999205996822528 66) (Pf.ez 47496654757887752 0 65)) (Pf.add (Pf.ez 9696292487887338 0 62) (Pf.gg 26005119200424024 61 67))) (Pf.add (Pf.add (Pf.ez 49041777999089184 0 59) (Pf.ez 10525439351266534 0 56)) (Pf.add (Pf.gg 25991956825799664 55 67) (Pf.ez 416556382950129728 0 53)))) (Pf.add (Pf.add (Pf.add (Pf.ez 352967733501403200 0 50) (Pf.gg 27348814792933941358293049361989369856 48 67)) (Pf.add (Pf.ez 247157756083913888 0 47) (Pf.ez 257108806180513088 0 44))) (Pf.add (Pf.add (Pf.gg 19558203978504482065558774649523798016 42 67) (Pf.gg 6 40 41)) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 0 1066284 0 (Row.cons 1 548439 0 (Row.cons 2 1603364 0 (Row.cons 3 392144 0 (Row.cons 4 0 3173 (Row.cons 5 0 3052 (Row.cons 6 623 0 (Row.cons 7 0 2835 (Row.cons 8 608 0 (Row.cons 9 0 3320 (Row.cons 10 3218 0 (Row.cons 11 0 8244 (Row.cons 12 8576 0 Row.nil)))))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 1 319897 0 (Row.cons 2 959825 0 (Row.cons 3 240841 0 (Row.cons 4 0 3907 (Row.cons 5 0 4551 (Row.cons 6 929 0 (Row.cons 7 0 2671 (Row.cons 8 573 0 (Row.cons 9 0 9998 (Row.cons 10 7842 0 (Row.cons 11 0 1652 (Row.cons 12 1719 0 Row.nil))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 2 651714 0 (Row.cons 3 57332 0 (Row.cons 4 0 6921 (Row.cons 5 0 6079 (Row.cons 6 1242 0 (Row.cons 7 0 6774 (Row.cons 8 1454 0 (Row.cons 9 0 82620 (Row.cons 10 69908 0 (Row.cons 11 0 13488 (Row.cons 12 14031 0 Row.nil)))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 3 83093 0 (Row.cons 4 0 7042 (Row.cons 5 0 7706 (Row.cons 6 1572 0 (Row.cons 7 0 5330 (Row.cons 8 1144 0 (Row.cons 9 0 88895 (Row.cons 10 75062 0 (Row.cons 11 0 77546 (Row.cons 12 80668 0 Row.nil)))))))))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 4 106378 0 (Row.cons 5 0 64912 (Row.cons 6 0 6809 (Row.cons 7 0 65840 (Row.cons 8 0 7436 (Row.cons 9 34632 0 (Row.cons 10 7399 0 (Row.cons 11 19174 0 (Row.cons 12 6861 0 (Row.cons 13 0 20187 Row.nil))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 5 79981 0 (Row.cons 6 0 5203 (Row.cons 7 0 54725 (Row.cons 8 0 5758 (Row.cons 9 12567 0 (Row.cons 10 19120 0 (Row.cons 11 6657 0 (Row.cons 12 14832 0 (Row.cons 13 0 16384 Row.nil)))))))))))) (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 6 40670 0 (Row.cons 7 0 17507 (Row.cons 8 0 2093 (Row.cons 9 13645 0 (Row.cons 10 0 1580 (Row.cons 11 7636 0 (Row.cons 12 0 672 (Row.cons 13 0 5476 Row.nil))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 7 57691 0 (Row.cons 8 0 14250 (Row.cons 9 37045 0 (Row.cons 10 41766 0 (Row.cons 11 21285 0 (Row.cons 12 31297 0 (Row.cons 13 0 40242 Row.nil))))))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 8 39757 0 (Row.cons 9 28068 0 (Row.cons 10 14162 0 (Row.cons 11 15456 0 (Row.cons 12 11624 0 (Row.cons 13 0 20861 Row.nil))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 9 235774 0 (Row.cons 10 42913 0 (Row.cons 11 0 42948 (Row.cons 12 27465 0 (Row.cons 13 12962 0 Row.nil))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 10 219802 0 (Row.cons 11 33126 0 (Row.cons 12 0 45782 (Row.cons 13 8526 0 Row.nil))))) (Pf.sq 4951760157141521099596496896 (Row.cons 11 183086 0 (Row.cons 12 44479 0 (Row.cons 13 10876 0 Row.nil))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 12 181612 0 (Row.cons 13 7876 0 Row.nil))) (Pf.sq 4951760157141521099596496896 (Row.cons 13 19969982 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 50988404893001628581620667815871643648 (Row.cons 0 1 0 Row.nil)) (Pf.sq 1910915431045126226895557529436160 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.sq 561555183976150961114019792945152 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))) (Pf.sq 852839711651732919139961065701376 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil))))))))
private def cartpoleSafe8Prf_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2457879326182055636836855194845184 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 1402087977088702576639825256906752 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 10441689907072643506551989993472 (Row.cons 0 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 563848224080369382530394749927424 (Row.cons 0 1 0 (Row.cons 7 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2513235179185537364706465889124352 (Row.cons 0 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 168692827258843458930626640478208 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 1068321345181058399475139243671552 (Row.cons 0 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 1530874283517192352059243704090624 (Row.cons 0 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2018015074174362319571582946639872 (Row.cons 0 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 2980722515195404526755351302212943872 (Row.cons 1 1 0 Row.nil))) (Pf.add (Pf.sq 5503283949307391021357606679609344 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 154156167143369730606202831765504 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1903612772561884849542603682611200 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 403911472366640111489757724278784 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 184690483491255587842536761196544 (Row.cons 1 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 94140901540579255434833907679232 (Row.cons 1 1 0 (Row.cons 7 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1654698925820652971876451610525696 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 325524498600152603781698611576832 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 298778465929933342731832022532096 (Row.cons 1 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 734270510291984926490560758284288 (Row.cons 1 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1754567002637078226086169831014400 (Row.cons 1 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 52300586625720136760754422563603480576 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 1683895532592588508963950890582016 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 5976078448488076276684179017564160 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 63152036231649337069336673648640 (Row.cons 2 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 398439068773297076026115765567488 (Row.cons 2 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 540000733192957714963463044857856 (Row.cons 2 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 4437225086219756181185003492737024 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1298157759666892321666131566788608 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 1545903858340210761196112491577344 (Row.cons 2 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 1304196788022083649355574597910528 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 4141413740356798755792738192457728 (Row.cons 2 1 0 (Row.cons 12 0 1 Row.nil))))))))
private def cartpoleSafe8Prf_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1449611858213485383169449931114020864 (Row.cons 3 1 0 Row.nil)) (Pf.sq 1483779799029632296734069176139776 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 319164043746111349411237209309184 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 324264701729528931914194278678528 (Row.cons 3 1 0 (Row.cons 6 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 34167314749256577943018261184512 (Row.cons 3 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 1121506726570311889654588884647936 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 128282099276091905853213074522112 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 341123938612348412872962506489856 (Row.cons 3 1 0 (Row.cons 10 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 625005559051893349094857652568064 (Row.cons 3 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 1310107742620586524641467413037056 (Row.cons 3 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 2090916232177468894048371445919121408 (Row.cons 4 1 0 Row.nil)) (Pf.sq 281792228315473365131754402217984 (Row.cons 4 1 0 (Row.cons 5 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 107467766779731693542079922700288 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 206193220111647477287585121828864 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 90846351001396138851698200281088 (Row.cons 4 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 19077413968285087450462951571456 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 44326847905114802515349317091328 (Row.cons 4 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 269116699411539870232105132752896 (Row.cons 4 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 6866675186208904542027264294912 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 153316397985415776285706736893952 (Row.cons 4 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2903600945378371222660277980008284160 (Row.cons 5 1 0 Row.nil)) (Pf.sq 254718542483359845363243800330240 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil)))) (Pf.add (Pf.sq 464861340032131717787919935602688 (Row.cons 5 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 184032166240164631666503807139840 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 28566704346549435223572190593024 (Row.cons 5 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 218125034922084004437225688268800 (Row.cons 5 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 261438081016600889495396246618112 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 10983004028539893798905030115328 (Row.cons 5 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 149345086339388276363830346383360 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 2865156182251662768083766745797492736 (Row.cons 6 1 0 Row.nil))) (Pf.add (Pf.sq 52424284783657283881428112637952 (Row.cons 6 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 81085072573192408005892636672000 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))))))))
private def cartpoleSafe8Prf_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 164789626269512680673471820201984 (Row.cons 6 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 32280524464405576048269563265024 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 192400640905733802324821886894080 (Row.cons 6 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 204448273368059123160140163842048 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 47957797121915631849592072437760 (Row.cons 6 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 3159351981572576257812811237231165440 (Row.cons 7 1 0 Row.nil))) (Pf.add (Pf.sq 183769722951836131048225192804352 (Row.cons 7 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 122739279015066883495698368561152 (Row.cons 7 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 74563604446237024717724050259968 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 104591078039143208665677207437312 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 1743019575313815427057966907392 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 31740782607277150248413545103360 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3103151673287580568134328645809340416 (Row.cons 8 1 0 Row.nil)) (Pf.sq 38975304196860912574924027068416 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 174896168750238525237748270366720 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 5942112188569825319515796275200 (Row.cons 8 1 0 (Row.cons 11 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 114004374097869240276010148036608 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 56474824592199048140898047098880 (Row.cons 8 1 0 (Row.cons 13 1 0 Row.nil)))) (Pf.add (Pf.sq 124692976769136115094405206417896112128 (Row.cons 9 1 0 Row.nil)) (Pf.sq 343008426085193166569049339985920 (Row.cons 9 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 481340797835098700007377077272576 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 719000526577106005182510945796096 (Row.cons 9 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 382365015814153976268642297315328 (Row.cons 9 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 104172230923096840453837604058059243520 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 322042673579855966233357772128256 (Row.cons 10 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 630656173613544127244609844674560 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 572874084339859717533418322395136 (Row.cons 10 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 74450553677718955533652606380635324416 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 222279561693925740639787149164544 (Row.cons 11 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 279715027756610243874006916661248 (Row.cons 11 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 75874822664846272201240304260858511360 (Row.cons 12 1 0 Row.nil)) (Pf.sq 103754230572586291599845399461888 (Row.cons 12 1 0 (Row.cons 13 0 1 Row.nil))))))))
private def cartpoleSafe8Prf_c4 : Pf := (Pf.sq 2206611121281825602377779107738731826642944 (Row.cons 13 1 0 Row.nil))
private def cartpoleSafe8Prf : Prf := ⟨54, 142, 14, (Pf.add (Pf.add (Pf.add cartpoleSafe8Prf_c0 cartpoleSafe8Prf_c1) (Pf.add cartpoleSafe8Prf_c2 cartpoleSafe8Prf_c3)) cartpoleSafe8Prf_c4)⟩
private def cartpoleSafe9Prf_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 581986062046760729829787800961024 66) (Pf.ez 9893560138185540 0 65)) (Pf.add (Pf.gg 26018792708274500 64 67) (Pf.ez 47081891082190600 0 62))) (Pf.add (Pf.add (Pf.ez 10758244829057934 0 59) (Pf.gg 26009956377991264 58 67)) (Pf.add (Pf.ez 48649300864188208 0 56) (Pf.ez 424302996249222656 0 53)))) (Pf.add (Pf.add (Pf.add (Pf.gg 34324845166733978572892369992854536192 51 67) (Pf.ez 349042117762313792 0 50)) (Pf.add (Pf.ez 253355038074309568 0 47) (Pf.gg 20558249926159738947115905248305086464 45 67))) (Pf.add (Pf.add (Pf.ez 253437126819133728 0 44) (Pf.gg 6 40 41)) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 0 1068501 0 (Row.cons 1 549580 0 (Row.cons 2 1606699 0 (Row.cons 3 392960 0 (Row.cons 4 3169 0 (Row.cons 5 0 634 (Row.cons 6 3019 0 (Row.cons 7 0 621 (Row.cons 8 2807 0 (Row.cons 9 0 3375 (Row.cons 10 3175 0 (Row.cons 11 0 8433 (Row.cons 12 8436 0 Row.nil)))))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 1 320562 0 (Row.cons 2 961820 0 (Row.cons 3 241341 0 (Row.cons 4 3902 0 (Row.cons 5 0 946 (Row.cons 6 4502 0 (Row.cons 7 0 585 (Row.cons 8 2644 0 (Row.cons 9 0 10163 (Row.cons 10 7739 0 (Row.cons 11 0 1690 (Row.cons 12 1690 0 Row.nil))))))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 2 653067 0 (Row.cons 3 57452 0 (Row.cons 4 6909 0 (Row.cons 5 0 1264 (Row.cons 6 6018 0 (Row.cons 7 0 1483 (Row.cons 8 6706 0 (Row.cons 9 0 83982 (Row.cons 10 68987 0 (Row.cons 11 0 13798 (Row.cons 12 13802 0 Row.nil)))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 3 83265 0 (Row.cons 4 7033 0 (Row.cons 5 0 1602 (Row.cons 6 7620 0 (Row.cons 7 0 1167 (Row.cons 8 5276 0 (Row.cons 9 0 90361 (Row.cons 10 74073 0 (Row.cons 11 0 79326 (Row.cons 12 79351 0 Row.nil)))))))))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 4 106148 0 (Row.cons 5 0 6979 (Row.cons 6 0 64736 (Row.cons 7 0 7638 (Row.cons 8 0 65685 (Row.cons 9 4834 0 (Row.cons 10 28469 0 (Row.cons 11 4386 0 (Row.cons 12 19862 0 (Row.cons 13 20231 0 Row.nil))))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 5 41412 0 (Row.cons 6 0 10282 (Row.cons 7 0 1400 (Row.cons 8 0 10557 (Row.cons 9 0 5527 (Row.cons 10 9993 0 (Row.cons 11 0 2918 (Row.cons 12 7006 0 (Row.cons 13 3409 0 Row.nil)))))))))))) (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 6 78890 0 (Row.cons 7 0 6167 (Row.cons 8 0 56556 (Row.cons 9 19090 0 (Row.cons 10 11683 0 (Row.cons 11 12352 0 (Row.cons 12 8075 0 (Row.cons 13 17046 0 Row.nil))))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 7 42674 0 (Row.cons 8 0 19823 (Row.cons 9 0 2135 (Row.cons 10 11687 0 (Row.cons 11 0 320 (Row.cons 12 7747 0 (Row.cons 13 6196 0 Row.nil))))))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 8 53500 0 (Row.cons 9 44352 0 (Row.cons 10 37104 0 (Row.cons 11 27827 0 (Row.cons 12 27094 0 (Row.cons 13 45827 0 Row.nil))))))) (Pf.sq 4951760157141521099596496896 (Row.cons 9 241140 0 (Row.cons 10 44166 0 (Row.cons 11 0 40973 (Row.cons 12 28940 0 (Row.cons 13 0 10051 Row.nil))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 10 217399 0 (Row.cons 11 34078 0 (Row.cons 12 0 45877 (Row.cons 13 0 9835 Row.nil))))) (Pf.sq 4951760157141521099596496896 (Row.cons 11 186953 0 (Row.cons 12 44879 0 (Row.cons 13 0 8768 Row.nil))))) (Pf.add (Pf.sq 4951760157141521099596496896 (Row.cons 12 179479 0 (Row.cons 13 0 9025 Row.nil))) (Pf.sq 4951760157141521099596496896 (Row.cons 13 19922050 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 51202640482420956332044798341117116416 (Row.cons 0 1 0 Row.nil)) (Pf.sq 1054748686892387848629219668000768 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil)))) (Pf.add (Pf.sq 713377125295237134564301679362048 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 2341740689460521124994801614192640 (Row.cons 0 1 0 (Row.cons 3 0 1 Row.nil))))))))
private def cartpoleSafe9Prf_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1078828453646597889513518666874880 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 1893036339893786629717549652115456 (Row.cons 0 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 1012797107541212353832859125940224 (Row.cons 0 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 1883303986047663478753803267735552 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2210169250778542093568216823496704 (Row.cons 0 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 1628511035399097753775455554502656 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 2158171596290823627543759202287616 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 629860003619343584416706389344256 (Row.cons 0 1 0 (Row.cons 11 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2046194995739865808647756661653504 (Row.cons 0 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 2993346960042126618131159657259991040 (Row.cons 1 1 0 Row.nil))) (Pf.add (Pf.sq 3760561510480566268690264982814720 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))) (Pf.sq 247115409708609560759025769906176 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1226826233136706374404374496542720 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 1049341981610303225935642920747008 (Row.cons 1 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 375648222964592181359022622900224 (Row.cons 1 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 1459762174286795739593298438782976 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1138176567624612939564252198338560 (Row.cons 1 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 1402959623820986849952079678537728 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 864730467922812391859085069254656 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 442016004543716473842082699542528 (Row.cons 1 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 301356146759407390795106277654528 (Row.cons 1 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 52531302866815617558869454907359887360 (Row.cons 2 1 0 Row.nil))) (Pf.add (Pf.sq 2819341388151357858626194217369600 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 4646011041052878732953917704896512 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 2145197121522586320442051082059776 (Row.cons 2 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 1065365706529870543037673548808192 (Row.cons 2 1 0 (Row.cons 6 0 1 Row.nil)))) (Pf.add (Pf.sq 4477470587896134837699319890444288 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 3467456037777038984693468968779776 (Row.cons 2 1 0 (Row.cons 8 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 4080828888046480947676731177697280 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 2751236910952510322703530475913216 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 1842708436651902301688582098649088 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 157173152537764642603930822377472 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))))))))
private def cartpoleSafe9Prf_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 1453030571104328295175622640789356544 (Row.cons 3 1 0 Row.nil)) (Pf.sq 858869850724898869910899328548864 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 572698702133402469114330119929856 (Row.cons 3 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 413988116146551525248610984787968 (Row.cons 3 1 0 (Row.cons 6 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1168130457919082395253797038325760 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 728881307362714722001362075254784 (Row.cons 3 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 1202547587738422104957773215170560 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 593148413724985431141556963770368 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 535429870231625420413297972215808 (Row.cons 3 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 21371508476376708340786506235904 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2103906149009176831293508926985732096 (Row.cons 4 1 0 Row.nil)) (Pf.sq 77166227953370770569724187115520 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 177386654677911392913281444216832 (Row.cons 4 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 74848277319337407196821429682176 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 164488329881435790464439625449472 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 110013929559281264192473291292672 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 181726469101236031719397386092544 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 154509784322794009873786058309632 (Row.cons 4 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 250265404363767532189303468720128 (Row.cons 4 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 17133090143709663004603879260160 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2913348249455024391965279119321595904 (Row.cons 5 1 0 Row.nil)) (Pf.sq 36791577967561501770001971937280 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil)))) (Pf.add (Pf.sq 98896553858430459401141236006912 (Row.cons 5 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 97713083180873635858337673248768 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 222373645136911429540679482605568 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 265379682101685540290675058147328 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 79604496286207093197113284100096 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 11785189173996820217039662612480 (Row.cons 5 1 0 (Row.cons 12 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 92305761089275094817578298638336 (Row.cons 5 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 2875260109084587519729374178995863552 (Row.cons 6 1 0 Row.nil))) (Pf.add (Pf.sq 39787392862632122035257852559360 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 169137271687482936198917544476672 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))))))))
private def cartpoleSafe9Prf_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 36855950849604341544296726396928 (Row.cons 6 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 94137912347417457624429002489856 (Row.cons 6 1 0 (Row.cons 10 1 0 Row.nil)))) (Pf.add (Pf.sq 237837992107664399934719342411776 (Row.cons 6 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 31423869957220092898039369302016 (Row.cons 6 1 0 (Row.cons 12 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 166309816637755127651047944749056 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 3165644093017862137685633206702833664 (Row.cons 7 1 0 Row.nil))) (Pf.add (Pf.sq 277283713519453757014105036685312 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 81758511954563654875437760249856 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 21525301403094192219945972006912 (Row.cons 7 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 78668613616507345709289546186752 (Row.cons 7 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 78198196401578901204827878981632 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 57222540375927417826937118130176 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 3117921495313399477434543532771639296 (Row.cons 8 1 0 Row.nil)) (Pf.sq 271301987249626799525792468434944 (Row.cons 8 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 115890994717740159814956413353984 (Row.cons 8 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 128295153911379670169445638078464 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 163442747506770186934381573046272 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 27571400554963989482553294716928 (Row.cons 8 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 125221107356569307174439357570904752128 (Row.cons 9 1 0 Row.nil)) (Pf.sq 263735697729514555285609021177856 (Row.cons 9 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 810310983874795654259070348558336 (Row.cons 9 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 817505891383122284416784058548224 (Row.cons 9 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 219090628152726601051647005163520 (Row.cons 9 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 104618008848684470765783300043886821376 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 126463002653237307362594934226944 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 119089831779253582445295750348800 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 411377378574846148391178172628992 (Row.cons 10 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 74772457360051399205333677363861389312 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 229400192799895247981006911700992 (Row.cons 11 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 206458687991858580726576341581824 (Row.cons 11 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 76208562057748322876105673352207663104 (Row.cons 12 1 0 Row.nil)) (Pf.sq 111335375373169960403327636209664 (Row.cons 12 1 0 (Row.cons 13 0 1 Row.nil))))))))
private def cartpoleSafe9Prf_c4 : Pf := (Pf.sq 2216079285174703308434337910085140017577984 (Row.cons 13 1 0 Row.nil))
private def cartpoleSafe9Prf : Prf := ⟨54, 142, 14, (Pf.add (Pf.add (Pf.add cartpoleSafe9Prf_c0 cartpoleSafe9Prf_c1) (Pf.add cartpoleSafe9Prf_c2 cartpoleSafe9Prf_c3)) cartpoleSafe9Prf_c4)⟩
private def cartpoleSafe10Prf_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 551028424902334664798821117067264 66) (Pf.ez 46424859145600096 0 65)) (Pf.add (Pf.ez 29265090498620084 0 62) (Pf.gg 38488330805727864 61 67))) (Pf.add (Pf.add (Pf.ez 47924498395237512 0 59) (Pf.ez 35447573161785912 0 56)) (Pf.add (Pf.gg 41971877975972712 55 67) (Pf.ez 386979485828124736 0 53)))) (Pf.add (Pf.add (Pf.add (Pf.ez 328519321503185344 0 50) (Pf.gg 27102879851959959786450403427782492160 48 67)) (Pf.add (Pf.ez 230498161507672288 0 47) (Pf.ez 239845140322841760 0 44))) (Pf.add (Pf.add (Pf.gg 19520695791234303004555430552867438592 42 67) (Pf.gg 6 40 41)) (Pf.add (Pf.ez 4277040438580767 0 39) (Pf.ez 248091205101169 0 36))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.gg 18014530130503456 35 67) (Pf.sq 309485009821345068724781056 (Row.cons 0 4159333 0 (Row.cons 1 2138768 0 (Row.cons 2 6252694 0 (Row.cons 3 1529257 0 (Row.cons 4 0 20096 (Row.cons 5 0 12235 (Row.cons 6 7713 0 (Row.cons 7 0 11364 (Row.cons 8 8405 0 (Row.cons 9 0 12651 (Row.cons 10 12284 0 (Row.cons 11 0 31534 (Row.cons 12 32813 0 Row.nil))))))))))))))) (Pf.add (Pf.sq 309485009821345068724781056 (Row.cons 1 1248279 0 (Row.cons 2 3744629 0 (Row.cons 3 939589 0 (Row.cons 4 0 24504 (Row.cons 5 0 18246 (Row.cons 6 11502 0 (Row.cons 7 0 10707 (Row.cons 8 7920 0 (Row.cons 9 0 38089 (Row.cons 10 29934 0 (Row.cons 11 0 6332 (Row.cons 12 6588 0 Row.nil))))))))))))) (Pf.sq 309485009821345068724781056 (Row.cons 2 2543259 0 (Row.cons 3 223729 0 (Row.cons 4 0 43989 (Row.cons 5 0 24368 (Row.cons 6 15372 0 (Row.cons 7 0 27144 (Row.cons 8 20077 0 (Row.cons 9 0 314702 (Row.cons 10 266779 0 (Row.cons 11 0 51576 (Row.cons 12 53667 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.sq 309485009821345068724781056 (Row.cons 3 324444 0 (Row.cons 4 0 44279 (Row.cons 5 0 30871 (Row.cons 6 19453 0 (Row.cons 7 0 21347 (Row.cons 8 15790 0 (Row.cons 9 0 338426 (Row.cons 10 286295 0 (Row.cons 11 0 296345 (Row.cons 12 308363 0 Row.nil))))))))))) (Pf.sq 309485009821345068724781056 (Row.cons 4 730755 0 (Row.cons 5 0 83037 (Row.cons 6 0 147400 (Row.cons 7 0 84894 (Row.cons 8 0 167019 (Row.cons 9 70879 0 (Row.cons 10 10369 0 (Row.cons 11 44837 0 (Row.cons 12 6418 0 (Row.cons 14 0 91674 (Row.cons 15 0 5181 Row.nil))))))))))))) (Pf.add (Pf.sq 309485009821345068724781056 (Row.cons 5 399378 0 (Row.cons 6 0 27443 (Row.cons 7 0 21794 (Row.cons 8 0 31661 (Row.cons 9 0 32752 (Row.cons 10 42307 0 (Row.cons 11 0 17987 (Row.cons 12 29751 0 (Row.cons 14 0 48563 (Row.cons 15 0 1077 Row.nil))))))))))) (Pf.sq 309485009821345068724781056 (Row.cons 6 282494 0 (Row.cons 7 0 42720 (Row.cons 8 0 92955 (Row.cons 9 76126 0 (Row.cons 10 0 26265 (Row.cons 11 45979 0 (Row.cons 12 0 19080 (Row.cons 14 0 10842 (Row.cons 15 0 2808 Row.nil))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 309485009821345068724781056 (Row.cons 7 403047 0 (Row.cons 8 0 44108 (Row.cons 9 0 19260 (Row.cons 10 35960 0 (Row.cons 11 0 6882 (Row.cons 12 21985 0 (Row.cons 14 0 52309 (Row.cons 15 0 1447 Row.nil))))))))) (Pf.sq 309485009821345068724781056 (Row.cons 8 292691 0 (Row.cons 9 99415 0 (Row.cons 10 0 27336 (Row.cons 11 57807 0 (Row.cons 12 0 17303 (Row.cons 14 0 28649 (Row.cons 15 0 4183 Row.nil))))))))) (Pf.add (Pf.sq 309485009821345068724781056 (Row.cons 9 931173 0 (Row.cons 10 202113 0 (Row.cons 11 0 139941 (Row.cons 12 135344 0 (Row.cons 14 5797 0 (Row.cons 15 1003 0 Row.nil))))))) (Pf.sq 309485009821345068724781056 (Row.cons 10 861928 0 (Row.cons 11 151746 0 (Row.cons 12 0 155054 (Row.cons 14 5594 0 (Row.cons 15 0 278 Row.nil)))))))) (Pf.add (Pf.add (Pf.sq 309485009821345068724781056 (Row.cons 11 717854 0 (Row.cons 12 194986 0 (Row.cons 14 3949 0 (Row.cons 15 1054 0 Row.nil))))) (Pf.sq 309485009821345068724781056 (Row.cons 12 712132 0 (Row.cons 14 5550 0 (Row.cons 15 0 580 Row.nil))))) (Pf.add (Pf.sq 309485009821345068724781056 (Row.cons 13 83255740 0 (Row.cons 14 0 98 Row.nil))) (Pf.sq 309485009821345068724781056 (Row.cons 14 39049 0 (Row.cons 15 0 7304 Row.nil))))))))
private def cartpoleSafe10Prf_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 309485009821345068724781056 (Row.cons 15 24464 0 Row.nil)) (Pf.sq 47061590822797408738577410919155892224 (Row.cons 0 1 0 Row.nil))) (Pf.add (Pf.sq 267593491720252865586659814539264 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil))) (Pf.sq 501736065210174579542354726748160 (Row.cons 0 1 0 (Row.cons 2 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 97083834177511099872961766621184 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 216947247682765340654846370381824 (Row.cons 0 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 17326574068030802159112900575232 (Row.cons 0 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 469990262835824122895115571167232 (Row.cons 0 1 0 (Row.cons 6 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 42124830442841713877500160901120 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 527862850169767733775362751987712 (Row.cons 0 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 285669375686130106225467886403584 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 510433724870163941443012688609280 (Row.cons 0 1 0 (Row.cons 10 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 565572432326636287492180053852160 (Row.cons 0 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 256116556557612463599232290390016 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2758541210939152910769812679623180288 (Row.cons 1 1 0 Row.nil)) (Pf.sq 431687466543254463142512524525568 (Row.cons 1 1 0 (Row.cons 2 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 204198154909784565876297538994176 (Row.cons 1 1 0 (Row.cons 3 0 1 Row.nil))) (Pf.sq 153050884440667876632231537541120 (Row.cons 1 1 0 (Row.cons 4 1 0 Row.nil)))) (Pf.add (Pf.sq 57321183812100231705373406396416 (Row.cons 1 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 337836242108823230145448357396480 (Row.cons 1 1 0 (Row.cons 6 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 34148365882088287266535114801152 (Row.cons 1 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 112301328787014463690795554701312 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 34826787130132626616880562438144 (Row.cons 1 1 0 (Row.cons 9 0 1 Row.nil))) (Pf.sq 167755471117571211564968155545600 (Row.cons 1 1 0 (Row.cons 10 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 156236707937010465186426526892032 (Row.cons 1 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 289218588949306303979377104257024 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 48281835699122150991740377069445447680 (Row.cons 2 1 0 Row.nil)) (Pf.sq 426757275017456292952424564391936 (Row.cons 2 1 0 (Row.cons 3 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 459934607235464207162375841775616 (Row.cons 2 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 23244118637261757244491247386624 (Row.cons 2 1 0 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.sq 1133797445033080336948557831471104 (Row.cons 2 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 159849947901897988005292614352896 (Row.cons 2 1 0 (Row.cons 7 0 1 Row.nil))))))))
private def cartpoleSafe10Prf_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 501470740719362100536123984969728 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 447424595150408327323003457110016 (Row.cons 2 1 0 (Row.cons 9 0 1 Row.nil)))) (Pf.add (Pf.sq 461022840618429757859810982756352 (Row.cons 2 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 365808779106041318413042326700032 (Row.cons 2 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 1142825375758897864274728387084288 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1345115530553696549792461559271784448 (Row.cons 3 1 0 Row.nil))) (Pf.add (Pf.sq 84981196780247505495617070694400 (Row.cons 3 1 0 (Row.cons 4 1 0 Row.nil))) (Pf.sq 59056463084560049484616456732672 (Row.cons 3 1 0 (Row.cons 5 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 282880486267584713548151109189632 (Row.cons 3 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 58027740777863221765352013692928 (Row.cons 3 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 50595667820900269263973326520320 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 30563294137637445332753891459072 (Row.cons 3 1 0 (Row.cons 9 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 99078300915391493600192455770112 (Row.cons 3 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 94891035653071889845719943610368 (Row.cons 3 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 147402213012699601933488181215232 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1939550373051844182620324482022113280 (Row.cons 4 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 18625102374935502539397305204736 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 93442423868160761153321238003712 (Row.cons 4 1 0 (Row.cons 6 1 0 Row.nil)))) (Pf.add (Pf.sq 8392491075449448897157638651904 (Row.cons 4 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 59766305737188371506370659221504 (Row.cons 4 1 0 (Row.cons 8 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 24084963675470891182323184697344 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 144179194007665538985525673721856 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 9051806171630975083397209128960 (Row.cons 4 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 19200561119626720726575084470272 (Row.cons 4 1 0 (Row.cons 12 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 4804068166640422118451557957632 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 67851779667249790490415560916992 (Row.cons 4 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 2682643735008115522771933423269314560 (Row.cons 5 1 0 Row.nil)) (Pf.sq 52872419077878591540941595607040 (Row.cons 5 1 0 (Row.cons 6 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 45072468375351231773870938652672 (Row.cons 5 1 0 (Row.cons 7 0 1 Row.nil))) (Pf.sq 5237724306216443943098194591744 (Row.cons 5 1 0 (Row.cons 8 0 1 Row.nil)))) (Pf.add (Pf.sq 13468168657405294700765021995008 (Row.cons 5 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 24674620863036199639289344032768 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))))))))
private def cartpoleSafe10Prf_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 36961794722963241557800601518080 (Row.cons 5 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 18593859390066411728984845844480 (Row.cons 5 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 14149086763639992633308083126272 (Row.cons 5 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 26179646465797400708497954308096 (Row.cons 5 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2642921003079793026506070922977345536 (Row.cons 6 1 0 Row.nil)) (Pf.sq 450919659309699765132005998592 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 14306873034021139837009178656768 (Row.cons 6 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 89807288604987376077763141173248 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 44650021336945095755061612511232 (Row.cons 6 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 75172670945565431812974419378176 (Row.cons 6 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 12071462808081564405610085089280 (Row.cons 6 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 14825311510099631608471729733632 (Row.cons 6 1 0 (Row.cons 14 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 2364774960044897670126052048896 (Row.cons 6 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 2917023156529696180907407791817228288 (Row.cons 7 1 0 Row.nil))) (Pf.add (Pf.sq 5653053189396689025326850768896 (Row.cons 7 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 13344684138486578018343834353664 (Row.cons 7 1 0 (Row.cons 9 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 67783716336080818297170271666176 (Row.cons 7 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 52976096556168742138964397260800 (Row.cons 7 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 17409150772470302805906383962112 (Row.cons 7 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 71135586943887269415117960249344 (Row.cons 7 1 0 (Row.cons 14 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 17548728511899729431901260218368 (Row.cons 7 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 2871887268401842247724120857995378688 (Row.cons 8 1 0 Row.nil))) (Pf.add (Pf.sq 27928855741307643036930416836608 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 24948824581737911370179500048384 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 14186792850210457950343963607040 (Row.cons 8 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 16912736816716865315671835148288 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 5843548004005353564003006152704 (Row.cons 8 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 18631307076254794482300544352256 (Row.cons 8 1 0 (Row.cons 15 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 115064985659040795255764093130059546624 (Row.cons 9 1 0 Row.nil)) (Pf.sq 219445916944001505190543053815808 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 155288126982987565718552317001728 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 41535983168122721673552865525760 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))))))))
private def cartpoleSafe10Prf_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 111142598868535010131131286683648 (Row.cons 9 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 83805755294531852505052186935296 (Row.cons 9 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 96130684068923232640178815378468634624 (Row.cons 10 1 0 Row.nil)) (Pf.sq 139660990897068567818363222360064 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 115459882099059026134222793342976 (Row.cons 10 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 46467659456109603049301440724992 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 36700279889664204974728161525760 (Row.cons 10 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 68705152365936389894822352675372269568 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 29800002110687495322440443101184 (Row.cons 11 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 38824695635806024856244590739456 (Row.cons 11 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 57548118606259472839235587801088 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 70023232604932022048555039989319073792 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 793939688919857431068595453952 (Row.cons 12 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 56647207742669537344177750147072 (Row.cons 12 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 2036188732840528832707915408654967569907712 (Row.cons 13 1 0 Row.nil)) (Pf.sq 388492506180761613222974131798016 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.sq 74329082851341356609979608733843456 (Row.cons 14 1 0 Row.nil)) (Pf.sq 9828976974847812882774991306752 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.sq 72830851003396199528472261943099392 (Row.cons 15 1 0 Row.nil))))
private def cartpoleSafe10Prf : Prf := ⟨54, 142, 16, (Pf.add (Pf.add (Pf.add cartpoleSafe10Prf_c0 cartpoleSafe10Prf_c1) (Pf.add cartpoleSafe10Prf_c2 cartpoleSafe10Prf_c3)) cartpoleSafe10Prf_c4)⟩
private def cartpoleSafe11Prf_c0 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.hh 553463883753946318071454335238144 66) (Pf.ez 32268202907781012 0 65)) (Pf.add (Pf.gg 40065717424563424 64 67) (Pf.ez 46003102189332032 0 62))) (Pf.add (Pf.add (Pf.ez 39239370910386384 0 59) (Pf.gg 44038619598437208 58 67)) (Pf.add (Pf.ez 47509687329207680 0 56) (Pf.ez 393255455346674816 0 53)))) (Pf.add (Pf.add (Pf.add (Pf.gg 33426038138256285759012803960249516032 51 67) (Pf.ez 323874881275556864 0 50)) (Pf.add (Pf.ez 235870751019780608 0 47) (Pf.gg 20191512755060255596038601781295448064 45 67))) (Pf.add (Pf.add (Pf.ez 235751880717049600 0 44) (Pf.gg 6 40 41)) (Pf.add (Pf.ez 2550198633380014 0 39) (Pf.gg 27631190722486804 38 67))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.ez 4463984701976766 0 36) (Pf.sq 77371252455336267181195264 (Row.cons 0 8337175 0 (Row.cons 1 4286904 0 (Row.cons 2 12532776 0 (Row.cons 3 3065212 0 (Row.cons 4 41910 0 (Row.cons 5 0 16970 (Row.cons 6 24194 0 (Row.cons 7 0 18568 (Row.cons 8 22481 0 (Row.cons 9 0 25655 (Row.cons 10 24168 0 (Row.cons 11 0 64396 (Row.cons 12 64363 0 Row.nil))))))))))))))) (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 1 2502224 0 (Row.cons 2 7506069 0 (Row.cons 3 1883391 0 (Row.cons 4 51058 0 (Row.cons 5 0 25308 (Row.cons 6 36080 0 (Row.cons 7 0 17495 (Row.cons 8 21182 0 (Row.cons 9 0 77241 (Row.cons 10 58889 0 (Row.cons 11 0 12933 (Row.cons 12 12926 0 Row.nil))))))))))))) (Pf.sq 77371252455336267181195264 (Row.cons 2 5098115 0 (Row.cons 3 448476 0 (Row.cons 4 91740 0 (Row.cons 5 0 33799 (Row.cons 6 48219 0 (Row.cons 7 0 44349 (Row.cons 8 53697 0 (Row.cons 9 0 638160 (Row.cons 10 524820 0 (Row.cons 11 0 105316 (Row.cons 12 105263 0 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 3 650414 0 (Row.cons 4 92303 0 (Row.cons 5 0 42815 (Row.cons 6 61016 0 (Row.cons 7 0 34876 (Row.cons 8 42227 0 (Row.cons 9 0 686221 (Row.cons 10 563175 0 (Row.cons 11 0 605083 (Row.cons 12 604778 0 Row.nil))))))))))) (Pf.sq 77371252455336267181195264 (Row.cons 4 1963037 0 (Row.cons 5 0 77502 (Row.cons 6 0 277881 (Row.cons 7 0 110653 (Row.cons 8 0 280583 (Row.cons 9 42606 0 (Row.cons 10 58449 0 (Row.cons 11 32620 0 (Row.cons 12 38518 0 (Row.cons 13 107389 0 (Row.cons 14 0 147035 (Row.cons 15 0 208809 Row.nil)))))))))))))) (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 5 669156 0 (Row.cons 6 0 23867 (Row.cons 7 0 18420 (Row.cons 8 0 25712 (Row.cons 9 0 74777 (Row.cons 10 72152 0 (Row.cons 11 0 42379 (Row.cons 12 50595 0 (Row.cons 13 12438 0 (Row.cons 14 0 59025 (Row.cons 15 0 24184 Row.nil)))))))))))) (Pf.sq 77371252455336267181195264 (Row.cons 6 762902 0 (Row.cons 7 0 33872 (Row.cons 8 0 111490 (Row.cons 9 112863 0 (Row.cons 10 0 58217 (Row.cons 11 68259 0 (Row.cons 12 0 42062 (Row.cons 13 39505 0 (Row.cons 14 0 18568 (Row.cons 15 0 76813 Row.nil)))))))))))))) (Pf.add (Pf.add (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 7 737194 0 (Row.cons 8 0 41584 (Row.cons 9 0 63623 (Row.cons 10 68124 0 (Row.cons 11 0 29917 (Row.cons 12 41985 0 (Row.cons 13 18245 0 (Row.cons 14 0 62505 (Row.cons 15 0 35476 Row.nil)))))))))) (Pf.sq 77371252455336267181195264 (Row.cons 8 767216 0 (Row.cons 9 111346 0 (Row.cons 10 0 51036 (Row.cons 11 61725 0 (Row.cons 12 0 30951 (Row.cons 13 46420 0 (Row.cons 14 0 25221 (Row.cons 15 0 90260 Row.nil)))))))))) (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 9 1895089 0 (Row.cons 10 393672 0 (Row.cons 11 0 267069 (Row.cons 12 262701 0 (Row.cons 13 0 6391 (Row.cons 14 0 1271 (Row.cons 15 12427 0 Row.nil)))))))) (Pf.sq 77371252455336267181195264 (Row.cons 10 1711138 0 (Row.cons 11 300273 0 (Row.cons 12 0 300598 (Row.cons 13 0 720 (Row.cons 14 11940 0 (Row.cons 15 1400 0 Row.nil))))))))) (Pf.add (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 11 1468140 0 (Row.cons 12 373728 0 (Row.cons 13 0 6459 (Row.cons 14 0 3967 (Row.cons 15 12559 0 Row.nil)))))) (Pf.sq 77371252455336267181195264 (Row.cons 12 1415308 0 (Row.cons 13 1020 0 (Row.cons 14 14320 0 (Row.cons 15 0 1983 Row.nil)))))) (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 13 166475394 0 (Row.cons 15 185 0 Row.nil))) (Pf.sq 77371252455336267181195264 (Row.cons 14 87101 0 (Row.cons 15 0 44948 Row.nil))))))))
private def cartpoleSafe11Prf_c1 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 77371252455336267181195264 (Row.cons 15 73064 0 Row.nil)) (Pf.sq 47083390992743939897001287520041828352 (Row.cons 0 1 0 Row.nil))) (Pf.add (Pf.sq 69526172488247639276440034213888 (Row.cons 0 1 0 (Row.cons 1 1 0 Row.nil))) (Pf.sq 482880202614941376944620949209088 (Row.cons 0 1 0 (Row.cons 2 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 139479139897611512189595387166720 (Row.cons 0 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 15764417583581270821901875281920 (Row.cons 0 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 267271629108777222578090599776256 (Row.cons 0 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 103874347262927770471408582262784 (Row.cons 0 1 0 (Row.cons 6 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 163470860081139159163753291841536 (Row.cons 0 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 123900435298561446976233228206080 (Row.cons 0 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 122065719881491393799960255266816 (Row.cons 0 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 207140411269709586844868126179328 (Row.cons 0 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 228384148665290151407282320048128 (Row.cons 0 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 124417422662749277013490322636800 (Row.cons 0 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2761171496346831622533052796797714432 (Row.cons 1 1 0 Row.nil)) (Pf.sq 146731456358456019888510745968640 (Row.cons 1 1 0 (Row.cons 2 1 0 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 168482367008725254393968237477888 (Row.cons 1 1 0 (Row.cons 3 1 0 Row.nil))) (Pf.sq 47700622734549489684530455379968 (Row.cons 1 1 0 (Row.cons 4 0 1 Row.nil)))) (Pf.add (Pf.sq 68801379635892875817762095628288 (Row.cons 1 1 0 (Row.cons 5 0 1 Row.nil))) (Pf.sq 92756781332408335535834019135488 (Row.cons 1 1 0 (Row.cons 6 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 106001241989686704855365403541504 (Row.cons 1 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 104361528760682112936121773064192 (Row.cons 1 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 133422981687572703730193481596928 (Row.cons 1 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 119983986745072894417126905872384 (Row.cons 1 1 0 (Row.cons 10 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 122926889994238500611536151642112 (Row.cons 1 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 151844631244843842879150501134336 (Row.cons 1 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 48305354267473295317831998366715740160 (Row.cons 2 1 0 Row.nil)) (Pf.sq 229260993841555199305549464207360 (Row.cons 2 1 0 (Row.cons 3 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 342055118151767753018644203831296 (Row.cons 2 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 69363749851570433754562482405376 (Row.cons 2 1 0 (Row.cons 5 0 1 Row.nil)))) (Pf.add (Pf.sq 416910755611055886692537298059264 (Row.cons 2 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 215495159592293405321455007170560 (Row.cons 2 1 0 (Row.cons 7 1 0 Row.nil))))))))
private def cartpoleSafe11Prf_c2 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 129221796292013188228348037300224 (Row.cons 2 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 309067061205801173564639131205632 (Row.cons 2 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 231717745131966040094062480982016 (Row.cons 2 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 232071244997255347269496735793152 (Row.cons 2 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 548520645119617777937634581020672 (Row.cons 2 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1346544668254546726017186944524484608 (Row.cons 3 1 0 Row.nil))) (Pf.add (Pf.sq 66986118950767922121863736590336 (Row.cons 3 1 0 (Row.cons 4 0 1 Row.nil))) (Pf.sq 29059501468025313259774235639808 (Row.cons 3 1 0 (Row.cons 5 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 92285924734943967945405149216768 (Row.cons 3 1 0 (Row.cons 6 0 1 Row.nil))) (Pf.sq 59689537367916714470502731612160 (Row.cons 3 1 0 (Row.cons 7 1 0 Row.nil)))) (Pf.add (Pf.sq 53923209926478585291729109254144 (Row.cons 3 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 97437023777382630920971005984768 (Row.cons 3 1 0 (Row.cons 9 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 70372509605702795579899676459008 (Row.cons 3 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 110416704294586305695473733730304 (Row.cons 3 1 0 (Row.cons 11 1 0 Row.nil)))) (Pf.add (Pf.sq 89985385541315532730570083663872 (Row.cons 3 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 1941102037464258987633444344387600384 (Row.cons 4 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 12543190425151606717117947183104 (Row.cons 4 1 0 (Row.cons 5 1 0 Row.nil))) (Pf.sq 32387445172046059840210657607680 (Row.cons 4 1 0 (Row.cons 6 0 1 Row.nil)))) (Pf.add (Pf.sq 44770061943751747451323318009856 (Row.cons 4 1 0 (Row.cons 7 1 0 Row.nil))) (Pf.sq 48841349543142271286555353022464 (Row.cons 4 1 0 (Row.cons 8 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 33186454103562088587787646271488 (Row.cons 4 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 47772300212269669225683765690368 (Row.cons 4 1 0 (Row.cons 10 0 1 Row.nil)))) (Pf.add (Pf.sq 49249023868937499731454112825344 (Row.cons 4 1 0 (Row.cons 11 0 1 Row.nil))) (Pf.sq 259767945697660445704012693504 (Row.cons 4 1 0 (Row.cons 12 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 52225368443335263907853365149696 (Row.cons 4 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 299928935259855919237363138560 (Row.cons 4 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 64657471954933983174281100525568 (Row.cons 4 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 2683711001404239038430611589625282560 (Row.cons 5 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 19484479877079787500507584528384 (Row.cons 5 1 0 (Row.cons 6 1 0 Row.nil))) (Pf.sq 425309774746983460695030366208 (Row.cons 5 1 0 (Row.cons 7 0 1 Row.nil)))) (Pf.add (Pf.sq 2007010288691422770680205148160 (Row.cons 5 1 0 (Row.cons 8 1 0 Row.nil))) (Pf.sq 28945281884813395578889779019776 (Row.cons 5 1 0 (Row.cons 9 0 1 Row.nil))))))))
private def cartpoleSafe11Prf_c3 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 14953000363275653004239340306432 (Row.cons 5 1 0 (Row.cons 10 1 0 Row.nil))) (Pf.sq 2727259277798148081869951860736 (Row.cons 5 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 20039154385932093199929573376 (Row.cons 5 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 7740993808156393531478586163200 (Row.cons 5 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 19705271494765326218116787601408 (Row.cons 5 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 19065359802529230941187049783296 (Row.cons 5 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 2645799579148892153370598759458668544 (Row.cons 6 1 0 Row.nil)) (Pf.sq 5234165228603498474807859609600 (Row.cons 6 1 0 (Row.cons 7 0 1 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 23141432124381256168826778681344 (Row.cons 6 1 0 (Row.cons 8 0 1 Row.nil))) (Pf.sq 57001490707662522111600443260928 (Row.cons 6 1 0 (Row.cons 9 1 0 Row.nil)))) (Pf.add (Pf.sq 48976389660490133807032508088320 (Row.cons 6 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 53154437293078292234817052344320 (Row.cons 6 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 17362109050977458355460217241600 (Row.cons 6 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 17258044716425031076101509611520 (Row.cons 6 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 20336311429791048813246616174592 (Row.cons 6 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 35740180017945937235276709494784 (Row.cons 6 1 0 (Row.cons 15 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 2918176247535650558751335442053857280 (Row.cons 7 1 0 Row.nil)) (Pf.sq 18853826798316341586713661931520 (Row.cons 7 1 0 (Row.cons 8 1 0 Row.nil)))) (Pf.add (Pf.sq 29710947799111403278914887352320 (Row.cons 7 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 29809905631001778364639636094976 (Row.cons 7 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 6164245054369095742593007878144 (Row.cons 7 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 4400025755882518178327393468416 (Row.cons 7 1 0 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.sq 2460947426846880650232277762048 (Row.cons 7 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 7004772553556807360864116015104 (Row.cons 7 1 0 (Row.cons 14 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 5636573112623702400417256177664 (Row.cons 7 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 2873875904989023738522493781511503872 (Row.cons 8 1 0 Row.nil))) (Pf.add (Pf.sq 1391135119146946083917890846720 (Row.cons 8 1 0 (Row.cons 9 1 0 Row.nil))) (Pf.sq 23135397166689739939986645450752 (Row.cons 8 1 0 (Row.cons 10 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 24354071764113741484357652054016 (Row.cons 8 1 0 (Row.cons 11 1 0 Row.nil))) (Pf.sq 7902854468292957002421646655488 (Row.cons 8 1 0 (Row.cons 12 0 1 Row.nil)))) (Pf.add (Pf.sq 21621628612401085872586560110592 (Row.cons 8 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 30246323078615268659423361368064 (Row.cons 8 1 0 (Row.cons 14 0 1 Row.nil))))))))
private def cartpoleSafe11Prf_c4 : Pf := (Pf.add (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 21188040113641381431303141851136 (Row.cons 8 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 115117880180252042953570990697968828416 (Row.cons 9 1 0 Row.nil))) (Pf.add (Pf.sq 52121531072799553067948095569920 (Row.cons 9 1 0 (Row.cons 10 0 1 Row.nil))) (Pf.sq 33126037511237490776025665110016 (Row.cons 9 1 0 (Row.cons 11 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.sq 65314799670231038011418330791936 (Row.cons 9 1 0 (Row.cons 12 1 0 Row.nil))) (Pf.sq 27707341845528015303990654795776 (Row.cons 9 1 0 (Row.cons 13 0 1 Row.nil)))) (Pf.add (Pf.sq 35959491343197804909235001098240 (Row.cons 9 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 14260605025052848749234823888896 (Row.cons 9 1 0 (Row.cons 15 1 0 Row.nil)))))) (Pf.add (Pf.add (Pf.add (Pf.sq 96175844005483930765615964735101992960 (Row.cons 10 1 0 Row.nil)) (Pf.sq 18372345494286783996045083803648 (Row.cons 10 1 0 (Row.cons 11 0 1 Row.nil)))) (Pf.add (Pf.sq 35854457357822468901903334899712 (Row.cons 10 1 0 (Row.cons 12 0 1 Row.nil))) (Pf.sq 15304033735665513648440423219200 (Row.cons 10 1 0 (Row.cons 13 0 1 Row.nil))))) (Pf.add (Pf.add (Pf.sq 57717443082090759235328440008704 (Row.cons 10 1 0 (Row.cons 14 0 1 Row.nil))) (Pf.sq 21765152285705734648207677325312 (Row.cons 10 1 0 (Row.cons 15 1 0 Row.nil)))) (Pf.add (Pf.sq 68737331850035662870094284382074306560 (Row.cons 11 1 0 Row.nil)) (Pf.sq 21570021987013376582376702869504 (Row.cons 11 1 0 (Row.cons 12 0 1 Row.nil))))))) (Pf.add (Pf.add (Pf.add (Pf.add (Pf.sq 11221384857354784838090292723712 (Row.cons 11 1 0 (Row.cons 13 1 0 Row.nil))) (Pf.sq 47911809205976995763829803581440 (Row.cons 11 1 0 (Row.cons 14 0 1 Row.nil)))) (Pf.add (Pf.sq 22327641291056029310614966894592 (Row.cons 11 1 0 (Row.cons 15 0 1 Row.nil))) (Pf.sq 70056043647354715501750202645832794112 (Row.cons 12 1 0 Row.nil)))) (Pf.add (Pf.add (Pf.sq 41407856374056684815100806168576 (Row.cons 12 1 0 (Row.cons 13 0 1 Row.nil))) (Pf.sq 3120662704553366657429690908672 (Row.cons 12 1 0 (Row.cons 14 1 0 Row.nil)))) (Pf.add (Pf.sq 43824702187004023793039802630144 (Row.cons 12 1 0 (Row.cons 15 1 0 Row.nil))) (Pf.sq 2037117206170290561472080821888111863660544 (Row.cons 13 1 0 Row.nil))))) (Pf.add (Pf.add (Pf.add (Pf.sq 5613982942107873206847276408897536 (Row.cons 13 1 0 (Row.cons 14 1 0 Row.nil))) (Pf.sq 2952565448145621666609333006237696 (Row.cons 13 1 0 (Row.cons 15 0 1 Row.nil)))) (Pf.add (Pf.sq 69242956725736854764268615693762560 (Row.cons 14 1 0 Row.nil)) (Pf.sq 1353080440040912818602416013312 (Row.cons 14 1 0 (Row.cons 15 0 1 Row.nil))))) (Pf.sq 70031776243192457017612640347750400 (Row.cons 15 1 0 Row.nil)))))
private def cartpoleSafe11Prf : Prf := ⟨54, 142, 16, (Pf.add (Pf.add (Pf.add cartpoleSafe11Prf_c0 cartpoleSafe11Prf_c1) (Pf.add cartpoleSafe11Prf_c2 cartpoleSafe11Prf_c3)) cartpoleSafe11Prf_c4)⟩
def cartpoleCert : Cert := ⟨(Steps.cons cartpoleStep0 (Steps.cons cartpoleStep1 (Steps.cons cartpoleStep2 (Steps.cons cartpoleStep3 (Steps.cons cartpoleStep4 (Steps.cons cartpoleStep5 (Steps.cons cartpoleStep6 (Steps.cons cartpoleStep7 (Steps.cons cartpoleStep8 (Steps.cons cartpoleStep9 (Steps.cons cartpoleStep10 (Steps.cons cartpoleStep11 (Steps.cons cartpoleStep12 Steps.nil))))))))))))), cartpoleMainPrf, (Prfs.cons cartpoleSafe0Prf (Prfs.cons cartpoleSafe1Prf (Prfs.cons cartpoleSafe2Prf (Prfs.cons cartpoleSafe3Prf (Prfs.cons cartpoleSafe4Prf (Prfs.cons cartpoleSafe5Prf (Prfs.cons cartpoleSafe6Prf (Prfs.cons cartpoleSafe7Prf (Prfs.cons cartpoleSafe8Prf (Prfs.cons cartpoleSafe9Prf (Prfs.cons cartpoleSafe10Prf (Prfs.cons cartpoleSafe11Prf Prfs.nil))))))))))))⟩

theorem cartpole_check_ok : check cartpoleSys cartpoleCert = true := by
  decide +kernel

theorem cartpole_lifted_claim : Claim cartpoleSys :=
  safe_of_check cartpoleSys cartpoleCert cartpole_check_ok

end Lifted

namespace Lifted

def ratHalf : Rat := (2 : Rat)⁻¹

def ratRelu (x : Rat) : Rat := if 0 ≤ x then x else 0

@[reducible] def ratSemi : CSemi where
  car := Rat
  zero := 0
  one := 1
  add x y := x + y
  mul x y := x * y
  ofNat n := (n : Rat)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  mul_zero := Rat.mul_zero
  ofNat_zero := rfl
  ofNat_succ n := Rat.natCast_add n 1

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := by decide

private theorem rat_half_add : ratHalf + ratHalf = 1 := by
  unfold ratHalf
  have h1 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = (1 + 1) * (2 : Rat)⁻¹ := by
    rw [Rat.mul_comm (1 + 1), Rat.mul_add, Rat.mul_comm _ 1, Rat.one_mul]
  rw [h1]
  have h2 : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
  rw [h2, Rat.mul_inv_cancel 2 rat_two_ne_zero]

private theorem rat_sq_nonneg (a : Rat) : (0 : Rat) ≤ a * a := by
  rcases @Rat.le_total 0 a with h | h
  · exact Rat.mul_nonneg h h
  · have hn : (0 : Rat) ≤ -a := by
      have h1 := (Rat.add_le_add_right (c := -a)).mpr h
      rw [Rat.add_neg_cancel, Rat.zero_add] at h1
      exact h1
    have hmul := Rat.mul_nonneg hn hn
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
    exact hmul

private theorem rat_relu_nonneg (a : Rat) : (0 : Rat) ≤ ratRelu a := by
  unfold ratRelu
  split
  · assumption
  · exact Rat.le_refl

private theorem rat_le_relu (a : Rat) : a ≤ ratRelu a := by
  unfold ratRelu
  split
  · exact Rat.le_refl
  · next h =>
    rcases @Rat.le_total 0 a with h1 | h2
    · exact False.elim (h h1)
    · exact h2

private theorem rat_relu_or (a : Rat) : ratRelu a = 0 ∨ ratRelu a = a := by
  unfold ratRelu
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

@[reducible] def ratOrdRing : OrdRing where
  toCSemi := ratSemi
  neg x := -x
  half := ratHalf
  le x y := x ≤ y
  relu := ratRelu
  add_neg := Rat.add_neg_cancel
  half_add := rat_half_add
  le_refl _ := Rat.le_refl
  le_trans _ _ _ := Rat.le_trans
  add_le_add _ _ c h := (Rat.add_le_add_right (c := c)).mpr h
  mul_nonneg _ _ := Rat.mul_nonneg
  sq_nonneg := rat_sq_nonneg
  relu_nonneg := rat_relu_nonneg
  le_relu := rat_le_relu
  relu_or := rat_relu_or

end Lifted

namespace CartPoleClosedLoop

open Lifted

/-! ### Part 1: Shipped integer network contract (bit-for-bit identical to `PhysProofOS.CartPoleBytecode`) -/

abbrev In4 := Int × Int × Int × Int

def reluInt (a : Int) : Int := if 0 < a then a else 0

def dot4 (w x : In4) : Int := w.1 * x.1 + w.2.1 * x.2.1 + w.2.2.1 * x.2.2.1 + w.2.2.2 * x.2.2.2

def U_CLAMP : Int := 4194304

def B2 : Int := 0

def layer : List (In4 × Int × Int) := [
  ((602624, 579584, 2448896, 607744), 681472, 1514496),
  ((-602624, -579584, -2449408, -607744), 681472, -1514496),
  ((542208, 432128, 2066944, 463872), 681472, 1513984),
  ((-542208, -432128, -2066944, -463872), 681472, -1513984),
  ((74752, 105984, 1452032, 334336), -116224, 279552),
  ((-85504, -106496, -1451520, -333824), -116736, -279552),
  ((312832, 179712, 839680, 386048), -116736, 277504),
  ((-312832, -179712, -839680, -386048), -116736, -277504)]

def hiddenSum (x : In4) : Int :=
  layer.foldl (fun acc n => acc + n.2.2 * reluInt (dot4 n.1 x / 2 ^ 20 + n.2.1)) 0

def rawNet (x : In4) : Int := hiddenSum x / 2 ^ 20 + B2

def clampU (u : Int) : Int := if u < -U_CLAMP then -U_CLAMP else if U_CLAMP < u then U_CLAMP else u

def cartpoleNet (x : In4) : Int := clampU (rawNet x)

structure Box where
  lo : In4
  hi : In4

def InBox (b : Box) (x : In4) : Prop :=
  b.lo.1 ≤ x.1 ∧ x.1 ≤ b.hi.1 ∧ b.lo.2.1 ≤ x.2.1 ∧ x.2.1 ≤ b.hi.2.1 ∧
  b.lo.2.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ b.hi.2.2.1 ∧ b.lo.2.2.2 ≤ x.2.2.2 ∧ x.2.2.2 ≤ b.hi.2.2.2

def certBox : Box :=
  ⟨(-358590, -1747678, -334374, -1536047), (358590, 1747678, 334374, 1536047)⟩

def xInit : In4 := (114739, -152186, 109600, -406517)

/-! ### Part 2: Idealised 4D nonlinear damped CartPole ZOH dynamics over any `OrdRing` -/

abbrev State4 (R : OrdRing) := R.toCSemi.car × R.toCSemi.car × R.toCSemi.car × R.toCSemi.car

def ofInt (R : OrdRing) : Int → R.toCSemi.car
  | Int.ofNat n => R.toCSemi.ofNat n
  | Int.negSucc n => R.neg (R.toCSemi.ofNat (n + 1))

def subR (R : OrdRing) (a b : R.toCSemi.car) : R.toCSemi.car := R.toCSemi.add a (R.neg b)

def q20 (R : OrdRing) : R.toCSemi.car := rpow R R.half 20

def toPhys (R : OrdRing) (z : Int) : R.toCSemi.car := R.toCSemi.mul (ofInt R z) (q20 R)

def cartpoleStep (R : OrdRing) (s : State4 R) (u : R.toCSemi.car) : State4 R :=
  let add := R.toCSemi.add
  let mul := R.toCSemi.mul
  let sub := subR R
  let c := toPhys R
  let x := s.1
  let xd := s.2.1
  let th := s.2.2.1
  let thd := s.2.2.2
  let th2 := mul th th
  let th3 := mul th2 th
  let sinTh := sub th (mul (c 174763) th3)
  let cosTh := sub R.toCSemi.one (mul (c 524288) th2)
  let thd2 := mul thd thd
  let cent := mul sinTh thd2
  let aTh :=
    sub (sub (sub (mul (c 16541926) sinTh)
                  (mul (c 15345015) (mul cosTh u)))
             (mul (c 76725) (mul cosTh cent)))
        (mul (c 76725) thd)
  let aX :=
    sub (sub (add (mul (c 9532509) u)
                  (mul (c 47663) cent))
             (mul (c 47663) (mul cosTh aTh)))
        (mul (c 95325) xd)
  let h := c 32768
  let xdN := add xd (mul h aX)
  let thdN := add thd (mul h aTh)
  let xN := add x (mul h xdN)
  let thN := add th (mul h thdN)
  (xN, xdN, thN, thdN)

def cartpoleEnergy (R : OrdRing) (s : State4 R) : R.toCSemi.car :=
  let add := R.toCSemi.add
  let mul := R.toCSemi.mul
  let n := R.toCSemi.ofNat
  let x := s.1
  let xd := s.2.1
  let th := s.2.2.1
  let thd := s.2.2.2
  let row0 := add (mul (n 9801984) x) (add (mul (n 4996352) xd) (add (mul (n 14606848) th) (mul (n 3572480) thd)))
  let row1 := add (mul (n 4996352) x) (add (mul (n 3449344) xd) (add (mul (n 10136320) th) (mul (n 2495744) thd)))
  let row2 := add (mul (n 14606848) x) (add (mul (n 10136320) xd) (add (mul (n 33554432) th) (mul (n 7666176) thd)))
  let row3 := add (mul (n 3572480) x) (add (mul (n 2495744) xd) (add (mul (n 7666176) th) (mul (n 1899008) thd)))
  add (mul x row0) (add (mul xd row1) (add (mul th row2) (mul thd row3)))

def idealNet (R : OrdRing) (s : State4 R) : R.toCSemi.car :=
  let add := R.toCSemi.add
  let mul := R.toCSemi.mul
  let c := toPhys R
  layer.foldl (fun acc nr =>
    let pre := add (add (add (add (mul (c nr.1.1) s.1) (mul (c nr.1.2.1) s.2.1))
                             (mul (c nr.1.2.2.1) s.2.2.1))
                        (mul (c nr.1.2.2.2) s.2.2.2))
                   (c nr.2.1)
    add acc (mul (c nr.2.2) (R.relu pre)))
    R.toCSemi.zero

def CARTPOLE_C : Nat := 107374
def CARTPOLE_EPS : Nat := 1073
def CARTPOLE_RN : Nat := 31
def CARTPOLE_M : Nat := 5

def decayRate (R : OrdRing) : R.toCSemi.car :=
  R.toCSemi.mul (R.toCSemi.ofNat CARTPOLE_RN) (rpow R R.half CARTPOLE_M)

def SensorQuantized (R : OrdRing) (s : State4 R) (x : In4) : Prop :=
  let d := q20 R
  R.le (subR R s.1 d) (toPhys R x.1) ∧ R.le (toPhys R x.1) (R.toCSemi.add s.1 d) ∧
  R.le (subR R s.2.1 d) (toPhys R x.2.1) ∧ R.le (toPhys R x.2.1) (R.toCSemi.add s.2.1 d) ∧
  R.le (subR R s.2.2.1 d) (toPhys R x.2.2.1) ∧ R.le (toPhys R x.2.2.1) (R.toCSemi.add s.2.2.1 d) ∧
  R.le (subR R s.2.2.2 d) (toPhys R x.2.2.2) ∧ R.le (toPhys R x.2.2.2) (R.toCSemi.add s.2.2.2 d)

def InSafeBox (R : OrdRing) (s : State4 R) : Prop :=
  let lx := R.toCSemi.mul (R.toCSemi.ofNat 851) (rpow R R.half 12)
  let lxd := R.toCSemi.mul (R.toCSemi.ofNat 1817) (rpow R R.half 11)
  let lth := R.toCSemi.mul (R.toCSemi.ofNat 211) (rpow R R.half 10)
  let lthd := R.toCSemi.mul (R.toCSemi.ofNat 2691) (rpow R R.half 11)
  R.le (R.neg lx) s.1 ∧ R.le s.1 lx ∧
  R.le (R.neg lxd) s.2.1 ∧ R.le s.2.1 lxd ∧
  R.le (R.neg lth) s.2.2.1 ∧ R.le s.2.2.1 lth ∧
  R.le (R.neg lthd) s.2.2.2 ∧ R.le s.2.2.2 lthd

/-! ### Part 2B: Internal `OrdRing` integer homomorphism, rounding & linear-form tools -/

private theorem subR_eq_rsub (R : OrdRing) (a b : R.toCSemi.car) : subR R a b = rsub R a b := rfl

private theorem rpow_add (R : OrdRing) (x : R.toCSemi.car) (a b : Nat) :
    rpow R x (a + b) = R.toCSemi.mul (rpow R x a) (rpow R x b) := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (mul_one R.toCSemi _).symm
  | succ j ih =>
    rw [Nat.add_succ]
    change R.toCSemi.mul (rpow R x (a + j)) x = R.toCSemi.mul (rpow R x a) (R.toCSemi.mul (rpow R x j) x)
    rw [ih, R.toCSemi.mul_assoc]

private theorem mul_pow2_half (R : OrdRing) (k m : Nat) (h : k ≤ m) :
    R.toCSemi.mul (R.toCSemi.ofNat (2 ^ k)) (rpow R R.half m) = rpow R R.half (m - k) := by
  have hm : k + (m - k) = m := Nat.add_sub_of_le h
  conv => lhs; rw [← hm]
  rw [rpow_add R, ← R.toCSemi.mul_assoc, pow_half R k, R.toCSemi.one_mul]

private theorem mul_half_pow2 (R : OrdRing) (k m : Nat) (h : k ≤ m) :
    R.toCSemi.mul (rpow R R.half k) (R.toCSemi.ofNat (2 ^ m)) = R.toCSemi.ofNat (2 ^ (m - k)) := by
  have hm : k + (m - k) = m := Nat.add_sub_of_le h
  conv => lhs; rw [← hm]
  rw [Nat.pow_add, ofNat_mul R.toCSemi, ← R.toCSemi.mul_assoc, R.toCSemi.mul_comm (rpow R R.half k),
      pow_half R k, R.toCSemi.one_mul]

private theorem eq_of_mul_pow2 (R : OrdRing) (k : Nat) {a b : R.toCSemi.car}
    (h : R.toCSemi.mul (R.toCSemi.ofNat (2 ^ k)) a = R.toCSemi.mul (R.toCSemi.ofNat (2 ^ k)) b) : a = b := by
  have g := congrArg (fun u => R.toCSemi.mul (rpow R R.half k) u) h
  rw [← R.toCSemi.mul_assoc, ← R.toCSemi.mul_assoc, R.toCSemi.mul_comm (rpow R R.half k),
      pow_half R k, R.toCSemi.one_mul, R.toCSemi.one_mul] at g
  exact g

private theorem ofInt_zero (R : OrdRing) : ofInt R 0 = R.toCSemi.zero := R.toCSemi.ofNat_zero

private theorem ofInt_one (R : OrdRing) : ofInt R 1 = R.toCSemi.one := ofNat_one R.toCSemi

private theorem ofInt_natCast (R : OrdRing) (n : Nat) : ofInt R (n : Int) = R.toCSemi.ofNat n := rfl

private theorem ofInt_neg (R : OrdRing) (a : Int) : ofInt R (-a) = R.neg (ofInt R a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change ofInt R 0 = R.neg (ofInt R 0)
      rw [ofInt_zero R, neg_zero R]
    | succ k => rfl
  | negSucc k =>
    change R.toCSemi.ofNat (k + 1) = R.neg (R.neg (R.toCSemi.ofNat (k + 1)))
    exact (neg_neg R _).symm

private theorem ofInt_subNat (R : OrdRing) (a b : Nat) :
    ofInt R ((a : Int) - (b : Int)) = rsub R (R.toCSemi.ofNat a) (R.toCSemi.ofNat b) := by
  by_cases h : b ≤ a
  · have h1 : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [h1, ofInt_natCast]
    have ha : (a - b) + b = a := Nat.sub_add_cancel h
    conv => rhs; rw [← ha]
    rw [ofNat_add R.toCSemi, add_rsub_cancel R]
  · have h1 : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
    rw [h1]
    change R.neg (R.toCSemi.ofNat (b - a - 1 + 1)) = rsub R (R.toCSemi.ofNat a) (R.toCSemi.ofNat b)
    have hba : b - a - 1 + 1 = b - a := by omega
    rw [hba]
    have hb : a + (b - a) = b := Nat.add_sub_of_le (by omega)
    conv => rhs; rw [← hb]
    rw [ofNat_add R.toCSemi]
    unfold rsub
    rw [neg_add_dist R, ← R.toCSemi.add_assoc, R.add_neg, R.toCSemi.zero_add]

private theorem ofInt_add (R : OrdRing) (a b : Int) :
    ofInt R (a + b) = R.toCSemi.add (ofInt R a) (ofInt R b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add R.toCSemi m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, ofInt_subNat R m (n + 1)]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, ofInt_subNat R n (m + 1)]
      exact R.toCSemi.add_comm _ _
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h]
      change R.neg (R.toCSemi.ofNat (m + n + 1 + 1)) = R.toCSemi.add (R.neg (R.toCSemi.ofNat (m + 1))) (R.neg (R.toCSemi.ofNat (n + 1)))
      have heq : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [heq, ofNat_add R.toCSemi, neg_add_dist R]

private theorem ofInt_sub (R : OrdRing) (a b : Int) :
    ofInt R (a - b) = subR R (ofInt R a) (ofInt R b) := by
  have h : a - b = a + (-b) := by omega
  rw [h, ofInt_add R, ofInt_neg R]; rfl

private theorem ofInt_mul (R : OrdRing) (a b : Int) :
    ofInt R (a * b) = R.toCSemi.mul (ofInt R a) (ofInt R b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul R.toCSemi m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(((m * (n + 1) : Nat) : Int)) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, ofInt_neg R, ofInt_natCast, ofNat_mul R.toCSemi, ← mul_neg R]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -((((m + 1) * n : Nat) : Int)) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, ofInt_neg R, ofInt_natCast, ofNat_mul R.toCSemi, ← neg_mul R]; rfl
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_add]; rfl
      rw [h, ofInt_natCast, ofNat_mul R.toCSemi, ← neg_mul_neg R]; rfl

private theorem ofInt_mono (R : OrdRing) {a b : Int} (h : a ≤ b) :
    R.le (ofInt R a) (ofInt R b) := by
  have hd : b = a + ((b - a).toNat : Int) := by omega
  rw [hd, ofInt_add R]
  have g := R.add_le_add R.toCSemi.zero (R.toCSemi.ofNat (b - a).toNat) (ofInt R a) (nn_ofNat R _)
  rw [R.toCSemi.zero_add, R.toCSemi.add_comm] at g
  exact g

private theorem ofInt_le_reflect (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero)
    {a b : Int} (h : R.le (ofInt R a) (ofInt R b)) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have h1 : (1 : Int) ≤ a - b := by omega
    have h2 : R.le R.toCSemi.one (ofInt R (a - b)) := by
      rw [← ofInt_one R]; exact ofInt_mono R h1
    have h3 : R.le (ofInt R (a - b)) R.toCSemi.zero := by
      rw [ofInt_sub R]
      have g := R.add_le_add (ofInt R a) (ofInt R b) (R.neg (ofInt R b)) h
      rw [R.add_neg] at g
      exact g
    exact hNontriv (R.le_trans _ _ _ h2 h3)

private theorem toPhys_zero (R : OrdRing) : toPhys R 0 = R.toCSemi.zero := by
  unfold toPhys; rw [ofInt_zero R, zero_mul R.toCSemi]

private theorem toPhys_neg (R : OrdRing) (a : Int) : toPhys R (-a) = R.neg (toPhys R a) := by
  unfold toPhys; rw [ofInt_neg R, neg_mul R]

private theorem toPhys_add (R : OrdRing) (a b : Int) :
    toPhys R (a + b) = R.toCSemi.add (toPhys R a) (toPhys R b) := by
  unfold toPhys; rw [ofInt_add R, add_mul R.toCSemi]

private theorem toPhys_sub (R : OrdRing) (a b : Int) :
    toPhys R (a - b) = subR R (toPhys R a) (toPhys R b) := by
  unfold toPhys; rw [ofInt_sub R]; exact rsub_mul R _ _ _

private theorem toPhys_mul_pow20 (R : OrdRing) (a : Int) :
    R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 20)) (toPhys R a) = ofInt R a := by
  unfold toPhys q20
  rw [mul_left_comm R.toCSemi, pow_half R 20, mul_one R.toCSemi]

private theorem toPhys_mul_q20 (R : OrdRing) (a b : Int) :
    toPhys R (a * b) = R.toCSemi.mul (ofInt R a) (toPhys R b) := by
  unfold toPhys; rw [ofInt_mul R, R.toCSemi.mul_assoc]

private theorem toPhys_pow20_mul (R : OrdRing) (k : Nat) :
    toPhys R ((k * 2 ^ 20 : Nat) : Int) = R.toCSemi.ofNat k := by
  unfold toPhys q20
  rw [ofInt_natCast, ofNat_mul R.toCSemi, R.toCSemi.mul_assoc, pow_half R 20, mul_one R.toCSemi]

private theorem toPhys_mono (R : OrdRing) {a b : Int} (h : a ≤ b) :
    R.le (toPhys R a) (toPhys R b) := by
  apply le_of_sub R
  rw [← subR_eq_rsub, ← toPhys_sub R]
  unfold toPhys q20
  have h0 : R.le R.toCSemi.zero (ofInt R (b - a)) := by
    rw [← ofInt_zero R]; exact ofInt_mono R (by omega)
  exact R.mul_nonneg _ _ h0 (nn_rpow R (nn_half R) 20)

private theorem toPhys_le_reflect (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero)
    {a b : Int} (h : R.le (toPhys R a) (toPhys R b)) : a ≤ b := by
  apply ofInt_le_reflect R hNontriv
  rw [← toPhys_mul_pow20 R a, ← toPhys_mul_pow20 R b]
  apply le_of_sub R
  rw [← mul_rsub R]
  exact R.mul_nonneg _ _ (nn_ofNat R (2 ^ 20)) (sub_nonneg R h)

private theorem relu_toPhys (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero) (v : Int) :
    R.relu (toPhys R v) = toPhys R (reluInt v) := by
  unfold reluInt
  by_cases hv : 0 < v
  · simp only [hv, ite_true]
    cases R.relu_or (toPhys R v) with
    | inr h => exact h
    | inl h0 =>
      exfalso
      have hle : R.le (toPhys R v) (toPhys R 0) := by
        rw [toPhys_zero R, ← h0]; exact R.le_relu _
      have hv0 : v ≤ 0 := toPhys_le_reflect R hNontriv hle
      omega
  · simp only [hv, ite_false]
    by_cases hv0 : v = 0
    · subst hv0; rw [toPhys_zero R]
      cases R.relu_or R.toCSemi.zero with | inl h => exact h | inr h => exact h
    · cases R.relu_or (toPhys R v) with
      | inl h0 => rw [h0, toPhys_zero R]
      | inr hid =>
        exfalso
        have hle : R.le (toPhys R 0) (toPhys R v) := by
          rw [toPhys_zero R, ← hid]; exact R.relu_nonneg _
        have hv1 : 0 ≤ v := toPhys_le_reflect R hNontriv hle
        omega

private theorem le_add_le (R : OrdRing) {a b c d : R.toCSemi.car} (h1 : R.le a b) (h2 : R.le c d) :
    R.le (R.toCSemi.add a c) (R.toCSemi.add b d) := by
  have g1 := R.add_le_add a b c h1
  have g2 := R.add_le_add c d b h2
  rw [R.toCSemi.add_comm c b, R.toCSemi.add_comm d b] at g2
  exact R.le_trans _ _ _ g1 g2

private theorem neg_le_neg (R : OrdRing) {a b : R.toCSemi.car} (h : R.le a b) :
    R.le (R.neg b) (R.neg a) := by
  apply le_of_sub R
  unfold rsub
  rw [neg_neg R, R.toCSemi.add_comm]
  exact sub_nonneg R h

private theorem abs_bound_iff (R : OrdRing) (a b δ : R.toCSemi.car) :
    (R.le (R.neg δ) (subR R a b) ∧ R.le (subR R a b) δ) ↔
    (R.le (subR R b δ) a ∧ R.le a (R.toCSemi.add b δ)) := by
  constructor
  · intro ⟨h1, h2⟩
    constructor
    · have g := R.add_le_add _ _ b h1
      rw [subR_eq_rsub, rsub_add_cancel R, R.toCSemi.add_comm (R.neg δ) b] at g
      exact g
    · have g := R.add_le_add _ _ b h2
      rw [subR_eq_rsub, rsub_add_cancel R, R.toCSemi.add_comm δ b] at g
      exact g
  · intro ⟨h1, h2⟩
    constructor
    · have g := R.add_le_add _ _ (R.neg b) h1
      unfold subR at g ⊢
      rw [R.toCSemi.add_assoc, R.toCSemi.add_comm (R.neg δ) (R.neg b), ← R.toCSemi.add_assoc,
          R.add_neg, R.toCSemi.zero_add] at g
      exact g
    · have g := R.add_le_add _ _ (R.neg b) h2
      unfold subR at g ⊢
      rw [R.toCSemi.add_comm b δ, R.toCSemi.add_assoc, R.add_neg, add_zero R.toCSemi] at g
      exact g

private theorem abs_bound_add (R : OrdRing) {a1 b1 δ1 a2 b2 δ2 : R.toCSemi.car}
    (h1 : R.le (R.neg δ1) (subR R a1 b1) ∧ R.le (subR R a1 b1) δ1)
    (h2 : R.le (R.neg δ2) (subR R a2 b2) ∧ R.le (subR R a2 b2) δ2) :
    R.le (R.neg (R.toCSemi.add δ1 δ2)) (subR R (R.toCSemi.add a1 a2) (R.toCSemi.add b1 b2)) ∧
    R.le (subR R (R.toCSemi.add a1 a2) (R.toCSemi.add b1 b2)) (R.toCSemi.add δ1 δ2) := by
  have heq : subR R (R.toCSemi.add a1 a2) (R.toCSemi.add b1 b2) =
      R.toCSemi.add (subR R a1 b1) (subR R a2 b2) := (rsub_add_rsub R a1 b1 a2 b2).symm
  rw [heq, neg_add_dist R]
  exact ⟨le_add_le R h1.1 h2.1, le_add_le R h1.2 h2.2⟩

private theorem abs_bound_scale_int (R : OrdRing) (w : Int) {a b δ : R.toCSemi.car}
    (h : R.le (R.neg δ) (subR R a b) ∧ R.le (subR R a b) δ) :
    R.le (R.neg (R.toCSemi.mul (toPhys R (w.natAbs : Int)) δ))
         (subR R (R.toCSemi.mul (toPhys R w) a) (R.toCSemi.mul (toPhys R w) b)) ∧
    R.le (subR R (R.toCSemi.mul (toPhys R w) a) (R.toCSemi.mul (toPhys R w) b))
         (R.toCSemi.mul (toPhys R (w.natAbs : Int)) δ) := by
  rw [subR_eq_rsub, ← mul_rsub R]
  have hnn : R.le R.toCSemi.zero (toPhys R (w.natAbs : Int)) := by
    rw [← toPhys_zero R]; exact toPhys_mono R (by omega)
  by_cases hw : 0 ≤ w
  · have hwa : (w.natAbs : Int) = w := by omega
    rw [hwa]
    constructor
    · apply le_of_sub R
      rw [← subR_eq_rsub]
      unfold subR
      rw [neg_neg R, ← R.toCSemi.mul_add]
      have g := sub_nonneg R h.1
      unfold rsub at g; rw [neg_neg R] at g
      exact R.mul_nonneg _ _ (by rw [← hwa]; exact hnn) g
    · apply le_of_sub R
      rw [← mul_rsub R]
      exact R.mul_nonneg _ _ (by rw [← hwa]; exact hnn) (sub_nonneg R h.2)
  · have hwa : w = -((w.natAbs : Int)) := by omega
    have hna : R.toCSemi.mul (toPhys R w) (rsub R a b) =
        R.neg (R.toCSemi.mul (toPhys R (w.natAbs : Int)) (rsub R a b)) := by
      conv => lhs; rw [hwa]
      rw [toPhys_neg R, neg_mul R]
    rw [hna]
    constructor
    · exact neg_le_neg R (le_of_sub R (by rw [← mul_rsub R]; exact R.mul_nonneg _ _ hnn (sub_nonneg R h.2)))
    · apply le_of_sub R
      unfold rsub
      rw [neg_neg R, ← R.toCSemi.mul_add, R.toCSemi.add_comm]
      have g := sub_nonneg R h.1
      unfold rsub at g; rw [neg_neg R] at g
      exact R.mul_nonneg _ _ hnn g

private theorem relu_lipschitz (R : OrdRing) {a b δ : R.toCSemi.car}
    (hδ : R.le R.toCSemi.zero δ)
    (h : R.le (R.neg δ) (subR R a b) ∧ R.le (subR R a b) δ) :
    R.le (R.neg δ) (subR R (R.relu a) (R.relu b)) ∧
    R.le (subR R (R.relu a) (R.relu b)) δ := by
  have hba := (abs_bound_iff R a b δ).mp h
  have hle1 : R.le (R.relu a) (R.toCSemi.add (R.relu b) δ) := by
    cases R.relu_or a with
    | inl h0 => rw [h0]; exact nn_add R (R.relu_nonneg b) hδ
    | inr hid =>
      rw [hid]
      exact R.le_trans _ _ _ hba.2 (R.add_le_add _ _ δ (R.le_relu b))
  have hle2 : R.le (R.relu b) (R.toCSemi.add (R.relu a) δ) := by
    cases R.relu_or b with
    | inl h0 => rw [h0]; exact nn_add R (R.relu_nonneg a) hδ
    | inr hid =>
      rw [hid]
      have hb_le : R.le b (R.toCSemi.add a δ) := by
        have g := R.add_le_add _ _ δ hba.1
        rw [subR_eq_rsub, rsub_add_cancel R] at g
        exact g
      exact R.le_trans _ _ _ hb_le (R.add_le_add _ _ δ (R.le_relu a))
  apply (abs_bound_iff R (R.relu a) (R.relu b) δ).mpr
  refine ⟨?_, hle1⟩
  have g := R.add_le_add _ _ (R.neg δ) hle2
  rw [R.toCSemi.add_assoc, R.add_neg, add_zero R.toCSemi] at g
  exact g

private theorem ediv_q20_bound (R : OrdRing) (a : Int) :
    R.le (R.neg (q20 R)) (subR R (toPhys R (a / 2 ^ 20)) (R.toCSemi.mul (toPhys R a) (q20 R))) ∧
    R.le (subR R (toPhys R (a / 2 ^ 20)) (R.toCSemi.mul (toPhys R a) (q20 R))) (q20 R) := by
  have hrem : a = (a / 2 ^ 20) * 2 ^ 20 + a % 2 ^ 20 := by omega
  have h0 : 0 ≤ a % 2 ^ 20 := by omega
  have hlt : a % 2 ^ 20 ≤ 2 ^ 20 := by omega
  have heq : subR R (toPhys R (a / 2 ^ 20)) (R.toCSemi.mul (toPhys R a) (q20 R))
      = R.neg (R.toCSemi.mul (toPhys R (a % 2 ^ 20)) (q20 R)) := by
    have h1 : R.toCSemi.mul (toPhys R a) (q20 R)
        = R.toCSemi.add (toPhys R (a / 2 ^ 20)) (R.toCSemi.mul (toPhys R (a % 2 ^ 20)) (q20 R)) := by
      conv => lhs; rw [hrem, toPhys_add R, add_mul R.toCSemi]
      have hmul : R.toCSemi.mul (toPhys R ((a / 2 ^ 20) * 2 ^ 20)) (q20 R) = toPhys R (a / 2 ^ 20) := by
        unfold toPhys q20
        rw [ofInt_mul R, R.toCSemi.mul_assoc, R.toCSemi.mul_assoc]
        have h20 : R.toCSemi.mul (ofInt R (2 ^ 20)) (R.toCSemi.mul (rpow R R.half 20) (rpow R R.half 20))
            = rpow R R.half 20 := by
          rw [← R.toCSemi.mul_assoc]; exact by
            change R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 20)) (rpow R R.half 20)) _ = _
            rw [pow_half R 20, R.toCSemi.one_mul]
        rw [h20]
      rw [hmul]
    rw [h1]
    unfold subR
    rw [neg_add_dist R, ← R.toCSemi.add_assoc, R.add_neg, R.toCSemi.zero_add]
  rw [heq]
  have hnn : R.le R.toCSemi.zero (R.toCSemi.mul (toPhys R (a % 2 ^ 20)) (q20 R)) := by
    have h1 : R.le R.toCSemi.zero (toPhys R (a % 2 ^ 20)) := by
      rw [← toPhys_zero R]; exact toPhys_mono R h0
    exact R.mul_nonneg _ _ h1 (nn_rpow R (nn_half R) 20)
  have hup : R.le (R.toCSemi.mul (toPhys R (a % 2 ^ 20)) (q20 R)) (q20 R) := by
    have h1 : R.le (toPhys R (a % 2 ^ 20)) R.toCSemi.one := by
      have h2 := toPhys_mono R hlt
      have h3 : toPhys R (2 ^ 20) = R.toCSemi.one := by
        unfold toPhys q20; exact pow_half R 20
      rw [h3] at h2; exact h2
    have g := R.mul_nonneg _ _ (sub_nonneg R h1) (nn_rpow R (nn_half R) 20)
    rw [rsub_mul R, R.toCSemi.one_mul] at g
    exact le_of_sub R g
  constructor
  · exact neg_le_neg R hup
  · exact R.le_trans _ R.toCSemi.zero _ (by rw [← neg_zero R]; exact neg_le_neg R hnn) (nn_rpow R (nn_half R) 20)

private theorem clamp_idiom_int (u : Int) :
    U_CLAMP - reluInt (2 * U_CLAMP - reluInt (u + U_CLAMP)) = clampU u := by
  unfold clampU reluInt U_CLAMP
  split <;> split <;> split <;> (try split) <;> omega

private theorem neuron_err (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero)
    (s : State4 R) (x : In4) (hS : SensorQuantized R s x) (w : In4) (b : Int) :
    let preInt := dot4 w x / 2 ^ 20 + b
    let preIdeal := R.toCSemi.add
      (R.toCSemi.add
        (R.toCSemi.add
          (R.toCSemi.add (R.toCSemi.mul (toPhys R w.1) s.1) (R.toCSemi.mul (toPhys R w.2.1) s.2.1))
          (R.toCSemi.mul (toPhys R w.2.2.1) s.2.2.1))
        (R.toCSemi.mul (toPhys R w.2.2.2) s.2.2.2))
      (toPhys R b)
    let wSum : Nat := w.1.natAbs + w.2.1.natAbs + w.2.2.1.natAbs + w.2.2.2.natAbs
    let δ := R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 20 + wSum)) (rpow R R.half 40)
    R.le (R.neg δ) (subR R (toPhys R (reluInt preInt)) (R.relu preIdeal)) ∧
    R.le (subR R (toPhys R (reluInt preInt)) (R.relu preIdeal)) δ := by
  intro preInt preIdeal wSum δ
  rw [← relu_toPhys R hNontriv preInt]
  have hδnn : R.le R.toCSemi.zero δ := R.mul_nonneg _ _ (nn_ofNat R _) (nn_rpow R (nn_half R) 40)
  apply relu_lipschitz R hδnn
  obtain ⟨hx0l, hx0u, hx1l, hx1u, hx2l, hx2u, hx3l, hx3u⟩ := hS
  have h0 := abs_bound_scale_int R w.1 ((abs_bound_iff R _ _ _).mpr ⟨hx0l, hx0u⟩)
  have h1 := abs_bound_scale_int R w.2.1 ((abs_bound_iff R _ _ _).mpr ⟨hx1l, hx1u⟩)
  have h2 := abs_bound_scale_int R w.2.2.1 ((abs_bound_iff R _ _ _).mpr ⟨hx2l, hx2u⟩)
  have h3 := abs_bound_scale_int R w.2.2.2 ((abs_bound_iff R _ _ _).mpr ⟨hx3l, hx3u⟩)
  have hdot := abs_bound_add R (abs_bound_add R (abs_bound_add R h0 h1) h2) h3
  have hediv := ediv_q20_bound R (dot4 w x)
  have hdot_eq : R.toCSemi.mul (toPhys R (dot4 w x)) (q20 R) =
      R.toCSemi.add (R.toCSemi.add (R.toCSemi.add
        (R.toCSemi.mul (toPhys R w.1) (toPhys R x.1))
        (R.toCSemi.mul (toPhys R w.2.1) (toPhys R x.2.1)))
        (R.toCSemi.mul (toPhys R w.2.2.1) (toPhys R x.2.2.1)))
        (R.toCSemi.mul (toPhys R w.2.2.2) (toPhys R x.2.2.2)) := by
    unfold dot4
    rw [toPhys_add R, toPhys_add R, toPhys_add R, add_mul R.toCSemi, add_mul R.toCSemi, add_mul R.toCSemi]
    have hm : ∀ (u v : Int), R.toCSemi.mul (toPhys R (u * v)) (q20 R) = R.toCSemi.mul (toPhys R u) (toPhys R v) := by
      intro u v; unfold toPhys
      rw [ofInt_mul R, R.toCSemi.mul_assoc, R.toCSemi.mul_assoc,
          mul_left_comm R.toCSemi (ofInt R v) (q20 R) (q20 R), ← R.toCSemi.mul_assoc]
    rw [hm, hm, hm, hm]
  have hpre_diff : subR R (toPhys R preInt) preIdeal =
      R.toCSemi.add
        (subR R (toPhys R (dot4 w x / 2 ^ 20)) (R.toCSemi.mul (toPhys R (dot4 w x)) (q20 R)))
        (subR R (R.toCSemi.mul (toPhys R (dot4 w x)) (q20 R))
          (R.toCSemi.add (R.toCSemi.add (R.toCSemi.add
            (R.toCSemi.mul (toPhys R w.1) s.1)
            (R.toCSemi.mul (toPhys R w.2.1) s.2.1))
            (R.toCSemi.mul (toPhys R w.2.2.1) s.2.2.1))
            (R.toCSemi.mul (toPhys R w.2.2.2) s.2.2.2))) := by
    show subR R (toPhys R (dot4 w x / 2 ^ 20 + b)) _ = _
    rw [toPhys_add R]
    let A := toPhys R (dot4 w x / 2 ^ 20)
    let B := R.toCSemi.mul (toPhys R (dot4 w x)) (q20 R)
    let C := R.toCSemi.add (R.toCSemi.add (R.toCSemi.add
      (R.toCSemi.mul (toPhys R w.1) s.1) (R.toCSemi.mul (toPhys R w.2.1) s.2.1))
      (R.toCSemi.mul (toPhys R w.2.2.1) s.2.2.1)) (R.toCSemi.mul (toPhys R w.2.2.2) s.2.2.2)
    let D := toPhys R b
    change subR R (R.toCSemi.add A D) (R.toCSemi.add C D) = R.toCSemi.add (subR R A B) (subR R B C)
    unfold subR
    rw [neg_add_dist R, add_add_add_comm R.toCSemi A D (R.neg C) (R.neg D), R.add_neg, add_zero R.toCSemi]
    rw [← R.toCSemi.add_assoc, R.toCSemi.add_assoc A (R.neg B) B, neg_add R, add_zero R.toCSemi]
  have hcomb : R.le (R.neg (R.toCSemi.add (q20 R) (R.toCSemi.add (R.toCSemi.add (R.toCSemi.add
      (R.toCSemi.mul (toPhys R (w.1.natAbs : Int)) (q20 R))
      (R.toCSemi.mul (toPhys R (w.2.1.natAbs : Int)) (q20 R)))
      (R.toCSemi.mul (toPhys R (w.2.2.1.natAbs : Int)) (q20 R)))
      (R.toCSemi.mul (toPhys R (w.2.2.2.natAbs : Int)) (q20 R))))) (subR R (toPhys R preInt) preIdeal) ∧
    R.le (subR R (toPhys R preInt) preIdeal) (R.toCSemi.add (q20 R) (R.toCSemi.add (R.toCSemi.add (R.toCSemi.add
      (R.toCSemi.mul (toPhys R (w.1.natAbs : Int)) (q20 R))
      (R.toCSemi.mul (toPhys R (w.2.1.natAbs : Int)) (q20 R)))
      (R.toCSemi.mul (toPhys R (w.2.2.1.natAbs : Int)) (q20 R)))
      (R.toCSemi.mul (toPhys R (w.2.2.2.natAbs : Int)) (q20 R)))) := by
    rw [hpre_diff, neg_add_dist R]
    rw [← hdot_eq] at hdot
    exact ⟨le_add_le R hediv.1 hdot.1, le_add_le R hediv.2 hdot.2⟩
  have hδeq : R.toCSemi.add (q20 R) (R.toCSemi.add (R.toCSemi.add (R.toCSemi.add
      (R.toCSemi.mul (toPhys R (w.1.natAbs : Int)) (q20 R))
      (R.toCSemi.mul (toPhys R (w.2.1.natAbs : Int)) (q20 R)))
      (R.toCSemi.mul (toPhys R (w.2.2.1.natAbs : Int)) (q20 R)))
      (R.toCSemi.mul (toPhys R (w.2.2.2.natAbs : Int)) (q20 R))) = δ := by
    have hq40 : R.toCSemi.mul (q20 R) (q20 R) = rpow R R.half 40 := (rpow_add R R.half 20 20).symm
    have hq20 : q20 R = R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 20)) (rpow R R.half 40) := (mul_pow2_half R 20 40 (by decide)).symm
    have hterm : ∀ k : Nat, R.toCSemi.mul (toPhys R (k : Int)) (q20 R) = R.toCSemi.mul (R.toCSemi.ofNat k) (rpow R R.half 40) := by
      intro k; unfold toPhys; rw [ofInt_natCast, R.toCSemi.mul_assoc, hq40]
    rw [hterm, hterm, hterm, hterm, hq20]
    rw [← add_mul R.toCSemi, ← add_mul R.toCSemi, ← add_mul R.toCSemi, ← add_mul R.toCSemi]
    rw [← ofNat_add R.toCSemi, ← ofNat_add R.toCSemi, ← ofNat_add R.toCSemi, ← ofNat_add R.toCSemi]
  rw [hδeq] at hcomb
  exact hcomb

theorem cartpoleNet_rounding_and_clamp (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero)
    (s : State4 R) (x : In4)
    (hS : SensorQuantized R s x) :
    let d := subR R (toPhys R (rawNet x)) (idealNet R s)
    let epsU := rpow R R.half 10
    let u4 := R.toCSemi.ofNat 4
    let u8 := R.toCSemi.ofNat 8
    R.le (R.neg epsU) d ∧ R.le d epsU ∧
    toPhys R (cartpoleNet x) =
      subR R u4 (R.relu (subR R u8 (R.relu (R.toCSemi.add (R.toCSemi.add (idealNet R s) d) u4)))) := by
  intro d epsU u4 u8
  -- Helper for folding neuron errors across the 8 neurons of `layer`
  have hfold : ∀ (l : List (In4 × Int × Int)) (accI : Int) (accR err : R.toCSemi.car),
      (R.le (R.neg err) (subR R (R.toCSemi.mul (toPhys R accI) (q20 R)) accR) ∧
       R.le (subR R (R.toCSemi.mul (toPhys R accI) (q20 R)) accR) err) →
      let accI' := l.foldl (fun acc nr => acc + nr.2.2 * reluInt (dot4 nr.1 x / 2 ^ 20 + nr.2.1)) accI
      let accR' := l.foldl (fun acc nr =>
        let pre := R.toCSemi.add (R.toCSemi.add (R.toCSemi.add (R.toCSemi.add
          (R.toCSemi.mul (toPhys R nr.1.1) s.1) (R.toCSemi.mul (toPhys R nr.1.2.1) s.2.1))
          (R.toCSemi.mul (toPhys R nr.1.2.2.1) s.2.2.1)) (R.toCSemi.mul (toPhys R nr.1.2.2.2) s.2.2.2))
          (toPhys R nr.2.1)
        R.toCSemi.add acc (R.toCSemi.mul (toPhys R nr.2.2) (R.relu pre))) accR
      let err' := l.foldl (fun e nr =>
        let wSum := nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs
        R.toCSemi.add e (R.toCSemi.mul (toPhys R (nr.2.2.natAbs : Int))
          (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 20 + wSum)) (rpow R R.half 40)))) err
      R.le (R.neg err') (subR R (R.toCSemi.mul (toPhys R accI') (q20 R)) accR') ∧
      R.le (subR R (R.toCSemi.mul (toPhys R accI') (q20 R)) accR') err' := by
    intro l
    induction l with
    | nil => intro accI accR err h; exact h
    | cons nr rest ih =>
      intro accI accR err h
      have hne := neuron_err R hNontriv s x hS nr.1 nr.2.1
      have hsc := abs_bound_scale_int R nr.2.2 hne
      have hstep := abs_bound_add R h hsc
      have hmul : R.toCSemi.mul (toPhys R (accI + nr.2.2 * reluInt (dot4 nr.1 x / 2 ^ 20 + nr.2.1))) (q20 R)
          = R.toCSemi.add (R.toCSemi.mul (toPhys R accI) (q20 R))
              (R.toCSemi.mul (toPhys R nr.2.2) (toPhys R (reluInt (dot4 nr.1 x / 2 ^ 20 + nr.2.1)))) := by
        rw [toPhys_add R, add_mul R.toCSemi]
        have hm : R.toCSemi.mul (toPhys R (nr.2.2 * reluInt (dot4 nr.1 x / 2 ^ 20 + nr.2.1))) (q20 R)
            = R.toCSemi.mul (toPhys R nr.2.2) (toPhys R (reluInt (dot4 nr.1 x / 2 ^ 20 + nr.2.1))) := by
          unfold toPhys
          rw [ofInt_mul R, R.toCSemi.mul_assoc, R.toCSemi.mul_assoc,
              mul_left_comm R.toCSemi (ofInt R _) (q20 R) (q20 R), ← R.toCSemi.mul_assoc]
        rw [hm]
      rw [← hmul] at hstep
      exact ih _ _ _ hstep
  have hbase : R.le (R.neg R.toCSemi.zero) (subR R (R.toCSemi.mul (toPhys R 0) (q20 R)) R.toCSemi.zero) ∧
      R.le (subR R (R.toCSemi.mul (toPhys R 0) (q20 R)) R.toCSemi.zero) R.toCSemi.zero := by
    rw [toPhys_zero R, zero_mul R.toCSemi, subR_eq_rsub, rsub_self R, neg_zero R]
    exact ⟨R.le_refl _, R.le_refl _⟩
  have hsum := hfold layer 0 R.toCSemi.zero R.toCSemi.zero hbase
  -- Combine with final floor division `/ 2 ^ 20`
  have hediv := ediv_q20_bound R (hiddenSum x)
  have hraw_eq : rawNet x = hiddenSum x / 2 ^ 20 := by unfold rawNet B2; omega
  have hraw_diff : d = R.toCSemi.add
      (subR R (toPhys R (hiddenSum x / 2 ^ 20)) (R.toCSemi.mul (toPhys R (hiddenSum x)) (q20 R)))
      (subR R (R.toCSemi.mul (toPhys R (hiddenSum x)) (q20 R)) (idealNet R s)) := by
    change subR R (toPhys R (rawNet x)) (idealNet R s) = _
    rw [hraw_eq]
    let A := toPhys R (hiddenSum x / 2 ^ 20)
    let B := R.toCSemi.mul (toPhys R (hiddenSum x)) (q20 R)
    let C := idealNet R s
    change subR R A C = R.toCSemi.add (subR R A B) (subR R B C)
    unfold subR
    rw [← R.toCSemi.add_assoc, R.toCSemi.add_assoc A (R.neg B) B, neg_add R, add_zero R.toCSemi]
  -- Collapse the concrete sum of the 8 error terms + 2^-20 to `N_err * 2^-60 <= 2^-10`
  let layerNatErr : Nat := layer.foldl (fun acc nr =>
    acc + nr.2.2.natAbs * (2 ^ 20 + nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs)) 0
  have herr_fold : ∀ (l : List (In4 × Int × Int)) (a : Nat),
      l.foldl (fun e nr =>
        let wSum := nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs
        R.toCSemi.add e (R.toCSemi.mul (toPhys R (nr.2.2.natAbs : Int))
          (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 20 + wSum)) (rpow R R.half 40))))
        (R.toCSemi.mul (R.toCSemi.ofNat a) (rpow R R.half 60))
      = R.toCSemi.mul (R.toCSemi.ofNat (l.foldl (fun acc nr =>
          acc + nr.2.2.natAbs * (2 ^ 20 + nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs)) a))
          (rpow R R.half 60) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons nr rest ih =>
      intro a
      simp only [List.foldl]
      have hterm : R.toCSemi.add (R.toCSemi.mul (R.toCSemi.ofNat a) (rpow R R.half 60))
          (R.toCSemi.mul (toPhys R (nr.2.2.natAbs : Int))
            (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 20 + (nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs))) (rpow R R.half 40)))
          = R.toCSemi.mul (R.toCSemi.ofNat (a + nr.2.2.natAbs * (2 ^ 20 + nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs))) (rpow R R.half 60) := by
        have h1 : R.toCSemi.mul (toPhys R (nr.2.2.natAbs : Int))
            (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 20 + (nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs))) (rpow R R.half 40))
            = R.toCSemi.mul (R.toCSemi.ofNat (nr.2.2.natAbs * (2 ^ 20 + nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs))) (rpow R R.half 60) := by
          unfold toPhys q20
          have ha2 : 2 ^ 20 + (nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs) =
              2 ^ 20 + nr.1.1.natAbs + nr.1.2.1.natAbs + nr.1.2.2.1.natAbs + nr.1.2.2.2.natAbs := by omega
          rw [ha2, ofInt_natCast, ofNat_mul R.toCSemi]
          rw [R.toCSemi.mul_assoc, mul_left_comm R.toCSemi (rpow R R.half 20), ← R.toCSemi.mul_assoc, ← rpow_add R]
        rw [h1, ← add_mul R.toCSemi, ← ofNat_add R.toCSemi]
      rw [hterm]
      exact ih _
  have hzero60 : R.toCSemi.zero = R.toCSemi.mul (R.toCSemi.ofNat 0) (rpow R R.half 60) := by
    rw [R.toCSemi.ofNat_zero, zero_mul R.toCSemi]
  have hsum_err : R.le (R.neg (R.toCSemi.mul (R.toCSemi.ofNat layerNatErr) (rpow R R.half 60)))
      (subR R (R.toCSemi.mul (toPhys R (hiddenSum x)) (q20 R)) (idealNet R s)) ∧
    R.le (subR R (R.toCSemi.mul (toPhys R (hiddenSum x)) (q20 R)) (idealNet R s))
      (R.toCSemi.mul (R.toCSemi.ofNat layerNatErr) (rpow R R.half 60)) := by
    have hf := herr_fold layer 0
    rw [← hzero60] at hf
    rw [hf] at hsum
    exact hsum
  have htot : R.le (R.neg (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 40 + layerNatErr)) (rpow R R.half 60))) d ∧
      R.le d (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 40 + layerNatErr)) (rpow R R.half 60)) := by
    have hq20_60 : q20 R = R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 40)) (rpow R R.half 60) :=
      (mul_pow2_half R 40 60 (by decide)).symm
    have hadd_err : R.toCSemi.add (q20 R) (R.toCSemi.mul (R.toCSemi.ofNat layerNatErr) (rpow R R.half 60))
        = R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 40 + layerNatErr)) (rpow R R.half 60) := by
      rw [hq20_60, ← add_mul R.toCSemi, ← ofNat_add R.toCSemi]
    rw [hraw_diff, ← hadd_err, neg_add_dist R]
    exact ⟨le_add_le R hediv.1 hsum_err.1, le_add_le R hediv.2 hsum_err.2⟩
  have hle_eps : R.le (R.toCSemi.mul (R.toCSemi.ofNat (2 ^ 40 + layerNatErr)) (rpow R R.half 60)) epsU := by
    have hnat : 2 ^ 40 + layerNatErr ≤ 2 ^ 50 := by decide
    have h1 := ofNat_le R hnat
    have h2 := R.mul_nonneg _ _ (sub_nonneg R h1) (nn_rpow R (nn_half R) 60)
    rw [rsub_mul R, mul_pow2_half R 50 60 (by decide)] at h2
    exact le_of_sub R h2
  refine ⟨R.le_trans _ _ _ (neg_le_neg R hle_eps) htot.1, R.le_trans _ _ _ htot.2 hle_eps, ?_⟩
  -- Exact clamp equality
  have hadd_d : R.toCSemi.add (idealNet R s) d = toPhys R (rawNet x) := by
    change R.toCSemi.add (idealNet R s) (subR R (toPhys R (rawNet x)) (idealNet R s)) = _
    rw [R.toCSemi.add_comm, subR_eq_rsub, rsub_add_cancel R]
  rw [hadd_d]
  have hu4 : u4 = toPhys R U_CLAMP := (toPhys_pow20_mul R 4).symm
  have hu8 : u8 = toPhys R (2 * U_CLAMP) := (toPhys_pow20_mul R 8).symm
  rw [hu4, hu8, ← toPhys_add R, relu_toPhys R hNontriv, ← toPhys_sub R, relu_toPhys R hNontriv, ← toPhys_sub R]
  exact congrArg (toPhys R) (clamp_idiom_int (rawNet x)).symm

/-! ### Part 2C: Linear-form equivalence engine (`LExpr`) for `cartpoleSys` -/

private inductive LExpr where
  | zero
  | var (i : Nat)
  | smul (c : Int) (e : LExpr)
  | add (a b : LExpr)

private def LExpr.eval (R : OrdRing) (z : Nat → R.toCSemi.car) : LExpr → R.toCSemi.car
  | .zero => R.toCSemi.zero
  | .var i => z i
  | .smul c e => R.toCSemi.mul (ofInt R c) (e.eval R z)
  | .add a b => R.toCSemi.add (a.eval R z) (b.eval R z)

private def LExpr.coeff (i : Nat) : LExpr → Int
  | .zero => 0
  | .var j => if i == j then 1 else 0
  | .smul c e => c * e.coeff i
  | .add a b => a.coeff i + b.coeff i

private def LExpr.maxVar : LExpr → Nat
  | .zero => 0
  | .var i => i + 1
  | .smul _ e => e.maxVar
  | .add a b => if a.maxVar ≤ b.maxVar then b.maxVar else a.maxVar

private def LExpr.ofRow : Row → LExpr
  | .nil => .zero
  | .cons i p n t => .add (.smul ((p : Int) - (n : Int)) (.var i)) (.ofRow t)

private theorem lexpr_ofRow_eval (R : OrdRing) (z : Nat → R.toCSemi.car) (r : Row) :
    (LExpr.ofRow r).eval R z = lin R r z := by
  induction r with
  | nil => rfl
  | cons i p n t ih =>
    change R.toCSemi.add (R.toCSemi.mul (ofInt R ((p : Int) - (n : Int))) (z i)) ((LExpr.ofRow t).eval R z) = _
    rw [ofInt_subNat R p n, ih]; rfl

private def sumTerms (R : OrdRing) (z : Nat → R.toCSemi.car) (f : Nat → Int) : Nat → R.toCSemi.car
  | 0 => R.toCSemi.zero
  | k + 1 => R.toCSemi.add (sumTerms R z f k) (R.toCSemi.mul (ofInt R (f k)) (z k))

private theorem sumTerms_zero (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat) :
    sumTerms R z (fun _ => 0) n = R.toCSemi.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change R.toCSemi.add (sumTerms R z (fun _ => 0) k) (R.toCSemi.mul (ofInt R 0) (z k)) = _
    rw [ih, ofInt_zero R, zero_mul R.toCSemi, R.toCSemi.zero_add]

private theorem sumTerms_add (R : OrdRing) (z : Nat → R.toCSemi.car) (f g : Nat → Int) (n : Nat) :
    sumTerms R z (fun i => f i + g i) n = R.toCSemi.add (sumTerms R z f n) (sumTerms R z g n) := by
  induction n with
  | zero => exact (R.toCSemi.zero_add _).symm
  | succ k ih =>
    change R.toCSemi.add (sumTerms R z (fun i => f i + g i) k) (R.toCSemi.mul (ofInt R (f k + g k)) (z k)) = _
    rw [ih, ofInt_add R, add_mul R.toCSemi, add_add_add_comm R.toCSemi]; rfl

private theorem sumTerms_smul (R : OrdRing) (z : Nat → R.toCSemi.car) (c : Int) (f : Nat → Int) (n : Nat) :
    sumTerms R z (fun i => c * f i) n = R.toCSemi.mul (ofInt R c) (sumTerms R z f n) := by
  induction n with
  | zero => exact (R.toCSemi.mul_zero _).symm
  | succ k ih =>
    change R.toCSemi.add (sumTerms R z (fun i => c * f i) k) (R.toCSemi.mul (ofInt R (c * f k)) (z k)) = _
    rw [ih, ofInt_mul R, R.toCSemi.mul_assoc, ← R.toCSemi.mul_add]; rfl

private theorem sumTerms_unit (R : OrdRing) (z : Nat → R.toCSemi.car) (j n : Nat) (h : j < n) :
    sumTerms R z (fun i => if i == j then 1 else 0) n = z j := by
  induction n with
  | zero => omega
  | succ k ih =>
    change R.toCSemi.add (sumTerms R z (fun i => if i == j then 1 else 0) k)
      (R.toCSemi.mul (ofInt R (if k == j then 1 else 0)) (z k)) = z j
    by_cases hkj : k = j
    · subst hkj
      have h0 : sumTerms R z (fun i => if i == k then 1 else 0) k = R.toCSemi.zero := by
        have hcongr : ∀ m, m ≤ k → sumTerms R z (fun i => if i == k then 1 else 0) m = R.toCSemi.zero := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m' ihm =>
            intro hm
            change R.toCSemi.add (sumTerms R z _ m') (R.toCSemi.mul (ofInt R (if m' == k then 1 else 0)) (z m')) = _
            have hne : (m' == k) = false := by cases heq : (m' == k) <;> simp_all <;> omega
            rw [ihm (by omega), hne]; change R.toCSemi.add R.toCSemi.zero (R.toCSemi.mul (ofInt R 0) (z m')) = _
            rw [ofInt_zero R, zero_mul R.toCSemi, R.toCSemi.zero_add]
        exact hcongr k (Nat.le_refl k)
      rw [h0, R.toCSemi.zero_add]
      have hbe : (k == k) = true := Nat.beq_refl k
      rw [hbe]; change R.toCSemi.mul (ofInt R 1) (z k) = z k
      rw [ofInt_one R, R.toCSemi.one_mul]
    · have hlt : j < k := by omega
      have hne : (k == j) = false := by cases heq : (k == j) <;> simp_all
      rw [ih hlt, hne]
      change R.toCSemi.add (z j) (R.toCSemi.mul (ofInt R 0) (z k)) = z j
      rw [ofInt_zero R, zero_mul R.toCSemi, add_zero R.toCSemi]

private theorem lexpr_eval_eq_sum (R : OrdRing) (z : Nat → R.toCSemi.car) (e : LExpr) (n : Nat)
    (h : e.maxVar ≤ n) : e.eval R z = sumTerms R z (fun i => e.coeff i) n := by
  induction e with
  | zero => exact (sumTerms_zero R z n).symm
  | var j => exact (sumTerms_unit R z j n h).symm
  | smul c e ih =>
    change R.toCSemi.mul (ofInt R c) (e.eval R z) = _
    rw [ih h, ← sumTerms_smul R z c]; rfl
  | add a b iha ihb =>
    unfold LExpr.maxVar at h
    have ha : a.maxVar ≤ n := by split at h <;> omega
    have hb : b.maxVar ≤ n := by split at h <;> omega
    change R.toCSemi.add (a.eval R z) (b.eval R z) = _
    rw [iha ha, ihb hb, ← sumTerms_add R z]; rfl

private def coeffsEq (a b : LExpr) : Nat → Bool
  | 0 => true
  | k + 1 => (a.coeff k == b.coeff k) && coeffsEq a b k

private def lexprEq (n : Nat) (a b : LExpr) : Bool :=
  Nat.ble a.maxVar n && Nat.ble b.maxVar n && coeffsEq a b n

private theorem sumTerms_congr (R : OrdRing) (z : Nat → R.toCSemi.car) (a b : LExpr) :
    ∀ n, coeffsEq a b n = true → sumTerms R z (fun i => a.coeff i) n = sumTerms R z (fun i => b.coeff i) n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [coeffsEq, Bool.and_eq_true, beq_iff_eq] at h
    change R.toCSemi.add (sumTerms R z _ k) (R.toCSemi.mul (ofInt R (a.coeff k)) (z k)) =
           R.toCSemi.add (sumTerms R z _ k) (R.toCSemi.mul (ofInt R (b.coeff k)) (z k))
    rw [ih h.2, h.1]

private theorem lexpr_eq (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat) (a b : LExpr)
    (h : lexprEq n a b = true) : a.eval R z = b.eval R z := by
  unfold lexprEq at h
  simp only [Bool.and_eq_true] at h
  rw [lexpr_eval_eq_sum R z a n (Nat.le_of_ble_eq_true h.1.1),
      lexpr_eval_eq_sum R z b n (Nat.le_of_ble_eq_true h.1.2)]
  exact sumTerms_congr R z a b n h.2

private inductive DExpr where
  | zero
  | var (i : Nat)
  | add (a b : DExpr)
  | sub (a b : DExpr)
  | scale (c : Int) (k : Nat) (e : DExpr)

private def DExpr.eval (R : OrdRing) (z : Nat → R.toCSemi.car) : DExpr → R.toCSemi.car
  | .zero => R.toCSemi.zero
  | .var i => z i
  | .add a b => R.toCSemi.add (a.eval R z) (b.eval R z)
  | .sub a b => subR R (a.eval R z) (b.eval R z)
  | .scale c k e => R.toCSemi.mul (R.toCSemi.mul (ofInt R c) (rpow R R.half k)) (e.eval R z)

private def DExpr.fits : Nat → DExpr → Bool
  | _, .zero => true
  | _, .var _ => true
  | K, .add a b => a.fits K && b.fits K
  | K, .sub a b => a.fits K && b.fits K
  | K, .scale _ k e => Nat.ble k K && e.fits (K - k)

private def DExpr.toLExpr : Nat → DExpr → LExpr
  | _, .zero => .zero
  | K, .var i => .smul ((2 ^ K : Nat) : Int) (.var i)
  | K, .add a b => .add (a.toLExpr K) (b.toLExpr K)
  | K, .sub a b => .add (a.toLExpr K) (.smul (-1) (b.toLExpr K))
  | K, .scale c k e => .smul c (e.toLExpr (K - k))

private theorem dexpr_toLExpr (R : OrdRing) (z : Nat → R.toCSemi.car) (e : DExpr) :
    ∀ K, e.fits K = true →
      R.toCSemi.mul (R.toCSemi.ofNat (2 ^ K)) (e.eval R z) = (e.toLExpr K).eval R z := by
  induction e with
  | zero => intro K _; exact R.toCSemi.mul_zero _
  | var i => intro K _; rfl
  | add a b iha ihb =>
    intro K h
    simp only [DExpr.fits, Bool.and_eq_true] at h
    change R.toCSemi.mul (R.toCSemi.ofNat (2 ^ K)) (R.toCSemi.add (a.eval R z) (b.eval R z)) = _
    rw [R.toCSemi.mul_add, iha K h.1, ihb K h.2]; rfl
  | sub a b iha ihb =>
    intro K h
    simp only [DExpr.fits, Bool.and_eq_true] at h
    change R.toCSemi.mul (R.toCSemi.ofNat (2 ^ K)) (subR R (a.eval R z) (b.eval R z)) = _
    rw [subR_eq_rsub, mul_rsub R, iha K h.1, ihb K h.2]
    change R.toCSemi.add ((a.toLExpr K).eval R z) (R.neg ((b.toLExpr K).eval R z)) =
           R.toCSemi.add ((a.toLExpr K).eval R z) (R.toCSemi.mul (ofInt R (-1)) ((b.toLExpr K).eval R z))
    have hm1 : R.toCSemi.mul (ofInt R (-1)) ((b.toLExpr K).eval R z) = R.neg ((b.toLExpr K).eval R z) := by
      change R.toCSemi.mul (R.neg (R.toCSemi.ofNat 1)) _ = _
      rw [ofNat_one R.toCSemi, neg_mul R, R.toCSemi.one_mul]
    rw [hm1]
  | scale c k e ih =>
    intro K h
    simp only [DExpr.fits, Bool.and_eq_true] at h
    have hk : k ≤ K := Nat.le_of_ble_eq_true h.1
    have hK : k + (K - k) = K := Nat.add_sub_of_le hk
    change R.toCSemi.mul (R.toCSemi.ofNat (2 ^ K))
      (R.toCSemi.mul (R.toCSemi.mul (ofInt R c) (rpow R R.half k)) (e.eval R z)) =
      R.toCSemi.mul (ofInt R c) ((e.toLExpr (K - k)).eval R z)
    rw [← ih (K - k) h.2]
    conv => lhs; rw [← hK]
    rw [Nat.pow_add, ofNat_mul R.toCSemi]
    let P1 := R.toCSemi.ofNat (2 ^ k)
    let P2 := R.toCSemi.ofNat (2 ^ (K - k))
    let C := ofInt R c
    let H := rpow R R.half k
    let E := e.eval R z
    calc R.toCSemi.mul (R.toCSemi.mul P1 P2) (R.toCSemi.mul (R.toCSemi.mul C H) E)
        = R.toCSemi.mul (R.toCSemi.mul P1 (R.toCSemi.mul C H)) (R.toCSemi.mul P2 E) := by
          rw [R.toCSemi.mul_assoc, mul_left_comm R.toCSemi P2 (R.toCSemi.mul C H) E, ← R.toCSemi.mul_assoc]
      _ = R.toCSemi.mul (R.toCSemi.mul C (R.toCSemi.mul P1 H)) (R.toCSemi.mul P2 E) := by
          rw [mul_left_comm R.toCSemi P1 C H]
      _ = R.toCSemi.mul C (R.toCSemi.mul P2 E) := by
          rw [pow_half R k, mul_one R.toCSemi]

private theorem dexpr_eq_scale_row (R : OrdRing) (z : Nat → R.toCSemi.car) (K n : Nat)
    (e : DExpr) (r : Row) (hK : 69 ≤ K) (hfits : e.fits K = true)
    (hcheck : lexprEq n (e.toLExpr K) (.smul ((2 ^ (K - 69) : Nat) : Int) (.ofRow r)) = true) :
    R.toCSemi.mul (scale cartpoleSys R) (lin R r z) = e.eval R z := by
  apply eq_of_mul_pow2 R K
  rw [dexpr_toLExpr R z e K hfits, lexpr_eq R z n _ _ hcheck]
  change R.toCSemi.mul (R.toCSemi.ofNat (2 ^ K)) (R.toCSemi.mul (rpow R R.half 69) (lin R r z)) =
         R.toCSemi.mul (ofInt R ((2 ^ (K - 69) : Nat) : Int)) ((LExpr.ofRow r).eval R z)
  rw [lexpr_ofRow_eval R z r, ofInt_natCast, ← R.toCSemi.mul_assoc, R.toCSemi.mul_comm (R.toCSemi.ofNat (2 ^ K)),
      mul_half_pow2 R 69 K hK]

private theorem dexpr_nonneg_of_row69 (R : OrdRing) (z : Nat → R.toCSemi.car) (n : Nat)
    (e : DExpr) (r : Row) (hfits : e.fits 69 = true)
    (hcheck : lexprEq n (e.toLExpr 69) (.ofRow r) = true)
    (hrow : R.le R.toCSemi.zero (lin R r z)) :
    R.le R.toCSemi.zero (e.eval R z) := by
  apply unscale R 69
  rw [dexpr_toLExpr R z e 69 hfits, lexpr_eq R z n _ _ hcheck, lexpr_ofRow_eval R z r]
  exact hrow

/-! ### Part 2D: Bridge between `cartpoleSys` and `cartpoleStep` / `cartpoleEnergy` / `InSafeBox` -/

private def stateVec (R : OrdRing) (s : State4 R) : Nat → R.toCSemi.car
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | 3 => s.2.2.2
  | _ => R.toCSemi.zero

private def distVec (R : OrdRing) (d : R.toCSemi.car) : Nat → R.toCSemi.car
  | 13 => d
  | _ => R.toCSemi.zero

private def dPhys (c : Int) (e : DExpr) : DExpr := .scale c 20 e
private def dConst (c : Int) : DExpr := .scale c 20 (.var 4)
private def dHalf (e : DExpr) : DExpr := .scale 1 1 e
private def dH (e : DExpr) : DExpr := .scale 1 5 e
private def dU : DExpr := .sub (.scale 4 0 (.var 4)) (.var 15)
private def dSinTh : DExpr := .sub (.var 2) (dPhys 174763 (.var 17))
private def dCosU : DExpr := .sub dU (dHalf (.var 20))
private def dCosCent : DExpr := .sub (.var 19) (dHalf (.var 21))
private def dATh : DExpr :=
  .sub (.sub (.sub (dPhys 16541926 dSinTh) (dPhys 15345015 dCosU)) (dPhys 76725 dCosCent)) (dPhys 76725 (.var 3))
private def dCosATh : DExpr := .sub dATh (dHalf (.var 22))
private def dAX : DExpr :=
  .sub (.sub (.add (dPhys 9532509 dU) (dPhys 47663 (.var 19))) (dPhys 47663 dCosATh)) (dPhys 95325 (.var 1))
private def dXdN : DExpr := .add (.var 1) (dH dAX)
private def dThdN : DExpr := .add (.var 3) (dH dATh)
private def dXN : DExpr := .add (.var 0) (dH dXdN)
private def dThN : DExpr := .add (.var 2) (dH dThdN)

private def dUIn : DExpr :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add .zero
    (dPhys 1514496 (.var 5))) (dPhys (-1514496) (.var 6)))
    (dPhys 1513984 (.var 7))) (dPhys (-1513984) (.var 8)))
    (dPhys 279552 (.var 9))) (dPhys (-279552) (.var 10)))
    (dPhys 277504 (.var 11))) (dPhys (-277504) (.var 12)))
    (.var 13)

private def dPre (w0 w1 w2 w3 b : Int) : DExpr :=
  .add (.add (.add (.add (dPhys w0 (.var 0)) (dPhys w1 (.var 1))) (dPhys w2 (.var 2))) (dPhys w3 (.var 3))) (dConst b)

private theorem toPhys_32768 (R : OrdRing) :
    toPhys R 32768 = R.toCSemi.mul (ofInt R 1) (rpow R R.half 5) := by
  unfold toPhys q20
  rw [ofInt_one R, R.toCSemi.one_mul]
  exact mul_pow2_half R 15 20 (by decide)

private theorem toPhys_524288 (R : OrdRing) :
    toPhys R 524288 = R.toCSemi.mul (ofInt R 1) (rpow R R.half 1) := by
  unfold toPhys q20
  rw [ofInt_one R, R.toCSemi.one_mul]
  exact mul_pow2_half R 19 20 (by decide)

private theorem mul_cosTh_eq (R : OrdRing) (th2 v : R.toCSemi.car) :
    R.toCSemi.mul (subR R R.toCSemi.one (R.toCSemi.mul (toPhys R 524288) th2)) v =
    subR R v (R.toCSemi.mul (R.toCSemi.mul (ofInt R 1) (rpow R R.half 1)) (R.toCSemi.mul th2 v)) := by
  rw [subR_eq_rsub, rsub_mul R, R.toCSemi.one_mul, toPhys_524288 R, R.toCSemi.mul_assoc]; rfl

private theorem cartpole_adm (R : OrdRing) (d : R.toCSemi.car)
    (hlo : R.le (R.neg (rpow R R.half 10)) d) (hhi : R.le d (rpow R R.half 10)) :
    adm R (scale cartpoleSys R) cartpoleSys.ops 5 (distVec R d) := by
  have h59 : R.toCSemi.mul (R.toCSemi.ofNat 576460752303423488) (rpow R R.half 69) = rpow R R.half 10 :=
    mul_pow2_half R 59 69 (by decide)
  have hlb : R.toCSemi.mul (rsub R (R.toCSemi.ofNat 0) (R.toCSemi.ofNat 576460752303423488)) (rpow R R.half 69) =
      R.neg (rpow R R.half 10) := by
    rw [R.toCSemi.ofNat_zero]
    unfold rsub
    rw [R.toCSemi.zero_add, neg_mul R, h59]
  have hub : R.toCSemi.mul (rsub R (R.toCSemi.ofNat 576460752303423488) (R.toCSemi.ofNat 0)) (rpow R R.half 69) =
      rpow R R.half 10 := by
    rw [R.toCSemi.ofNat_zero, rsub_zero R, h59]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    ⟨?_, ?_⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · change R.le (R.toCSemi.mul (rsub R (R.toCSemi.ofNat 0) (R.toCSemi.ofNat 576460752303423488)) (rpow R R.half 69)) d
    rw [hlb]; exact hlo
  · change R.le d (R.toCSemi.mul (rsub R (R.toCSemi.ofNat 576460752303423488) (R.toCSemi.ofNat 0)) (rpow R R.half 69))
    rw [hub]; exact hhi

private theorem cartpole_energy_eq (R : OrdRing) (s : State4 R) :
    energy cartpoleSys R (stateVec R s) = cartpoleEnergy R s := by
  simp only [energy, cartpoleSys, quad, lin, cartpoleEnergy, stateVec, R.toCSemi.ofNat_zero, rsub_zero R, add_zero R.toCSemi]

private theorem cartpole_step_and_safe (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero)
    (s : State4 R) (x : In4) (hS : SensorQuantized R s x) :
    let d := subR R (toPhys R (rawNet x)) (idealNet R s)
    let z := env cartpoleSys R (stateVec R s) (distVec R d)
    (∀ i, stateVec R (cartpoleStep R s (toPhys R (cartpoleNet x))) i =
          step cartpoleSys R (stateVec R s) (distVec R d) i) ∧
    ((∀ i, R.le R.toCSemi.zero (lin R (nth cartpoleSys.safe i) z)) →
      InSafeBox R s ∧ -U_CLAMP ≤ rawNet x ∧ rawNet x ≤ U_CLAMP) := by
  intro d z
  have hrc := cartpoleNet_rounding_and_clamp R hNontriv s x hS
  have hbounds : opsbound cartpoleSys.ops 5 = true := by decide
  have hoe := run_opsEq R (scale cartpoleSys R) cartpoleSys.ops (upd R (stateVec R s) 4 R.toCSemi.one) 5 (distVec R d) hbounds
  obtain ⟨hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hz13, hz14, hz15, hz16, hz17, hz18, hz19, hz20, hz21, hz22, _⟩ := hoe
  have hz0 : z 0 = s.1 := (run_low R _ cartpoleSys.ops _ 5 _ 0 (by decide)).trans (upd_low R _ 4 _ 0 (by decide))
  have hz1 : z 1 = s.2.1 := (run_low R _ cartpoleSys.ops _ 5 _ 1 (by decide)).trans (upd_low R _ 4 _ 1 (by decide))
  have hz2 : z 2 = s.2.2.1 := (run_low R _ cartpoleSys.ops _ 5 _ 2 (by decide)).trans (upd_low R _ 4 _ 2 (by decide))
  have hz3 : z 3 = s.2.2.2 := (run_low R _ cartpoleSys.ops _ 5 _ 3 (by decide)).trans (upd_low R _ 4 _ 3 (by decide))
  have hz4 : z 4 = R.toCSemi.one := (run_low R _ cartpoleSys.ops _ 5 _ 4 (by decide)).trans (upd_same R _ 4 _)
  have hconst : ∀ c : Int, (dConst c).eval R z = toPhys R c := fun c => by
    change R.toCSemi.mul (toPhys R c) (z 4) = toPhys R c
    rw [hz4, mul_one R.toCSemi]
  have hr0 : z 5 = R.relu ((dPre 602624 579584 2448896 607744 681472).eval R z) :=
    hz5.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 5 _ _ (by decide) (by decide) (by decide)))
  have hr1 : z 6 = R.relu ((dPre (-602624) (-579584) (-2449408) (-607744) 681472).eval R z) :=
    hz6.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 5 _ _ (by decide) (by decide) (by decide)))
  have hr2 : z 7 = R.relu ((dPre 542208 432128 2066944 463872 681472).eval R z) :=
    hz7.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 5 _ _ (by decide) (by decide) (by decide)))
  have hr3 : z 8 = R.relu ((dPre (-542208) (-432128) (-2066944) (-463872) 681472).eval R z) :=
    hz8.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 5 _ _ (by decide) (by decide) (by decide)))
  have hr4 : z 9 = R.relu ((dPre 74752 105984 1452032 334336 (-116224)).eval R z) :=
    hz9.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 5 _ _ (by decide) (by decide) (by decide)))
  have hr5 : z 10 = R.relu ((dPre (-85504) (-106496) (-1451520) (-333824) (-116736)).eval R z) :=
    hz10.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 5 _ _ (by decide) (by decide) (by decide)))
  have hr6 : z 11 = R.relu ((dPre 312832 179712 839680 386048 (-116736)).eval R z) :=
    hz11.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 5 _ _ (by decide) (by decide) (by decide)))
  have hr7 : z 12 = R.relu ((dPre (-312832) (-179712) (-839680) (-386048) (-116736)).eval R z) :=
    hz12.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 5 _ _ (by decide) (by decide) (by decide)))
  have hd_eq : z 13 = d := hz13
  have huIn_eval : dUIn.eval R z = R.toCSemi.add (idealNet R s) d := by
    unfold idealNet layer dUIn
    simp only [List.foldl, DExpr.eval, dPhys]
    rw [hd_eq, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
    unfold dPre
    simp only [DExpr.eval, dPhys, hconst, hz0, hz1, hz2, hz3]
    rfl
  have hraw_eq : dUIn.eval R z = toPhys R (rawNet x) := by
    rw [huIn_eval]
    change R.toCSemi.add (idealNet R s) (subR R (toPhys R (rawNet x)) (idealNet R s)) = _
    rw [R.toCSemi.add_comm, subR_eq_rsub, rsub_add_cancel R]
  have h4val : (DExpr.scale 4 0 (.var 4)).eval R z = R.toCSemi.ofNat 4 := by
    change R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat 4) R.toCSemi.one) (z 4) = _
    rw [mul_one R.toCSemi, hz4, mul_one R.toCSemi]
  have h8val : (DExpr.scale 8 0 (.var 4)).eval R z = R.toCSemi.ofNat 8 := by
    change R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat 8) R.toCSemi.one) (z 4) = _
    rw [mul_one R.toCSemi, hz4, mul_one R.toCSemi]
  have hcl1 : z 14 = R.relu (R.toCSemi.add (R.toCSemi.add (idealNet R s) d) (R.toCSemi.ofNat 4)) := by
    have h1 : z 14 = R.relu ((DExpr.add dUIn (.scale 4 0 (.var 4))).eval R z) :=
      hz14.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 14 _ _ (by decide) (by decide) (by decide)))
    rw [h1]
    change R.relu (R.toCSemi.add (dUIn.eval R z) ((DExpr.scale 4 0 (.var 4)).eval R z)) = _
    rw [huIn_eval, h4val]
  have hcl2 : z 15 = R.relu (subR R (R.toCSemi.ofNat 8) (z 14)) := by
    have h1 : z 15 = R.relu ((DExpr.sub (.scale 8 0 (.var 4)) (.var 14)).eval R z) :=
      hz15.trans (congrArg R.relu (dexpr_eq_scale_row R z 69 15 _ _ (by decide) (by decide) (by decide)))
    rw [h1]
    change R.relu (subR R ((DExpr.scale 8 0 (.var 4)).eval R z) (z 14)) = _
    rw [h8val]
  have hu_eq : dU.eval R z = toPhys R (cartpoleNet x) := by
    change subR R ((DExpr.scale 4 0 (.var 4)).eval R z) (z 15) = _
    rw [h4val, hcl2, hcl1]
    exact hrc.2.2.symm
  -- Quadratic registers z 16..22
  have mul_eq : ∀ {a b c d : R.toCSemi.car}, a = c → b = d → R.toCSemi.mul a b = R.toCSemi.mul c d := by
    intro a b c d h1 h2; rw [h1, h2]
  have h16 : z 16 = R.toCSemi.mul (z 2) (z 2) :=
    hz16.trans (mul_eq
      (dexpr_eq_scale_row R z 69 16 (.var 2) _ (by decide) (by decide) (by decide))
      (dexpr_eq_scale_row R z 69 16 (.var 2) _ (by decide) (by decide) (by decide)))
  have h17 : z 17 = R.toCSemi.mul (z 16) (z 2) :=
    hz17.trans (mul_eq
      (dexpr_eq_scale_row R z 69 17 (.var 16) _ (by decide) (by decide) (by decide))
      (dexpr_eq_scale_row R z 69 17 (.var 2) _ (by decide) (by decide) (by decide)))
  have h18 : z 18 = R.toCSemi.mul (z 3) (z 3) :=
    hz18.trans (mul_eq
      (dexpr_eq_scale_row R z 69 18 (.var 3) _ (by decide) (by decide) (by decide))
      (dexpr_eq_scale_row R z 69 18 (.var 3) _ (by decide) (by decide) (by decide)))
  have h19 : z 19 = R.toCSemi.mul (dSinTh.eval R z) (z 18) :=
    hz19.trans (mul_eq
      (dexpr_eq_scale_row R z 69 19 dSinTh _ (by decide) (by decide) (by decide))
      (dexpr_eq_scale_row R z 69 19 (.var 18) _ (by decide) (by decide) (by decide)))
  have h20 : z 20 = R.toCSemi.mul (z 16) (dU.eval R z) :=
    hz20.trans (mul_eq
      (dexpr_eq_scale_row R z 69 20 (.var 16) _ (by decide) (by decide) (by decide))
      (dexpr_eq_scale_row R z 69 20 dU _ (by decide) (by decide) (by decide)))
  have h21 : z 21 = R.toCSemi.mul (z 16) (z 19) :=
    hz21.trans (mul_eq
      (dexpr_eq_scale_row R z 69 21 (.var 16) _ (by decide) (by decide) (by decide))
      (dexpr_eq_scale_row R z 69 21 (.var 19) _ (by decide) (by decide) (by decide)))
  have h22 : z 22 = R.toCSemi.mul (z 16) (dATh.eval R z) :=
    hz22.trans (mul_eq
      (dexpr_eq_scale_row R z 69 22 (.var 16) _ (by decide) (by decide) (by decide))
      (dexpr_eq_scale_row R z 70 22 dATh _ (by decide) (by decide) (by decide)))
  -- Equate `cartpoleStep` with `(dXN, dXdN, dThN, dThdN).eval R z`
  have hstep_eval : cartpoleStep R s (toPhys R (cartpoleNet x)) =
      (dXN.eval R z, dXdN.eval R z, dThN.eval R z, dThdN.eval R z) := by
    unfold cartpoleStep
    rw [← hz0, ← hz1, ← hz2, ← hz3, ← hu_eq]
    have hcos_u : R.toCSemi.mul (subR R R.toCSemi.one (R.toCSemi.mul (toPhys R 524288) (z 16))) (dU.eval R z) =
        dCosU.eval R z := by rw [mul_cosTh_eq R, ← h20]; rfl
    have hcos_c : R.toCSemi.mul (subR R R.toCSemi.one (R.toCSemi.mul (toPhys R 524288) (z 16))) (z 19) =
        dCosCent.eval R z := by rw [mul_cosTh_eq R, ← h21]; rfl
    have hcos_a : R.toCSemi.mul (subR R R.toCSemi.one (R.toCSemi.mul (toPhys R 524288) (z 16))) (dATh.eval R z) =
        dCosATh.eval R z := by rw [mul_cosTh_eq R, ← h22]; rfl
    simp only [← h16, ← h17, ← h18]
    change let sinTh := dSinTh.eval R z
           let cosTh := subR R R.toCSemi.one (R.toCSemi.mul (toPhys R 524288) (z 16))
           let cent := R.toCSemi.mul sinTh (z 18)
           let aTh := subR R (subR R (subR R (R.toCSemi.mul (toPhys R 16541926) sinTh)
             (R.toCSemi.mul (toPhys R 15345015) (R.toCSemi.mul cosTh (dU.eval R z))))
             (R.toCSemi.mul (toPhys R 76725) (R.toCSemi.mul cosTh cent)))
             (R.toCSemi.mul (toPhys R 76725) (z 3))
           let aX := subR R (subR R (R.toCSemi.add (R.toCSemi.mul (toPhys R 9532509) (dU.eval R z))
             (R.toCSemi.mul (toPhys R 47663) cent))
             (R.toCSemi.mul (toPhys R 47663) (R.toCSemi.mul cosTh aTh)))
             (R.toCSemi.mul (toPhys R 95325) (z 1))
           let h := toPhys R 32768
           let xdN := R.toCSemi.add (z 1) (R.toCSemi.mul h aX)
           let thdN := R.toCSemi.add (z 3) (R.toCSemi.mul h aTh)
           let xN := R.toCSemi.add (z 0) (R.toCSemi.mul h xdN)
           let thN := R.toCSemi.add (z 2) (R.toCSemi.mul h thdN)
           (xN, xdN, thN, thdN) = (dXN.eval R z, dXdN.eval R z, dThN.eval R z, dThdN.eval R z)
    simp only [← h19, hcos_u, hcos_c]
    have haTh_eq : subR R (subR R (subR R (R.toCSemi.mul (toPhys R 16541926) (dSinTh.eval R z))
      (R.toCSemi.mul (toPhys R 15345015) (dCosU.eval R z)))
      (R.toCSemi.mul (toPhys R 76725) (dCosCent.eval R z)))
      (R.toCSemi.mul (toPhys R 76725) (z 3)) = dATh.eval R z := rfl
    simp only [haTh_eq, hcos_a, toPhys_32768 R]
    rfl
  constructor
  · intro i
    rw [hstep_eval]
    match i with
    | 0 => exact (dexpr_eq_scale_row R z 70 23 dXN (nth cartpoleSys.next 0) (by decide) (by decide) (by decide)).symm
    | 1 => exact (dexpr_eq_scale_row R z 70 23 dXdN (nth cartpoleSys.next 1) (by decide) (by decide) (by decide)).symm
    | 2 => exact (dexpr_eq_scale_row R z 70 23 dThN (nth cartpoleSys.next 2) (by decide) (by decide) (by decide)).symm
    | 3 => exact (dexpr_eq_scale_row R z 70 23 dThdN (nth cartpoleSys.next 3) (by decide) (by decide) (by decide)).symm
    | j + 4 =>
      change R.toCSemi.zero = R.toCSemi.mul (scale cartpoleSys R) (lin R (nth cartpoleSys.next (j + 4)) z)
      have hnil : nth cartpoleSys.next (j + 4) = Row.nil := rfl
      rw [hnil]; exact (R.toCSemi.mul_zero _).symm
  · intro hsafe
    have hbox_le : ∀ (idx : Nat) (c : Nat) (k : Nat) (r_hi r_lo : Row) (v : R.toCSemi.car),
        z idx = v →
        (DExpr.sub (.scale (c : Int) k (.var 4)) (.var idx)).fits 69 = true →
        lexprEq 5 ((DExpr.sub (.scale (c : Int) k (.var 4)) (.var idx)).toLExpr 69) (.ofRow r_hi) = true →
        (DExpr.add (.scale (c : Int) k (.var 4)) (.var idx)).fits 69 = true →
        lexprEq 5 ((DExpr.add (.scale (c : Int) k (.var 4)) (.var idx)).toLExpr 69) (.ofRow r_lo) = true →
        R.le R.toCSemi.zero (lin R r_hi z) → R.le R.toCSemi.zero (lin R r_lo z) →
        R.le (R.neg (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k))) v ∧
        R.le v (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k)) := by
      intro idx c k r_hi r_lo v hzv hf1 hc1 hf2 hc2 hr1 hr2
      have h1 := dexpr_nonneg_of_row69 R z 5 (.sub (.scale (c : Int) k (.var 4)) (.var idx)) r_hi hf1 hc1 hr1
      have h2 := dexpr_nonneg_of_row69 R z 5 (.add (.scale (c : Int) k (.var 4)) (.var idx)) r_lo hf2 hc2 hr2
      have hsc : (DExpr.scale (c : Int) k (.var 4)).eval R z = R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k) := by
        change R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k)) (z 4) = _
        rw [hz4, mul_one R.toCSemi]
      have hhi : R.le v (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k)) := by
        apply le_of_sub R
        rw [← subR_eq_rsub, ← hsc, ← hzv]; exact h1
      have hlo : R.le (R.neg (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k))) v := by
        apply le_of_sub R
        unfold rsub
        rw [neg_neg R, R.toCSemi.add_comm, ← hsc, ← hzv]; exact h2
      exact ⟨hlo, hhi⟩
    have hxB := hbox_le 0 851 12 (nth cartpoleSys.safe 0) (nth cartpoleSys.safe 1) s.1 hz0
      (by decide) (by decide) (by decide) (by decide) (hsafe 0) (hsafe 1)
    have hxdB := hbox_le 1 1817 11 (nth cartpoleSys.safe 2) (nth cartpoleSys.safe 3) s.2.1 hz1
      (by decide) (by decide) (by decide) (by decide) (hsafe 2) (hsafe 3)
    have hthB := hbox_le 2 211 10 (nth cartpoleSys.safe 4) (nth cartpoleSys.safe 5) s.2.2.1 hz2
      (by decide) (by decide) (by decide) (by decide) (hsafe 4) (hsafe 5)
    have hthdB := hbox_le 3 2691 11 (nth cartpoleSys.safe 6) (nth cartpoleSys.safe 7) s.2.2.2 hz3
      (by decide) (by decide) (by decide) (by decide) (hsafe 6) (hsafe 7)
    have hu4val : (DExpr.scale 4 0 (.var 4)).eval R z = toPhys R U_CLAMP := by
      change R.toCSemi.mul (R.toCSemi.mul (R.toCSemi.ofNat 4) R.toCSemi.one) (z 4) = _
      rw [mul_one R.toCSemi, hz4, mul_one R.toCSemi]
      exact (toPhys_pow20_mul R 4).symm
    have hraw_hi : rawNet x ≤ U_CLAMP := by
      have h8 := dexpr_nonneg_of_row69 R z 14 (.sub (.scale 4 0 (.var 4)) dUIn) (nth cartpoleSys.safe 8) (by decide) (by decide) (hsafe 8)
      apply toPhys_le_reflect R hNontriv
      apply le_of_sub R
      rw [← subR_eq_rsub, ← hu4val, ← hraw_eq]; exact h8
    have hraw_lo : -U_CLAMP ≤ rawNet x := by
      have h9 := dexpr_nonneg_of_row69 R z 14 (.add (.scale 4 0 (.var 4)) dUIn) (nth cartpoleSys.safe 9) (by decide) (by decide) (hsafe 9)
      apply toPhys_le_reflect R hNontriv
      apply le_of_sub R
      rw [toPhys_neg R]
      unfold rsub
      rw [neg_neg R, R.toCSemi.add_comm, ← hu4val, ← hraw_eq]; exact h9
    exact ⟨⟨hxB.1, hxB.2, hxdB.1, hxdB.2, hthB.1, hthB.2, hthdB.1, hthdB.2⟩, hraw_lo, hraw_hi⟩

private theorem coord_in_box (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero)
    (v : R.toCSemi.car) (xi : Int) (c k : Nat) (bound : Int)
    (hk : k ≤ 20)
    (hmargin : ((c * 2 ^ (20 - k) : Nat) : Int) + 1 ≤ bound)
    (hv : R.le (R.neg (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k))) v ∧
          R.le v (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k)))
    (hs : R.le (subR R v (q20 R)) (toPhys R xi) ∧ R.le (toPhys R xi) (R.toCSemi.add v (q20 R))) :
    -bound ≤ xi ∧ xi ≤ bound := by
  have hlim : R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k) = toPhys R ((c * 2 ^ (20 - k) : Nat) : Int) := by
    unfold toPhys q20
    rw [ofInt_natCast, ofNat_mul R.toCSemi, R.toCSemi.mul_assoc, mul_pow2_half R (20 - k) 20 (Nat.sub_le 20 k)]
    have h20 : 20 - (20 - k) = k := by omega
    rw [h20]
  have h1 : toPhys R 1 = q20 R := by unfold toPhys; rw [ofInt_one R, R.toCSemi.one_mul]
  constructor
  · apply toPhys_le_reflect R hNontriv
    have hlo1 : R.le (toPhys R (-bound)) (toPhys R (-(((c * 2 ^ (20 - k) : Nat) : Int) + 1))) :=
      toPhys_mono R (by omega)
    have hlo2 : toPhys R (-(((c * 2 ^ (20 - k) : Nat) : Int) + 1)) =
        subR R (R.neg (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k))) (q20 R) := by
      rw [toPhys_neg R, toPhys_add R, neg_add_dist R, h1, hlim]; rfl
    have hlo3 : R.le (subR R (R.neg (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k))) (q20 R)) (subR R v (q20 R)) :=
      R.add_le_add _ _ (R.neg (q20 R)) hv.1
    exact R.le_trans _ _ _ hlo1 (R.le_trans _ _ _ (by rw [hlo2]; exact hlo3) hs.1)
  · apply toPhys_le_reflect R hNontriv
    have hhi1 : R.le (toPhys R (((c * 2 ^ (20 - k) : Nat) : Int) + 1)) (toPhys R bound) :=
      toPhys_mono R hmargin
    have hhi2 : toPhys R (((c * 2 ^ (20 - k) : Nat) : Int) + 1) =
        R.toCSemi.add (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k)) (q20 R) := by
      rw [toPhys_add R, h1, hlim]
    have hhi3 : R.le (R.toCSemi.add v (q20 R)) (R.toCSemi.add (R.toCSemi.mul (R.toCSemi.ofNat c) (rpow R R.half k)) (q20 R)) :=
      R.add_le_add _ _ (q20 R) hv.2
    exact R.le_trans _ _ _ hs.2 (R.le_trans _ _ _ (by rw [← hhi2] at hhi3; exact hhi3) hhi1)

private theorem sensor_in_certBox_of_safe (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero)
    (s : State4 R) (x : In4) (hBox : InSafeBox R s) (hS : SensorQuantized R s x) :
    InBox certBox x := by
  obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩ := hBox
  obtain ⟨s0l, s0u, s1l, s1u, s2l, s2u, s3l, s3u⟩ := hS
  have b0 := coord_in_box R hNontriv s.1 x.1 851 12 358590 (by decide) (by decide) ⟨h0l, h0u⟩ ⟨s0l, s0u⟩
  have b1 := coord_in_box R hNontriv s.2.1 x.2.1 1817 11 1747678 (by decide) (by decide) ⟨h1l, h1u⟩ ⟨s1l, s1u⟩
  have b2 := coord_in_box R hNontriv s.2.2.1 x.2.2.1 211 10 334374 (by decide) (by decide) ⟨h2l, h2u⟩ ⟨s2l, s2u⟩
  have b3 := coord_in_box R hNontriv s.2.2.2 x.2.2.2 2691 11 1536047 (by decide) (by decide) ⟨h3l, h3u⟩ ⟨s3l, s3u⟩
  exact ⟨b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2⟩

private theorem clampU_bounds (u : Int) : -U_CLAMP ≤ clampU u ∧ clampU u ≤ U_CLAMP := by
  unfold clampU U_CLAMP
  split <;> (try split) <;> omega

/-! ### Part 3: Main Closed-Loop Safety Theorem (generic nontrivial `OrdRing`, covering `Rat` and `ℝ`) -/

theorem cartpole_closed_loop_safe (R : OrdRing) (hNontriv : ¬ R.le R.toCSemi.one R.toCSemi.zero)
    (S : Nat → State4 R) (X : Nat → In4) (U : Nat → Int)
    (hInit : R.le (cartpoleEnergy R (S 0)) (R.toCSemi.ofNat CARTPOLE_C))
    (hSensor : ∀ k, SensorQuantized R (S k) (X k))
    (hCtrl : ∀ k, InBox certBox (X k) → U k = cartpoleNet (X k))
    (hDyn : ∀ k, S (k + 1) = cartpoleStep R (S k) (toPhys R (U k))) :
    ∀ k,
      R.le (cartpoleEnergy R (S k)) (R.toCSemi.ofNat CARTPOLE_C) ∧
      R.le (cartpoleEnergy R (S k))
        (R.toCSemi.add (R.toCSemi.ofNat CARTPOLE_EPS)
          (R.toCSemi.mul (rpow R (decayRate R) k)
            (subR R (cartpoleEnergy R (S 0)) (R.toCSemi.ofNat CARTPOLE_EPS)))) ∧
      InSafeBox R (S k) ∧
      InBox certBox (X k) ∧
      U k = cartpoleNet (X k) ∧
      -U_CLAMP ≤ rawNet (X k) ∧ rawNet (X k) ≤ U_CLAMP ∧
      -U_CLAMP ≤ U k ∧ U k ≤ U_CLAMP := by
  let d : Nat → R.toCSemi.car := fun k => subR R (toPhys R (rawNet (X k))) (idealNet R (S k))
  let W : Nat → Nat → R.toCSemi.car := fun k => distVec R (d k)
  have hW : ∀ k, adm R (scale cartpoleSys R) cartpoleSys.ops 5 (W k) := by
    intro k
    have hrc := cartpoleNet_rounding_and_clamp R hNontriv (S k) (X k) (hSensor k)
    exact cartpole_adm R (d k) hrc.1 hrc.2.1
  have hInit' : R.le (energy cartpoleSys R (stateVec R (S 0))) (R.toCSemi.ofNat cartpoleSys.c) := by
    rw [cartpole_energy_eq R (S 0)]; exact hInit
  have hClaim := cartpole_lifted_claim R (stateVec R (S 0)) W hW hInit'
  have hTraj : ∀ k, stateVec R (S k) = traj cartpoleSys R (stateVec R (S 0)) W k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      have hss := cartpole_step_and_safe R hNontriv (S j) (X j) (hSensor j)
      have hsafe_j : ∀ i, R.le R.toCSemi.zero (lin R (nth cartpoleSys.safe i) (env cartpoleSys R (stateVec R (S j)) (W j))) := by
        rw [ih]; exact (hClaim j).2.2
      have hbox_j := (hss.2 hsafe_j).1
      have hcb_j := sensor_in_certBox_of_safe R hNontriv (S j) (X j) hbox_j (hSensor j)
      have hu_j : U j = cartpoleNet (X j) := hCtrl j hcb_j
      funext i
      rw [hDyn j, hu_j, hss.1 i, ih]
      rfl
  intro k
  have hck := hClaim k
  rw [← hTraj k] at hck
  have hss := cartpole_step_and_safe R hNontriv (S k) (X k) (hSensor k)
  have hsb := hss.2 hck.2.2
  have hcb := sensor_in_certBox_of_safe R hNontriv (S k) (X k) hsb.1 (hSensor k)
  have huk : U k = cartpoleNet (X k) := hCtrl k hcb
  have hub := clampU_bounds (rawNet (X k))
  rw [cartpole_energy_eq R (S k), cartpole_energy_eq R (S 0)] at hck
  refine ⟨hck.1, hck.2.1, hsb.1, hcb, huk, hsb.2.1, hsb.2.2, ?_, ?_⟩
  · rw [huk]; exact hub.1
  · rw [huk]; exact hub.2

/-! ### Part 4: Concrete `Rat` specialization (zero-Mathlib, directly composable with `OPEN-1` `Core64`) -/

abbrev State4Rat := Rat × Rat × Rat × Rat

def cartpoleStepRat (s : State4Rat) (u : Rat) : State4Rat :=
  cartpoleStep ratOrdRing s u

def cartpoleEnergyRat (s : State4Rat) : Rat :=
  cartpoleEnergy ratOrdRing s

def SensorQuantizedRat (s : State4Rat) (x : In4) : Prop :=
  SensorQuantized ratOrdRing s x

def InSafeBoxRat (s : State4Rat) : Prop :=
  InSafeBox ratOrdRing s

private theorem rat_not_one_le_zero : ¬ ratOrdRing.le ratOrdRing.toCSemi.one ratOrdRing.toCSemi.zero := by
  decide

private theorem ofInt_rat (z : Int) : ofInt ratOrdRing z = (z : Rat) := by
  cases z with
  | ofNat n =>
    change (n : Rat) = ((Int.ofNat n : Int) : Rat)
    rw [Int.ofNat_eq_natCast, Rat.intCast_natCast]
  | negSucc n =>
    change -((n + 1 : Nat) : Rat) = ((Int.negSucc n : Int) : Rat)
    rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_add]
    rfl

private theorem q20_rat : q20 ratOrdRing = (2 ^ 20 : Rat)⁻¹ := by decide +kernel

private theorem toPhys_rat (z : Int) : toPhys ratOrdRing z = (z : Rat) / (2 ^ 20 : Rat) := by
  unfold toPhys
  change ofInt ratOrdRing z * q20 ratOrdRing = (z : Rat) / (2 ^ 20 : Rat)
  rw [ofInt_rat, q20_rat, Rat.div_def]

private theorem decayRate_rat : decayRate ratOrdRing = (31 : Rat) / 32 := by decide +kernel

private theorem rpow_rat (x : Rat) (k : Nat) : rpow ratOrdRing x k = x ^ k := by
  induction k with
  | zero => exact (Rat.pow_zero x).symm
  | succ j ih =>
    change rpow ratOrdRing x j * x = x ^ (j + 1)
    rw [ih, Rat.pow_succ]

def floorSensorRat (s : State4Rat) : In4 :=
  (Rat.floor (s.1 * (2 ^ 20 : Rat)),
   Rat.floor (s.2.1 * (2 ^ 20 : Rat)),
   Rat.floor (s.2.2.1 * (2 ^ 20 : Rat)),
   Rat.floor (s.2.2.2 * (2 ^ 20 : Rat)))

private theorem floor_quantized_coord (q : Rat) :
    subR ratOrdRing q (q20 ratOrdRing) ≤ toPhys ratOrdRing (Rat.floor (q * (2 ^ 20 : Rat))) ∧
    toPhys ratOrdRing (Rat.floor (q * (2 ^ 20 : Rat))) ≤ q + q20 ratOrdRing := by
  rw [toPhys_rat, q20_rat]
  change q + -(2 ^ 20 : Rat)⁻¹ ≤ (Rat.floor (q * (2 ^ 20 : Rat)) : Rat) / (2 ^ 20 : Rat) ∧
         (Rat.floor (q * (2 ^ 20 : Rat)) : Rat) / (2 ^ 20 : Rat) ≤ q + (2 ^ 20 : Rat)⁻¹
  have hinv_nn : (0 : Rat) ≤ (2 ^ 20 : Rat)⁻¹ := by decide +kernel
  have h20_ne : (2 ^ 20 : Rat) ≠ 0 := by decide +kernel
  have hfl : ((Rat.floor (q * (2 ^ 20 : Rat)) : Int) : Rat) ≤ q * (2 ^ 20 : Rat) :=
    Rat.floor_le (q * (2 ^ 20 : Rat))
  have hlt : q * (2 ^ 20 : Rat) ≤ ((Rat.floor (q * (2 ^ 20 : Rat)) + 1 : Int) : Rat) :=
    Rat.le_of_lt (Rat.lt_floor_add_one (q * (2 ^ 20 : Rat)))
  have hcancel : q * (2 ^ 20 : Rat) * (2 ^ 20 : Rat)⁻¹ = q := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h20_ne, Rat.mul_one]
  constructor
  · have hm := Rat.mul_le_mul_of_nonneg_right hlt hinv_nn
    rw [hcancel, Rat.intCast_add, Rat.add_mul, Rat.intCast_one, Rat.one_mul, ← Rat.div_def] at hm
    have hg := (Rat.add_le_add_right (c := -(2 ^ 20 : Rat)⁻¹)).mpr hm
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hg
    exact hg
  · have hm := Rat.mul_le_mul_of_nonneg_right hfl hinv_nn
    rw [hcancel, ← Rat.div_def] at hm
    exact Rat.le_trans hm (by
      have g := (Rat.add_le_add_left (c := q)).mpr hinv_nn
      rw [Rat.add_zero] at g; exact g)

private theorem floorSensorRat_quantized (s : State4Rat) : SensorQuantizedRat s (floorSensorRat s) := by
  have c0 := floor_quantized_coord s.1
  have c1 := floor_quantized_coord s.2.1
  have c2 := floor_quantized_coord s.2.2.1
  have c3 := floor_quantized_coord s.2.2.2
  exact ⟨c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2⟩

theorem exists_sensorQuantized_rat (s : State4Rat) : ∃ x : In4, SensorQuantizedRat s x :=
  ⟨floorSensorRat s, floorSensorRat_quantized s⟩

theorem cartpole_closed_loop_safe_rat
    (S : Nat → State4Rat) (X : Nat → In4) (U : Nat → Int)
    (hInit : cartpoleEnergyRat (S 0) ≤ (CARTPOLE_C : Rat))
    (hSensor : ∀ k, SensorQuantizedRat (S k) (X k))
    (hCtrl : ∀ k, InBox certBox (X k) → U k = cartpoleNet (X k))
    (hDyn : ∀ k, S (k + 1) = cartpoleStepRat (S k) ((U k : Rat) / (2 ^ 20 : Rat))) :
    ∀ k,
      cartpoleEnergyRat (S k) ≤ (CARTPOLE_C : Rat) ∧
      cartpoleEnergyRat (S k) ≤ (CARTPOLE_EPS : Rat) + ((31 : Rat) / 32) ^ k * (cartpoleEnergyRat (S 0) - (CARTPOLE_EPS : Rat)) ∧
      InSafeBoxRat (S k) ∧
      InBox certBox (X k) ∧
      U k = cartpoleNet (X k) ∧
      -U_CLAMP ≤ rawNet (X k) ∧ rawNet (X k) ≤ U_CLAMP ∧
      -U_CLAMP ≤ U k ∧ U k ≤ U_CLAMP := by
  have hDyn' : ∀ k, S (k + 1) = cartpoleStep ratOrdRing (S k) (toPhys ratOrdRing (U k)) := by
    intro k; rw [toPhys_rat]; exact hDyn k
  have h := cartpole_closed_loop_safe ratOrdRing rat_not_one_le_zero S X U hInit hSensor hCtrl hDyn'
  intro k
  have hk := h k
  refine ⟨hk.1, ?_, hk.2.2⟩
  have hdec := hk.2.1
  change cartpoleEnergyRat (S k) ≤ (CARTPOLE_EPS : Rat) +
      rpow ratOrdRing (decayRate ratOrdRing) k * (cartpoleEnergyRat (S 0) + -(CARTPOLE_EPS : Rat)) at hdec
  rw [decayRate_rat, rpow_rat, ← Rat.sub_eq_add_neg] at hdec
  exact hdec

/-! ### Part 5: Non-trivial witness & passive `u = 0` negative control -/

def flightState0Rat : State4Rat :=
  ((xInit.1 : Rat) / (2 ^ 20 : Rat),
   (xInit.2.1 : Rat) / (2 ^ 20 : Rat),
   (xInit.2.2.1 : Rat) / (2 ^ 20 : Rat),
   (xInit.2.2.2 : Rat) / (2 ^ 20 : Rat))

def flightTrajRat : Nat → State4Rat
  | 0 => flightState0Rat
  | k + 1 =>
    let s := flightTrajRat k
    let u := cartpoleNet (floorSensorRat s)
    cartpoleStepRat s ((u : Rat) / (2 ^ 20 : Rat))

theorem cartpole_flight_witness_rat :
    cartpoleEnergyRat (flightTrajRat 0) ≤ (CARTPOLE_C : Rat) ∧
    (∀ k, SensorQuantizedRat (flightTrajRat k) (floorSensorRat (flightTrajRat k))) ∧
    cartpoleNet (floorSensorRat (flightTrajRat 0)) = 101132 ∧
    (∀ k, cartpoleEnergyRat (flightTrajRat k) ≤ (CARTPOLE_C : Rat) ∧ InSafeBoxRat (flightTrajRat k)) := by
  have h0 : cartpoleEnergyRat (flightTrajRat 0) ≤ (CARTPOLE_C : Rat) := by decide +kernel
  have hS : ∀ k, SensorQuantizedRat (flightTrajRat k) (floorSensorRat (flightTrajRat k)) :=
    fun k => floorSensorRat_quantized (flightTrajRat k)
  have hu0 : cartpoleNet (floorSensorRat (flightTrajRat 0)) = 101132 := by decide +kernel
  have hSafe := cartpole_closed_loop_safe_rat
    flightTrajRat
    (fun k => floorSensorRat (flightTrajRat k))
    (fun k => cartpoleNet (floorSensorRat (flightTrajRat k)))
    h0 hS (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨h0, hS, hu0, fun k => ⟨(hSafe k).1, (hSafe k).2.2.1⟩⟩

def tiltStateRat : State4Rat := (0, 0, (7 : Rat) / 128, 0)

theorem cartpole_passive_u0_escapes_rat :
    cartpoleEnergyRat tiltStateRat ≤ (CARTPOLE_C : Rat) ∧
    (CARTPOLE_C : Rat) < cartpoleEnergyRat (cartpoleStepRat tiltStateRat 0) := by
  decide +kernel

end CartPoleClosedLoop
