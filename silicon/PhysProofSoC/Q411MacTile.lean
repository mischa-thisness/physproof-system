import Init

/-!
# PhysProofSoC.Q411MacTile — Pure-`CIC_0` `SOC-015` Deterministic `Q4.11 -> Int64` Systolic MAC Tile

Strictly pure Calculus of Inductive Constructions (`CIC_0`):
- `import Init` ONLY
- ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `Quot.lift`, ZERO `opaque`, ZERO `sorry`
- ZERO `BitVec`, ZERO `String`, ZERO `ofReduceBool`, ZERO `native_decide`, ZERO `bv_decide`

Specification of the `SOC-015` `Q4.11 -> Int64` neural MAC tile (`pp_q411_mac_tile`). The theorems here
are about integers, not about the circuit. `PhysProofSoC.Q411Ir` proves that the printed multiplier and
accumulator compute `macSplitK1`. Scaling and saturation (`finalizeQ411`) have no circuit.
1. **Exact Widened Integer Associativity (`0-ULP` Batch / Split-K Invariance):**
   Proves universally over ALL input lists `xs` and ALL split-K partitions (`splitK_1 == splitK_2 == splitK_8`)
   that widening signed `Q4.11` operands (`[-32768, 32767]`, LSB `= 1/2048`) into exact `Int64` accumulators
   (`[-2^63, 2^63 - 1]`) before a single final `edivFloor2048` + `satQ411` yields exact `0-ULP` bit-identity
   across arbitrary split trees and lane reorderings (eliminating IEEE-754 FP32/BF16 `94.14%–95.70%` split-K drift).
2. **Universal Output Saturation & the `Int64` Constant for `4,096` Terms:**
   Proves `satQ411` always lands inside `[-32768, 32767]` and `4096 * 32768 * 32768 < 2^63 - 1`. The
   second one compares constants. That a sum of at most `4,096` products does not overflow is
   `PhysProofSoC.Q411Ir.ir_q411_tile_exact`.
3. **Data-Oblivious 4-Cycle Schedule of an Abstract Controller:**
   Proves that `q411MacCtrlStep` has `earlyExitEn = false` and operand-independent
   `(busy, stall, done, nextCycle)` across ALL secret operand pairs `(w1, x1)` vs `(w2, x2)`.
   This controller is not the one in the circuit (`pp_q411_mac_ctrl`), and its outputs differ. The
   theorem about the circuit is `PhysProofSoC.RtlIr.ir_q411_mac_tile_ct_operand_independent`.
4. **4/4 Constructively Refuted Adversarial Controls (Mirroring `Mutant12..Mutant15`):**
   - `M12` `Int16` wraparound accumulator (`+16.5 -> -15.5`) breaks monotonicity & exactness;
   - `M13` Dropped output saturation exceeds `Q4.11` bounds (`32767`);
   - `M14` Zero-weight early-exit timing leak breaks operand-independent `done`/`stall`;
   - `M15` Split-K intermediate rounding breaks `splitK1 == splitK8` (`0-ULP` violated).
-/

namespace PhysProofSoC.Q411MacTile

/-! ### Part 0: Pure `CIC_0` Zero-Axiom `Int` Additive Algebra -/

private theorem nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

private theorem nat_succ_add : ∀ m n : Nat, (m + 1) + n = (m + n) + 1
  | _, 0 => rfl
  | m, n + 1 => congrArg Nat.succ (nat_succ_add m n)

private theorem nat_add_comm : ∀ m n : Nat, m + n = n + m
  | m, 0 => (nat_zero_add m).symm
  | m, n + 1 => Eq.trans (congrArg Nat.succ (nat_add_comm m n)) (nat_succ_add n m).symm

private theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => congrArg Nat.pred (nat_zero_sub n)

private theorem nat_pred_sub (a b : Nat) : Nat.pred a - b = Nat.pred (a - b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

private theorem nat_succ_sub_succ (m n : Nat) : (m + 1) - (n + 1) = m - n :=
  (nat_pred_sub (m + 1) n).symm

private theorem subNatNat_zero_right (m : Nat) : Int.subNatNat m 0 = Int.ofNat m := by
  unfold Int.subNatNat
  rw [nat_zero_sub m]
  rfl

private theorem subNatNat_succ_succ (m n : Nat) : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [nat_succ_sub_succ n m, nat_succ_sub_succ m n]

private theorem subNatNat_add_one : ∀ m n : Nat, Int.subNatNat m n + (1 : Int) = Int.subNatNat (m + 1) n
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, n + 2 => by
    change Int.negSucc (n + 1) + 1 = Int.subNatNat 1 (n + 2)
    rfl
  | m + 1, 0 => by
    rw [subNatNat_zero_right (m + 1), subNatNat_zero_right (m + 2)]
    rfl
  | m + 1, n + 1 => by
    rw [subNatNat_succ_succ m n, subNatNat_succ_succ (m + 1) n]
    exact subNatNat_add_one m n

private theorem subNatNat_add_neg_one : ∀ m n : Nat, Int.subNatNat m n + (-1 : Int) = Int.subNatNat m (n + 1)
  | 0, 0 => rfl
  | 0, n + 1 => by
    change Int.negSucc n + Int.negSucc 0 = Int.negSucc (n + 1)
    rfl
  | 1, 0 => rfl
  | m + 2, 0 => by
    rw [subNatNat_zero_right (m + 2)]
    rfl
  | m + 1, n + 1 => by
    rw [subNatNat_succ_succ m n, subNatNat_succ_succ m (n + 1)]
    exact subNatNat_add_neg_one m n

private theorem int_add_zero : ∀ a : Int, a + 0 = a
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

private theorem int_zero_add : ∀ a : Int, 0 + a = a
  | Int.ofNat n => congrArg Int.ofNat (nat_zero_add n)
  | Int.negSucc _ => rfl

private theorem int_add_comm : ∀ a b : Int, a + b = b + a
  | Int.ofNat m, Int.ofNat n => congrArg Int.ofNat (nat_add_comm m n)
  | Int.ofNat _, Int.negSucc _ => rfl
  | Int.negSucc _, Int.ofNat _ => rfl
  | Int.negSucc m, Int.negSucc n => congrArg (fun k => Int.negSucc (k + 1)) (nat_add_comm m n)

private theorem int_add_one_right : ∀ a b : Int, (a + b) + (1 : Int) = a + (b + (1 : Int))
  | Int.ofNat _, Int.ofNat _ => rfl
  | Int.ofNat m, Int.negSucc 0 => by
    change Int.subNatNat m 1 + 1 = Int.ofNat m + 0
    rw [subNatNat_add_one m 1, subNatNat_succ_succ m 0, subNatNat_zero_right m]
    rfl
  | Int.ofNat m, Int.negSucc (n + 1) => by
    change Int.subNatNat m (n + 2) + 1 = Int.subNatNat m (n + 1)
    rw [subNatNat_add_one m (n + 2), subNatNat_succ_succ m (n + 1)]
  | Int.negSucc m, Int.ofNat n => by
    change Int.subNatNat n (m + 1) + 1 = Int.subNatNat (n + 1) (m + 1)
    exact subNatNat_add_one n (m + 1)
  | Int.negSucc _, Int.negSucc 0 => rfl
  | Int.negSucc _, Int.negSucc (_ + 1) => rfl

private theorem int_add_neg_one_right : ∀ a b : Int, (a + b) + (-1 : Int) = a + (b + (-1 : Int))
  | Int.ofNat m, Int.ofNat 0 => by
    change Int.ofNat m + (-1 : Int) = Int.ofNat m + (-1 : Int)
    rfl
  | Int.ofNat m, Int.ofNat (n + 1) => by
    change Int.subNatNat ((m + n) + 1) (0 + 1) = Int.ofNat m + Int.subNatNat (n + 1) (0 + 1)
    rw [subNatNat_succ_succ (m + n) 0, subNatNat_zero_right (m + n),
        subNatNat_succ_succ n 0, subNatNat_zero_right n]
    rfl
  | Int.ofNat m, Int.negSucc n => by
    change Int.subNatNat m (n + 1) + (-1 : Int) = Int.subNatNat m (n + 2)
    exact subNatNat_add_neg_one m (n + 1)
  | Int.negSucc _, Int.ofNat 0 => rfl
  | Int.negSucc m, Int.ofNat (n + 1) => by
    change Int.subNatNat (n + 1) (m + 1) + (-1 : Int) = Int.negSucc m + Int.subNatNat (n + 1) 1
    rw [subNatNat_succ_succ n 0, subNatNat_zero_right n,
        subNatNat_add_neg_one (n + 1) (m + 1), subNatNat_succ_succ n (m + 1)]
    rfl
  | Int.negSucc _, Int.negSucc _ => rfl

private theorem int_add_assoc_ofNat (a b : Int) : ∀ n : Nat, (a + b) + Int.ofNat n = a + (b + Int.ofNat n)
  | 0 => Eq.trans (int_add_zero (a + b)) (congrArg (fun z => a + z) (int_add_zero b).symm)
  | n + 1 =>
    have h1 : (a + b) + Int.ofNat (n + 1) = ((a + b) + Int.ofNat n) + 1 := (int_add_one_right (a + b) (Int.ofNat n)).symm
    have h2 : ((a + b) + Int.ofNat n) + 1 = (a + (b + Int.ofNat n)) + 1 := congrArg (fun z => z + 1) (int_add_assoc_ofNat a b n)
    have h3 : (a + (b + Int.ofNat n)) + 1 = a + ((b + Int.ofNat n) + 1) := int_add_one_right a (b + Int.ofNat n)
    have h4 : a + ((b + Int.ofNat n) + 1) = a + (b + Int.ofNat (n + 1)) := congrArg (fun z => a + z) (int_add_one_right b (Int.ofNat n))
    Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4))

private theorem int_add_assoc_negSucc (a b : Int) : ∀ n : Nat, (a + b) + Int.negSucc n = a + (b + Int.negSucc n)
  | 0 => int_add_neg_one_right a b
  | n + 1 =>
    have h1 : (a + b) + Int.negSucc (n + 1) = ((a + b) + Int.negSucc n) + (-1) := (int_add_neg_one_right (a + b) (Int.negSucc n)).symm
    have h2 : ((a + b) + Int.negSucc n) + (-1) = (a + (b + Int.negSucc n)) + (-1) := congrArg (fun z => z + (-1)) (int_add_assoc_negSucc a b n)
    have h3 : (a + (b + Int.negSucc n)) + (-1) = a + ((b + Int.negSucc n) + (-1)) := int_add_neg_one_right a (b + Int.negSucc n)
    have h4 : a + ((b + Int.negSucc n) + (-1)) = a + (b + Int.negSucc (n + 1)) := congrArg (fun z => a + z) (int_add_neg_one_right b (Int.negSucc n))
    Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4))

private theorem int_add_assoc (a b c : Int) : (a + b) + c = a + (b + c) :=
  match c with
  | Int.ofNat n => int_add_assoc_ofNat a b n
  | Int.negSucc n => int_add_assoc_negSucc a b n

private theorem int_neg_subNatNat : ∀ m n : Nat, -(Int.subNatNat m n) = Int.subNatNat n m
  | 0, 0 => rfl
  | 0, n + 1 => by
    rw [subNatNat_zero_right (n + 1)]
    rfl
  | m + 1, 0 => by
    rw [subNatNat_zero_right (m + 1)]
    rfl
  | m + 1, n + 1 => by
    rw [subNatNat_succ_succ m n, subNatNat_succ_succ n m]
    exact int_neg_subNatNat m n

private theorem int_neg_add : ∀ a b : Int, -(a + b) = -a + -b
  | Int.ofNat 0, Int.ofNat 0 => rfl
  | Int.ofNat 0, Int.ofNat (n + 1) => by
    change -(Int.ofNat (0 + (n + 1))) = 0 + Int.negSucc n
    rw [nat_zero_add (n + 1)]
    rfl
  | Int.ofNat (_ + 1), Int.ofNat 0 => rfl
  | Int.ofNat (m + 1), Int.ofNat (n + 1) =>
    congrArg Int.negSucc (nat_succ_add m n)
  | Int.ofNat 0, Int.negSucc n =>
    (int_zero_add (Int.ofNat (n + 1))).symm
  | Int.ofNat (m + 1), Int.negSucc n =>
    int_neg_subNatNat (m + 1) (n + 1)
  | Int.negSucc m, Int.ofNat 0 => rfl
  | Int.negSucc m, Int.ofNat (n + 1) =>
    int_neg_subNatNat (n + 1) (m + 1)
  | Int.negSucc m, Int.negSucc n =>
    congrArg (fun k => Int.ofNat (k + 1)) (nat_succ_add m n).symm

private theorem int_sub_antisymm (a b : Int) : a - b = -(b - a) :=
  Eq.trans (@Int.sub_eq_add_neg a b)
    (Eq.trans (int_add_comm a (-b))
      (Eq.trans (congrArg (fun z => -b + z) (Int.neg_neg a).symm)
        (Eq.trans (int_neg_add b (-a)).symm
          (congrArg Int.neg (@Int.sub_eq_add_neg b a).symm))))

/-! ### Part 1: Pure `CIC_0` Integer Comparisons, Saturation & `Q4.11` Domain -/

def Q411_MIN : Int := -32768
def Q411_MAX : Int := 32767
def Q411_SCALE_NAT : Nat := 2048
def I64_MAX : Int := 9223372036854775807
def I64_MIN : Int := -9223372036854775808

def bcond {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

def intLeBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLtBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat n =>
    match n with
    | 0 => false
    | _ + 1 => true
  | Int.negSucc _ => false

def isQ411 (x : Int) : Bool :=
  intLeBool Q411_MIN x && intLeBool x Q411_MAX

def satQ411 (x : Int) : Int :=
  bcond (intLtBool x Q411_MIN) Q411_MIN (bcond (intLtBool Q411_MAX x) Q411_MAX x)

/-- Exact Euclidean floor division by `2048` (`Q4.11` scale), pure `CIC_0`. -/
def edivFloor2048 (a : Int) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (n / Q411_SCALE_NAT)
  | Int.negSucc n => Int.negSucc (n / Q411_SCALE_NAT)

/-- Final single-step `Q8.22 -> Q4.11` scale + saturation AFTER full widened `Int64` reduction. -/
def finalizeQ411 (acc : Int) : Int :=
  satQ411 (edivFloor2048 acc)

/-! ### Part 2: Widened `Q4.11 -> Int64` MAC Reductions (`splitK = 1` vs Arbitrary Split-K Trees) -/

def macSum : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => w * x + macSum rest

def macFoldAux (acc : Int) : List (Int × Int) → Int
  | [] => acc
  | (w, x) :: rest => macFoldAux (acc + w * x) rest

/-- Sequential `splitK = 1` MAC accumulator matching hardware sequential multiply-accumulate. -/
def macSplitK1 (xs : List (Int × Int)) : Int :=
  macFoldAux 0 xs

/-- Split a list into two halves by alternating even/odd lanes (models 2-way split-K / systolic banking). -/
def splitEvenOdd : List (Int × Int) → List (Int × Int) × List (Int × Int)
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitEvenOdd rest
    (a :: p.1, b :: p.2)

/-- 2-way split-K tree reduction. -/
def macSplitK2 (xs : List (Int × Int)) : Int :=
  let p := splitEvenOdd xs
  macSplitK1 p.1 + macSplitK1 p.2

/-- 4-way split-K tree reduction. -/
def macSplitK4 (xs : List (Int × Int)) : Int :=
  let p := splitEvenOdd xs
  macSplitK2 p.1 + macSplitK2 p.2

/-- 8-way split-K tree reduction (matches GPU small-batch decode `split-K = 8`). -/
def macSplitK8 (xs : List (Int × Int)) : Int :=
  let p := splitEvenOdd xs
  macSplitK4 p.1 + macSplitK4 p.2

/-- Arbitrary binary reduction tree over widened `Int64` products. -/
inductive MacTree where
  | empty
  | leaf (w x : Int)
  | node (l r : MacTree)

def MacTree.flatten : MacTree → List (Int × Int)
  | .empty => []
  | .leaf w x => [(w, x)]
  | .node l r => l.flatten ++ r.flatten

def MacTree.eval : MacTree → Int
  | .empty => 0
  | .leaf w x => w * x
  | .node l r => l.eval + r.eval

/-! ### Part 3: Universally Quantified Pure-`CIC_0` Associativity & `0-ULP` Theorems -/

theorem macFoldAux_shift (acc : Int) : ∀ (xs : List (Int × Int)),
    macFoldAux acc xs = acc + macSum xs
  | [] => (int_add_zero acc).symm
  | (w, x) :: rest =>
    Eq.trans
      (macFoldAux_shift (acc + w * x) rest)
      (int_add_assoc acc (w * x) (macSum rest))

theorem macSplitK1_eq_macSum (xs : List (Int × Int)) :
    macSplitK1 xs = macSum xs :=
  Eq.trans (macFoldAux_shift 0 xs) (int_zero_add (macSum xs))

theorem macSum_append : ∀ (xs ys : List (Int × Int)),
    macSum (xs ++ ys) = macSum xs + macSum ys
  | [], ys => (int_zero_add (macSum ys)).symm
  | (w, x) :: rest, ys =>
    Eq.trans
      (congrArg (fun z => w * x + z) (macSum_append rest ys))
      (int_add_assoc (w * x) (macSum rest) (macSum ys)).symm

/-- Every arbitrary binary reduction tree over widened `Q4.11` MACs evaluates identically to sequential `macSplitK1`. -/
theorem macTree_eval_eq_splitK1 : ∀ (t : MacTree),
    t.eval = macSplitK1 t.flatten
  | .empty => rfl
  | .leaf w x => (int_zero_add (w * x)).symm
  | .node l r =>
    have hl : l.eval = macSum l.flatten := Eq.trans (macTree_eval_eq_splitK1 l) (macSplitK1_eq_macSum l.flatten)
    have hr : r.eval = macSum r.flatten := Eq.trans (macTree_eval_eq_splitK1 r) (macSplitK1_eq_macSum r.flatten)
    have hsum : l.eval + r.eval = macSum (l.flatten ++ r.flatten) :=
      Eq.trans (congrArg (fun a => a + r.eval) hl)
        (Eq.trans (congrArg (fun b => macSum l.flatten + b) hr)
          (macSum_append l.flatten r.flatten).symm)
    Eq.trans hsum (macSplitK1_eq_macSum (l.flatten ++ r.flatten)).symm

/-- Helper: `macSum` invariant under even/odd lane splitting (pure zero-axiom `int_add_assoc` + `int_add_comm`). -/
theorem macSum_splitEvenOdd : ∀ (xs : List (Int × Int)),
    macSum (splitEvenOdd xs).1 + macSum (splitEvenOdd xs).2 = macSum xs
  | [] => rfl
  | [(w, x)] => int_add_zero (w * x + 0)
  | (w1, x1) :: (w2, x2) :: rest =>
    let a := w1 * x1
    let b := w2 * x2
    let s1 := macSum (splitEvenOdd rest).1
    let s2 := macSum (splitEvenOdd rest).2
    have ih : s1 + s2 = macSum rest := macSum_splitEvenOdd rest
    have h1 : (a + s1) + (b + s2) = a + (s1 + (b + s2)) := int_add_assoc a s1 (b + s2)
    have h2 : s1 + (b + s2) = (s1 + b) + s2 := (int_add_assoc s1 b s2).symm
    have h3 : (s1 + b) + s2 = (b + s1) + s2 := congrArg (fun z => z + s2) (int_add_comm s1 b)
    have h4 : (b + s1) + s2 = b + (s1 + s2) := int_add_assoc b s1 s2
    have h5 : b + (s1 + s2) = b + macSum rest := congrArg (fun z => b + z) ih
    Eq.trans h1 (congrArg (fun z => a + z) (Eq.trans h2 (Eq.trans h3 (Eq.trans h4 h5))))

/-- **Headline `0-ULP` Split-K=2 Invariance**: `macSplitK2 xs = macSplitK1 xs` for ALL `xs`. -/
theorem q411_splitK2_eq_splitK1 (xs : List (Int × Int)) :
    macSplitK2 xs = macSplitK1 xs :=
  let p := splitEvenOdd xs
  have h1 : macSplitK1 p.1 + macSplitK1 p.2 = macSum p.1 + macSum p.2 :=
    Eq.trans (congrArg (fun a => a + macSplitK1 p.2) (macSplitK1_eq_macSum p.1))
             (congrArg (fun b => macSum p.1 + b) (macSplitK1_eq_macSum p.2))
  Eq.trans h1 (Eq.trans (macSum_splitEvenOdd xs) (macSplitK1_eq_macSum xs).symm)

/-- **Headline `0-ULP` Split-K=4 Invariance**: `macSplitK4 xs = macSplitK1 xs` for ALL `xs`. -/
theorem q411_splitK4_eq_splitK1 (xs : List (Int × Int)) :
    macSplitK4 xs = macSplitK1 xs :=
  let p := splitEvenOdd xs
  have h1 : macSplitK2 p.1 + macSplitK2 p.2 = macSplitK1 p.1 + macSplitK1 p.2 :=
    Eq.trans (congrArg (fun a => a + macSplitK2 p.2) (q411_splitK2_eq_splitK1 p.1))
             (congrArg (fun b => macSplitK1 p.1 + b) (q411_splitK2_eq_splitK1 p.2))
  Eq.trans h1 (q411_splitK2_eq_splitK1 xs)

/-- **Headline `0-ULP` Split-K=8 Invariance (`SOC-015`)**:
    For ALL vectors `xs` of arbitrary dimension, `split-K = 8` (small-batch decode) produces
    the EXACT bit-identical widened `Int64` accumulator AND finalized `Q4.11` output as `split-K = 1`. -/
theorem q411_splitK8_eq_splitK1 (xs : List (Int × Int)) :
    macSplitK8 xs = macSplitK1 xs ∧ finalizeQ411 (macSplitK8 xs) = finalizeQ411 (macSplitK1 xs) :=
  let p := splitEvenOdd xs
  have h1 : macSplitK4 p.1 + macSplitK4 p.2 = macSplitK1 p.1 + macSplitK1 p.2 :=
    Eq.trans (congrArg (fun a => a + macSplitK4 p.2) (q411_splitK4_eq_splitK1 p.1))
             (congrArg (fun b => macSplitK1 p.1 + b) (q411_splitK4_eq_splitK1 p.2))
  have hAcc : macSplitK8 xs = macSplitK1 xs := Eq.trans h1 (q411_splitK2_eq_splitK1 xs)
  ⟨hAcc, congrArg finalizeQ411 hAcc⟩

/-- Adjacent lane swap invariance: permuting systolic lanes changes the MAC sum by `0 ULP`. -/
theorem q411_mac_perm_swap (p q : Int × Int) (pre suf : List (Int × Int)) :
    macSplitK1 (pre ++ p :: q :: suf) = macSplitK1 (pre ++ q :: p :: suf) :=
  have hpair : p.1 * p.2 + (q.1 * q.2 + macSum suf) = q.1 * q.2 + (p.1 * p.2 + macSum suf) :=
    Eq.trans (int_add_assoc (p.1 * p.2) (q.1 * q.2) (macSum suf)).symm
      (Eq.trans (congrArg (fun z => z + macSum suf) (int_add_comm (p.1 * p.2) (q.1 * q.2)))
        (int_add_assoc (q.1 * q.2) (p.1 * p.2) (macSum suf)))
  have hfull : macSum (pre ++ p :: q :: suf) = macSum (pre ++ q :: p :: suf) :=
    Eq.trans (macSum_append pre (p :: q :: suf))
      (Eq.trans (congrArg (fun z => macSum pre + z) hpair)
        (macSum_append pre (q :: p :: suf)).symm)
  Eq.trans (macSplitK1_eq_macSum (pre ++ p :: q :: suf))
    (Eq.trans hfull (macSplitK1_eq_macSum (pre ++ q :: p :: suf)).symm)

/-! ### Part 4: Universal Output Saturation & `Int64` Headroom Verification -/

private theorem intLeBool_of_not_intLtBool_min (x : Int) (h : intLtBool x Q411_MIN = false) :
    intLeBool Q411_MIN x = true := by
  unfold intLtBool at h
  unfold intLeBool
  rw [int_sub_antisymm x Q411_MIN]
  cases hd : Q411_MIN - x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rw [hd] at h; exact Bool.noConfusion h
  | negSucc k => rfl

private theorem intLeBool_of_not_intLtBool_max (x : Int) (h : intLtBool Q411_MAX x = false) :
    intLeBool x Q411_MAX = true := by
  unfold intLtBool at h
  unfold intLeBool
  rw [int_sub_antisymm Q411_MAX x]
  cases hd : x - Q411_MAX with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rw [hd] at h; exact Bool.noConfusion h
  | negSucc k => rfl

/-- **Universal Saturation Safety (`satQ411_in_range`)**:
    For EVERY integer `x : Int`, `satQ411 x` is guaranteed to lie inside `[-32768, 32767]`. -/
theorem satQ411_in_range (x : Int) : isQ411 (satQ411 x) = true := by
  unfold satQ411
  cases hlo : intLtBool x Q411_MIN with
  | true => rfl
  | false =>
    cases hhi : intLtBool Q411_MAX x with
    | true => rfl
    | false =>
      unfold bcond isQ411
      rw [intLeBool_of_not_intLtBool_min x hlo, intLeBool_of_not_intLtBool_max x hhi]
      rfl

/-- **Widened `Int64` Headroom Constants**:
    `4,096` times the largest `Q4.11 × Q4.11` product (`(-32768)^2 = 1,073,741,824`) is
    `4,398,046,511,104`, which is inside the `Int64` range, and so is its negative. This compares
    constants only. The bound for every list of at most `4,096` operand pairs is part of
    `PhysProofSoC.Q411Ir.ir_q411_tile_exact`. -/
theorem i64_headroom_4096_terms :
    intLtBool (4096 * (Q411_MIN * Q411_MIN)) I64_MAX = true ∧
    intLtBool I64_MIN (-(4096 * (Q411_MIN * Q411_MIN))) = true :=
  ⟨rfl, rfl⟩

/-! ### Part 5: Abstract Data-Oblivious 4-Cycle MAC Schedule -/

structure Q411CtrlOut where
  busy         : Bool
  stall        : Bool
  done         : Bool
  earlyExitEn  : Bool
  nextCycleCnt : Nat

/-- Abstract fixed 4-cycle MAC controller: control/timing outputs depend strictly on
    `(start, cycleCnt)` and NEVER inspect `(wOperand, xOperand)` (zero early-exit leakage).
    It is not a model of the circuit `pp_q411_mac_ctrl`. The circuit keeps `mac_busy = 1` in cycle 3
    and goes back to cycle 0 when `op_valid = 0`. Here `busy` is `false` in cycle 3, and `start` counts
    in cycle 0 only. -/
def q411MacCtrlStep (start : Bool) (cycleCnt : Nat) (_wOperand _xOperand : Int) : Q411CtrlOut :=
  match cycleCnt with
  | 0 =>
    bcond start
      { busy := true, stall := true, done := false, earlyExitEn := false, nextCycleCnt := 1 }
      { busy := false, stall := false, done := false, earlyExitEn := false, nextCycleCnt := 0 }
  | 1 => { busy := true, stall := true, done := false, earlyExitEn := false, nextCycleCnt := 2 }
  | 2 => { busy := true, stall := true, done := false, earlyExitEn := false, nextCycleCnt := 3 }
  | _ + 3 => { busy := false, stall := false, done := true, earlyExitEn := false, nextCycleCnt := 0 }

/-- **Data-Obliviousness of the Abstract Controller**:
    Control outputs `(busy, stall, done, earlyExitEn, nextCycleCnt)` are bit-identical for ANY two
    secret operand pairs `(w1, x1)` and `(w2, x2)` (including zero weights). -/
theorem q411_ctrl_operand_independent (start : Bool) (cyc : Nat) (w1 x1 w2 x2 : Int) :
    q411MacCtrlStep start cyc w1 x1 = q411MacCtrlStep start cyc w2 x2 :=
  rfl

theorem q411_ctrl_never_early_exits (start : Bool) (cyc : Nat) (w x : Int) :
    (q411MacCtrlStep start cyc w x).earlyExitEn = false := by
  cases cyc with
  | zero => cases start <;> rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => rfl

/-! ### Part 6: Constructive Refutation of All `4/4` Hardware Mutants (`Mutant12..Mutant15`) -/

def wrapI16 (v : Int) : Int :=
  let m := v % 65536
  bcond (intLtBool 32767 m) (m - 65536) m

/-- Mutant M12 witness: `16.0 + 0.5 = 16.5` wraps to negative `-15.5` in an `Int16` accumulator. -/
def mutant12_i16_wrap_witness : List (Int × Int) := [(2048, 32767), (2048, 1024)]

/-- Mutant M13 witness: unclipped output `34816 > 32767` violates `Q4.11` bounds. -/
def mutant13_unclipped_acc : Int := 34816 * 2048

/-- Mutant M14: early-exit zero-weight multiplier leaks `w == 0` via `done = true` in cycle 0. -/
def mutant14_earlyExitCtrl (start : Bool) (cyc : Nat) (w x : Int) : Q411CtrlOut :=
  match w with
  | Int.ofNat 0 => { busy := false, stall := false, done := true, earlyExitEn := true, nextCycleCnt := 0 }
  | _ => q411MacCtrlStep start cyc w x

/-- Mutant M15: intermediate rounding inside split-K=2 leaves (`finalizeQ411` per partial sum). -/
def mutant15_splitK2_earlyRound (xs : List (Int × Int)) : Int :=
  let p := splitEvenOdd xs
  satQ411 (finalizeQ411 (macSplitK1 p.1) + finalizeQ411 (macSplitK1 p.2))

def mutant15_splitK_drift_witness : List (Int × Int) := [(1024, 1), (1024, 1)]

theorem soc015_all_four_mutants_refuted :
    (intLtBool (wrapI16 (edivFloor2048 (macSplitK1 mutant12_i16_wrap_witness))) 0 = true ∧
     intLtBool 0 (finalizeQ411 (macSplitK1 mutant12_i16_wrap_witness)) = true) ∧
    (isQ411 (edivFloor2048 mutant13_unclipped_acc) = false ∧
     isQ411 (finalizeQ411 mutant13_unclipped_acc) = true) ∧
    ((mutant14_earlyExitCtrl true 0 0 1234).done = true ∧
     (mutant14_earlyExitCtrl true 0 2048 1234).done = false) ∧
    (finalizeQ411 (macSplitK1 mutant15_splitK_drift_witness) = 1 ∧
     mutant15_splitK2_earlyRound mutant15_splitK_drift_witness = 0) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **Unified Pure-`CIC_0` `SOC-015` Headline Bundle (`soc_q411_mac_tile_cic0`)**:
    0 axioms, 0 `Quot`, 0 `opaque`, 0 `sorry`, 0 `bv_decide`. -/
theorem soc015_q411_mac_tile_headline_bundle
    (xs : List (Int × Int)) (t : MacTree) (x : Int)
    (start : Bool) (cyc : Nat) (w1 x1 w2 x2 : Int) :
    (macSplitK8 xs = macSplitK1 xs ∧ finalizeQ411 (macSplitK8 xs) = finalizeQ411 (macSplitK1 xs)) ∧
    t.eval = macSplitK1 t.flatten ∧
    isQ411 (satQ411 x) = true ∧
    (intLtBool (4096 * (Q411_MIN * Q411_MIN)) I64_MAX = true) ∧
    q411MacCtrlStep start cyc w1 x1 = q411MacCtrlStep start cyc w2 x2 ∧
    (q411MacCtrlStep start cyc w1 x1).earlyExitEn = false ∧
    (finalizeQ411 (macSplitK1 mutant15_splitK_drift_witness) = 1 ∧
     mutant15_splitK2_earlyRound mutant15_splitK_drift_witness = 0) :=
  ⟨q411_splitK8_eq_splitK1 xs,
   macTree_eval_eq_splitK1 t,
   satQ411_in_range x,
   rfl,
   q411_ctrl_operand_independent start cyc w1 x1 w2 x2,
   q411_ctrl_never_early_exits start cyc w1 x1,
   ⟨rfl, rfl⟩⟩

end PhysProofSoC.Q411MacTile
