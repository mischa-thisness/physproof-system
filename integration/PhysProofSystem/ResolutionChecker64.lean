import Init

/-!
# PhysProofSystem.ResolutionChecker64 — 64-Variable Bitmask Resolution Proof Checker (Specification & Soundness)

Zero-Mathlib (`import Init` only) formal specification and soundness contract for a fixed-width,
64-variable propositional resolution proof checker made to run on `PhysProofSoC.Core64`, a processor model
that is proved to follow our RISC-V model (`PhysProofSystem.ResolutionCore64`).

How this relates to existing modules (no duplication):
- `PhysProofSoC.Lrat0` formalizes pure-`CIC_0` LRAT (RUP + `Add`/`Delete`) over unbounded
  `List Lit0` clauses for `stage0-lrat-check`.
- `PhysProofOS.Stage0LratValidation` is a design study of branchless RV64 primitives for an LRAT
  inner loop.
- `PhysProofSystem.ResolutionChecker64` (this module) specifies a 2×64-bit-word bitmask
  resolution checker (`Clause64 := (pos, neg : BitVec 64)`, `ResStep64 := (i, j, v : Nat)`) whose
  append-only clause table and 64-bit bitwise resolvent map 1-to-1 onto RV64IM registers and
  little-endian DRAM doublewords.

Resolution rule & tautology safety:
For parent clauses `c1 = (p1, n1)`, `c2 = (p2, n2)` and pivot `v < 64` with `mask = 1#64 <<< v`,
after verifying `v < 64`, `i < table.size`, `j < table.size`, `(c1.pos &&& mask) ≠ 0`, and
`(c2.neg &&& mask) ≠ 0`, the resolvent is:
  `res.pos = (c1.pos &&& ~~~mask) ||| c2.pos`
  `res.neg = c1.neg ||| (c2.neg &&& ~~~mask)`
Clearing bit `v` ONLY from `c1.pos` and `c2.neg` (never from `c1.neg` or `c2.pos`) preserves
soundness unconditionally, even when `c1` or `c2` is tautological or `i = j`.

What this module does NOT claim:
- Completeness of resolution or any SAT solver; only universal soundness of `checkResolution64`.
- Formulas with more than 64 boolean variables (`Fin 64`).
- RV64IM machine code, `Stage3Isa` execution, or `Core64` RTL: those are in `PhysProofSystem.ResolutionCore64`.
-/

namespace PhysProofSystem.ResolutionChecker64

/-! ### Part 1: 64-Variable Bitmask Clauses, Semantics & Resolution Steps -/

/-- A propositional clause over at most 64 boolean variables (`0..63`), stored as two 64-bit
    literal bitmasks matching a 16-byte little-endian DRAM record `(pos, neg)` on RV64IM.
    Bit `v` of `pos` represents literal `+x_v`; bit `v` of `neg` represents literal `¬x_v`. -/
structure Clause64 where
  pos : BitVec 64
  neg : BitVec 64
  deriving DecidableEq, Repr

/-- The empty clause `□ = (0, 0)`, unsatisfiable under every truth assignment. -/
def Clause64.empty : Clause64 :=
  { pos := 0#64, neg := 0#64 }

/-- Computable emptiness test on a `Clause64`. -/
def Clause64.isEmpty (c : Clause64) : Bool :=
  (c.pos == 0#64) && (c.neg == 0#64)

/-- Bitmask with only bit `v` set (`1#64 <<< v`). -/
def varMask (v : Nat) : BitVec 64 :=
  1#64 <<< v

/-- Positive unit clause `(x_v)`. -/
def posLitClause (v : Nat) : Clause64 :=
  { pos := varMask v, neg := 0#64 }

/-- Negative unit clause `(¬x_v)`. -/
def negLitClause (v : Nat) : Clause64 :=
  { pos := 0#64, neg := varMask v }

/-- A clause `(pos, neg)` is satisfied by a 64-bit truth assignment `α : BitVec 64` (where bit `v`
    is the boolean value of variable `v : Fin 64`) iff some variable `v : Fin 64` occurs positively
    with `α[v] = true` or negatively with `α[v] = false`. -/
def ClauseSat (α : BitVec 64) (c : Clause64) : Prop :=
  ∃ v : Fin 64,
    (c.pos.getLsbD v.val = true ∧ α.getLsbD v.val = true) ∨
    (c.neg.getLsbD v.val = true ∧ α.getLsbD v.val = false)

/-- Word-parallel bitwise clause-satisfaction check equivalent to `ClauseSat`. -/
def clauseSatBitwise (α : BitVec 64) (c : Clause64) : Bool :=
  ((c.pos &&& α) != 0#64) || ((c.neg &&& ~~~α) != 0#64)

/-- A CNF formula (array of 64-variable clauses) is satisfiable iff some truth assignment
    `α : BitVec 64` satisfies every clause in the formula. -/
def FormulaSat (formula : Array Clause64) : Prop :=
  ∃ α : BitVec 64, ∀ c ∈ formula, ClauseSat α c

/-- One binary resolution step `(i, j, v)` matching a 24-byte (`3 × u64`) RV64IM step record:
    resolve `table[i]` (containing `+x_v`) with `table[j]` (containing `¬x_v`) on pivot `v < 64`. -/
structure ResStep64 where
  i : Nat
  j : Nat
  v : Nat
  deriving DecidableEq, Repr

/-! ### Part 2: Computable Append-Only Resolution Proof Checker -/

/-- Bitwise resolvent of `c1` (positive pivot `v`) and `c2` (negative pivot `v`).
    Only bit `v` of `c1.pos` and bit `v` of `c2.neg` are cleared so tautological clauses
    and self-resolution (`i = j`) can never cancel both polarities unsoundly. -/
def resolveClause64 (c1 c2 : Clause64) (v : Nat) : Clause64 :=
  let mask : BitVec 64 := varMask v
  { pos := (c1.pos &&& ~~~mask) ||| c2.pos
    neg := c1.neg ||| (c2.neg &&& ~~~mask) }

/-- Validate and execute one resolution step, appending the resolvent without modifying any
    earlier entry of `table`. Rejects (`none`) on `v ≥ 64`, out-of-bounds `i` or `j`, or
    missing pivot polarity (`+x_v` in `table[i]` and `¬x_v` in `table[j]`). -/
def stepResolution64 (table : Array Clause64) (s : ResStep64) : Option (Array Clause64) :=
  if _hv : s.v < 64 then
    if hi : s.i < table.size then
      if hj : s.j < table.size then
        let c1 := table[s.i]
        let c2 := table[s.j]
        let mask : BitVec 64 := varMask s.v
        if ((c1.pos &&& mask) != 0#64) && ((c2.neg &&& mask) != 0#64) then
          some (table.push (resolveClause64 c1 c2 s.v))
        else
          none
      else
        none
    else
      none
  else
    none

/-- Replay a list of resolution steps starting from `table`, failing closed on the first
    invalid step. -/
def runResolution64 (table : Array Clause64) : List ResStep64 → Option (Array Clause64)
  | [] => some table
  | s :: rest =>
    match stepResolution64 table s with
    | none => none
    | some table' => runResolution64 table' rest

/-- Top-level computable 64-variable resolution proof checker.
    Returns `true` iff every step in `steps` is valid starting from `formula` and the final
    clause in the resulting table is the empty clause `(0, 0)`. -/
def checkResolution64 (formula : Array Clause64) (steps : List ResStep64) : Bool :=
  match runResolution64 formula steps with
  | none => false
  | some table =>
    if h : 0 < table.size then
      (table[table.size - 1]'(Nat.sub_lt h Nat.zero_lt_one)).isEmpty
    else
      false

/-! ### Part 3: Concrete Witness & Negative-Control Fixtures -/

/-- Small 3-clause UNSAT formula: `(x_0) ∧ (¬x_0 ∨ x_1) ∧ (¬x_1)`. -/
def unsatFormula3 : Array Clause64 :=
  #[posLitClause 0, { pos := varMask 1, neg := varMask 0 }, negLitClause 1]

/-- Valid 2-step resolution refutation of `unsatFormula3`:
    step 0 resolves `(x_0)` and `(¬x_0 ∨ x_1)` on `x_0` to get `(x_1)` at index 3;
    step 1 resolves `(x_1)` and `(¬x_1)` on `x_1` to get `□` at index 4. -/
def unsatSteps3 : List ResStep64 :=
  [{ i := 0, j := 1, v := 0 }, { i := 3, j := 2, v := 1 }]

/-- High-bit boundary UNSAT formula on variable 63 (bit 63 = sign bit of 64-bit word):
    `(x_63) ∧ (¬x_63)`. -/
def unsatFormulaBit63 : Array Clause64 :=
  #[posLitClause 63, negLitClause 63]

/-- Valid 1-step resolution refutation of `unsatFormulaBit63` on pivot `v = 63`. -/
def unsatStepsBit63 : List ResStep64 :=
  [{ i := 0, j := 1, v := 63 }]

/-- Concrete SAT formula: `(x_0 ∨ x_1)`. -/
def satFormula2 : Array Clause64 :=
  #[{ pos := varMask 0 ||| varMask 1, neg := 0#64 }]

/-- Tautological 1-clause SAT formula `(x_0 ∨ ¬x_0)`. -/
def tautologyFormula : Array Clause64 :=
  #[{ pos := varMask 0, neg := varMask 0 }]

/-- Negative control: out-of-bounds first parent index (`i = 3 = unsatFormula3.size`). -/
def oobIndexSteps : List ResStep64 :=
  [{ i := 3, j := 1, v := 0 }, { i := 3, j := 2, v := 1 }]

/-- Negative control: out-of-bounds second parent index (`j = 3 = unsatFormula3.size`). -/
def oobSecondIndexSteps : List ResStep64 :=
  [{ i := 0, j := 3, v := 0 }]

/-- Negative control: invalid pivot `v = 64` (tests rejection against modulo-64 shift wraparound
    on `#[posLitClause 0, negLitClause 0]`). -/
def invalidPivotFormula : Array Clause64 :=
  #[posLitClause 0, negLitClause 0]

/-- Negative control step with out-of-range pivot `v = 64`. -/
def invalidPivotSteps : List ResStep64 :=
  [{ i := 0, j := 1, v := 64 }]

/-- Negative control: 1-bit flip on step 1's pivot of `unsatSteps3` (`v = 1` mutated to `v = 0`). -/
def flippedPivotSteps3 : List ResStep64 :=
  [{ i := 0, j := 1, v := 0 }, { i := 3, j := 2, v := 0 }]

/-- Negative control: swapped parent order on step 0 of `unsatSteps3` (wrong pivot polarity). -/
def swappedPolaritySteps3 : List ResStep64 :=
  [{ i := 1, j := 0, v := 0 }, { i := 3, j := 2, v := 1 }]

/-- Negative control: valid positive pivot `+x_0` in `table[0]` but missing negative pivot `¬x_0`
    in `table[0]` (kills `&&` → `||` polarity-check mutants in `stepResolution64`). -/
def missingNegPivotSteps3 : List ResStep64 :=
  [{ i := 0, j := 0, v := 0 }]

/-- Negative control: missing positive pivot `+x_0` in `table[1]` but valid negative pivot `¬x_0`
    in `table[1]` (kills `&&` → `||` polarity-check mutants in `stepResolution64`). -/
def missingPosPivotSteps3 : List ResStep64 :=
  [{ i := 1, j := 1, v := 0 }]

/-- Negative control: valid resolution prefix of `unsatSteps3` that stops before deriving `□`. -/
def truncatedSteps3 : List ResStep64 :=
  [{ i := 0, j := 1, v := 0 }]

/-- Negative control: resolving the tautology `(x_0 ∨ ¬x_0)` with itself on `x_0`. -/
def tautologySelfSteps : List ResStep64 :=
  [{ i := 0, j := 0, v := 0 }]

/-! ### Part 4: Headline Soundness Theorem & Bundled Controls -/

private theorem eq_empty_of_isEmpty (c : Clause64) (h : c.isEmpty = true) :
    c.pos = 0#64 ∧ c.neg = 0#64 := by
  unfold Clause64.isEmpty at h
  cases hp : (c.pos == 0#64)
  · rw [hp] at h; exact Bool.noConfusion h
  · cases hn : (c.neg == 0#64)
    · rw [hp, hn] at h; exact Bool.noConfusion h
    · exact ⟨eq_of_beq hp, eq_of_beq hn⟩

private theorem exists_bit_true_or_all_false (x : BitVec 64) :
    ∀ k : Nat, k ≤ 64 →
      (∃ v : Fin 64, v.val < k ∧ x.getLsbD v.val = true) ∨
      (∀ j : Nat, j < k → x.getLsbD j = false)
  | 0, _ => Or.inr (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
  | k + 1, hk =>
    match exists_bit_true_or_all_false x k (Nat.le_of_succ_le hk) with
    | Or.inl ⟨v, hvk, hv⟩ => Or.inl ⟨v, Nat.lt_succ_of_lt hvk, hv⟩
    | Or.inr hall =>
      match hb : x.getLsbD k with
      | true => Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hb⟩
      | false =>
        Or.inr fun j hj =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
          | Or.inl heq => heq ▸ hb
          | Or.inr hlt => hall j hlt

private theorem bne_zero_iff_exists_getLsbD (x : BitVec 64) :
    (x != 0#64) = true ↔ ∃ v : Fin 64, x.getLsbD v.val = true := by
  constructor
  · intro h
    match exists_bit_true_or_all_false x 64 (Nat.le_refl 64) with
    | Or.inl ⟨v, _, hv⟩ => exact ⟨v, hv⟩
    | Or.inr hall =>
      have hx : x = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [hall i hi, BitVec.getLsbD_zero]
      rw [hx] at h
      exact Bool.noConfusion h
  · intro ⟨v, hv⟩
    change (!(x == 0#64)) = true
    cases heq : (x == 0#64)
    · rfl
    · have hx : x = 0#64 := eq_of_beq heq
      rw [hx, BitVec.getLsbD_zero] at hv
      exact Bool.noConfusion hv

private theorem clauseSat_iff_bitwise (α : BitVec 64) (c : Clause64) :
    ClauseSat α c ↔ clauseSatBitwise α c = true := by
  unfold ClauseSat clauseSatBitwise
  constructor
  · intro ⟨v, hv⟩
    cases hv with
    | inl hpos =>
      have h1 : ((c.pos &&& α) != 0#64) = true :=
        (bne_zero_iff_exists_getLsbD (c.pos &&& α)).mpr ⟨v, by
          rw [BitVec.getLsbD_and, hpos.1, hpos.2]; rfl⟩
      rw [h1]; rfl
    | inr hneg =>
      have h2 : ((c.neg &&& ~~~α) != 0#64) = true :=
        (bne_zero_iff_exists_getLsbD (c.neg &&& ~~~α)).mpr ⟨v, by
          rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hneg.1, hneg.2, decide_eq_true v.isLt]; rfl⟩
      rw [h2]; cases ((c.pos &&& α) != 0#64) <;> rfl
  · intro h
    cases h1 : ((c.pos &&& α) != 0#64)
    · rw [h1] at h
      have h2 : ((c.neg &&& ~~~α) != 0#64) = true := h
      have ⟨v, hv⟩ := (bne_zero_iff_exists_getLsbD (c.neg &&& ~~~α)).mp h2
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not] at hv
      have hv_lt : decide (v.val < 64) = true := decide_eq_true v.isLt
      rw [hv_lt] at hv
      cases hn : c.neg.getLsbD v.val
      · rw [hn] at hv; exact Bool.noConfusion hv
      · cases ha : α.getLsbD v.val
        · exact ⟨v, Or.inr ⟨hn, ha⟩⟩
        · rw [hn, ha] at hv; exact Bool.noConfusion hv
    · have ⟨v, hv⟩ := (bne_zero_iff_exists_getLsbD (c.pos &&& α)).mp h1
      rw [BitVec.getLsbD_and] at hv
      cases hp : c.pos.getLsbD v.val
      · rw [hp] at hv; exact Bool.noConfusion hv
      · cases ha : α.getLsbD v.val
        · rw [hp, ha] at hv; exact Bool.noConfusion hv
        · exact ⟨v, Or.inl ⟨hp, ha⟩⟩

private theorem varMask_getLsbD_ne (v k : Nat) (hk : k < 64) (hne : k ≠ v) :
    (varMask v).getLsbD k = false := by
  unfold varMask
  rw [BitVec.getLsbD_shiftLeft]
  cases hlt : decide (k < v)
  · have hnotlt : ¬ k < v := of_decide_eq_false hlt
    have hpos : 0 < k - v :=
      Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnotlt) (Ne.symm hne))
    have h1 : (1#64).getLsbD (k - v) = false := by
      rw [BitVec.getLsbD_ofNat]
      cases hm : (k - v) with
      | zero => exact False.elim (Nat.ne_of_gt hpos hm)
      | succ d =>
        have ht : Nat.testBit 1 (d + 1) = false := by
          rw [Nat.testBit_succ]
          exact Nat.zero_testBit d
        rw [ht]
        cases decide (d + 1 < 64) <;> rfl
    rw [h1]
    cases decide (k < 64) <;> rfl
  · rw [decide_eq_true hk]
    rfl

private theorem not_varMask_getLsbD_ne (v k : Nat) (hk : k < 64) (hne : k ≠ v) :
    (~~~varMask v).getLsbD k = true := by
  rw [BitVec.getLsbD_not, varMask_getLsbD_ne v k hk hne]
  rw [decide_eq_true hk]
  rfl

private theorem resolveClause64_sound (α : BitVec 64) (c1 c2 : Clause64) (v : Nat)
    (h1 : ClauseSat α c1) (h2 : ClauseSat α c2) :
    ClauseSat α (resolveClause64 c1 c2 v) := by
  cases hα : α.getLsbD v
  · have ⟨w, hw⟩ := h1
    refine ⟨w, ?_⟩
    cases hw with
    | inl hpos =>
      left
      refine ⟨?_, hpos.2⟩
      have hne : w.val ≠ v := fun heq => by
        rw [heq, hα] at hpos
        exact Bool.noConfusion hpos.2
      dsimp only [resolveClause64]
      rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hpos.1, not_varMask_getLsbD_ne v w.val w.isLt hne]
      rfl
    | inr hneg =>
      right
      refine ⟨?_, hneg.2⟩
      dsimp only [resolveClause64]
      rw [BitVec.getLsbD_or, hneg.1]
      rfl
  · have ⟨w, hw⟩ := h2
    refine ⟨w, ?_⟩
    cases hw with
    | inl hpos =>
      left
      refine ⟨?_, hpos.2⟩
      dsimp only [resolveClause64]
      rw [BitVec.getLsbD_or, hpos.1]
      cases ((c1.pos &&& ~~~varMask v).getLsbD w.val) <;> rfl
    | inr hneg =>
      right
      refine ⟨?_, hneg.2⟩
      have hne : w.val ≠ v := fun heq => by
        rw [heq, hα] at hneg
        exact Bool.noConfusion hneg.2
      dsimp only [resolveClause64]
      rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hneg.1, not_varMask_getLsbD_ne v w.val w.isLt hne]
      cases (c1.neg.getLsbD w.val) <;> rfl

private theorem stepResolution64_preserves (α : BitVec 64) (table table' : Array Clause64)
    (s : ResStep64) (hSat : ∀ c ∈ table, ClauseSat α c)
    (hStep : stepResolution64 table s = some table') :
    ∀ c ∈ table', ClauseSat α c := by
  unfold stepResolution64 at hStep
  split at hStep
  · split at hStep
    · rename_i hi
      split at hStep
      · rename_i hj
        dsimp only at hStep
        split at hStep
        · injection hStep with hEq
          intro c hc
          rw [← hEq] at hc
          cases Array.mem_push.mp hc with
          | inl hmem => exact hSat c hmem
          | inr hnew =>
            rw [hnew]
            exact resolveClause64_sound α table[s.i] table[s.j] s.v
              (hSat _ (Array.getElem_mem hi))
              (hSat _ (Array.getElem_mem hj))
        · cases hStep
      · cases hStep
    · cases hStep
  · cases hStep

private theorem runResolution64_preserves (α : BitVec 64) :
    ∀ (steps : List ResStep64) (table table' : Array Clause64),
      (∀ c ∈ table, ClauseSat α c) →
      runResolution64 table steps = some table' →
      ∀ c ∈ table', ClauseSat α c
  | [], table, table', hSat, hRun => by
    injection hRun with hEq
    exact hEq ▸ hSat
  | s :: rest, table, table', hSat, hRun => by
    dsimp only [runResolution64] at hRun
    cases hStep : stepResolution64 table s with
    | none => rw [hStep] at hRun; cases hRun
    | some mid =>
      rw [hStep] at hRun
      exact runResolution64_preserves α rest mid table'
        (stepResolution64_preserves α table mid s hSat hStep) hRun

private theorem not_clauseSat_of_isEmpty (α : BitVec 64) (c : Clause64)
    (h : c.isEmpty = true) : ¬ ClauseSat α c := by
  have ⟨hpos, hneg⟩ := eq_empty_of_isEmpty c h
  intro ⟨v, hv⟩
  cases hv with
  | inl hp =>
    rw [hpos, BitVec.getLsbD_zero] at hp
    exact Bool.noConfusion hp.1
  | inr hn =>
    rw [hneg, BitVec.getLsbD_zero] at hn
    exact Bool.noConfusion hn.1

private theorem list_sat_or_falsified (α : BitVec 64) :
    ∀ l : List Clause64,
      (∃ c ∈ l, ¬ ClauseSat α c) ∨ (∀ c ∈ l, ClauseSat α c)
  | [] => Or.inr (fun _ h => nomatch h)
  | c :: cs =>
    match hb : clauseSatBitwise α c with
    | false =>
      Or.inl ⟨c, List.mem_cons_self, fun hsat =>
        Bool.noConfusion (hb.symm.trans ((clauseSat_iff_bitwise α c).mp hsat))⟩
    | true =>
      match list_sat_or_falsified α cs with
      | Or.inl ⟨c', hc', hnsat⟩ => Or.inl ⟨c', List.mem_cons_of_mem c hc', hnsat⟩
      | Or.inr hall =>
        Or.inr fun x hx =>
          match List.mem_cons.mp hx with
          | Or.inl heq => heq ▸ (clauseSat_iff_bitwise α c).mpr hb
          | Or.inr hmem => hall x hmem

/-- **Main Theorem 1 (`checkResolution64_sound`):**
    For EVERY 64-variable CNF `formula` and EVERY step list `steps` (including arbitrary
    out-of-bounds, malformed, or self-referencing steps), if `checkResolution64 formula steps = true`,
    then `formula` is unsatisfiable (`¬ FormulaSat formula`) and every truth assignment
    `α : BitVec 64` falsifies at least one clause `c ∈ formula`. -/
theorem checkResolution64_sound (formula : Array Clause64) (steps : List ResStep64)
    (hOk : checkResolution64 formula steps = true) :
    ¬ FormulaSat formula ∧ ∀ α : BitVec 64, ∃ c ∈ formula, ¬ ClauseSat α c := by
  unfold checkResolution64 at hOk
  cases hRun : runResolution64 formula steps with
  | none =>
    rw [hRun] at hOk
    exact Bool.noConfusion hOk
  | some table =>
    rw [hRun] at hOk
    dsimp only at hOk
    split at hOk
    · rename_i hPos
      have hUnsat : ¬ FormulaSat formula := fun ⟨α, hα⟩ =>
        not_clauseSat_of_isEmpty α (table[table.size - 1]'(Nat.sub_lt hPos Nat.zero_lt_one)) hOk
          (runResolution64_preserves α steps formula table hα hRun _
            (Array.getElem_mem (Nat.sub_lt hPos Nat.zero_lt_one)))
      refine ⟨hUnsat, fun α => ?_⟩
      match list_sat_or_falsified α formula.toList with
      | Or.inl ⟨c, hc, hnsat⟩ => exact ⟨c, Array.mem_def.mpr hc, hnsat⟩
      | Or.inr hall => exact False.elim (hUnsat ⟨α, fun c hc => hall c (Array.mem_def.mp hc)⟩)
    · exact Bool.noConfusion hOk

private theorem checkResolution64_eq_false_of_sat (formula : Array Clause64)
    (hSat : FormulaSat formula) (steps : List ResStep64) :
    checkResolution64 formula steps = false := by
  cases h : checkResolution64 formula steps with
  | false => rfl
  | true => exact False.elim ((checkResolution64_sound formula steps h).1 hSat)

private theorem satFormula2_sat : FormulaSat satFormula2 := by
  refine ⟨1#64, fun c hc => ?_⟩
  have hmem : c ∈ satFormula2.toList := Array.mem_def.mp hc
  cases List.mem_cons.mp hmem with
  | inl heq =>
    rw [heq]
    exact ⟨⟨0, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩
  | inr hnil => exact False.elim (nomatch hnil)

private theorem emptyFormula_sat : FormulaSat #[] :=
  ⟨0#64, fun _ hc => nomatch (Array.mem_def.mp hc)⟩

private theorem tautologyFormula_sat : FormulaSat tautologyFormula := by
  refine ⟨1#64, fun c hc => ?_⟩
  have hmem : c ∈ tautologyFormula.toList := Array.mem_def.mp hc
  cases List.mem_cons.mp hmem with
  | inl heq =>
    rw [heq]
    exact ⟨⟨0, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩
  | inr hnil => exact False.elim (nomatch hnil)

/-- **Main Theorem 2 (`resolutionChecker64_controls`):**
    Bundled semantic equivalence, positive UNSAT witnesses, SAT non-refutability guards, and
    negative controls:
    1. Exact equivalence between variable-quantified `ClauseSat` and word-parallel `clauseSatBitwise`.
    2. Concrete UNSAT witness `unsatFormula3` (`(x_0) ∧ (¬x_0 ∨ x_1) ∧ (¬x_1)`) and high-bit
       boundary witness `unsatFormulaBit63` (`v = 63`) are accepted by `checkResolution64`
       (and therefore unsatisfiable).
    3. Concrete SAT formula `satFormula2` (`(x_0 ∨ x_1)`), empty formula `#[]`, and tautology
       `tautologyFormula` are satisfiable and rejected on EVERY proof list `steps`.
    4. Boundary & fault-injection controls fail closed (`runResolution64 = none` and
       `checkResolution64 = false` on invalid steps; `checkResolution64 = false` on valid
       non-refuting prefixes): out-of-bounds parent indices (`i = table.size` and
       `j = table.size`), invalid pivot (`v = 64`), flipped step pivot, swapped parent polarity,
       one-sided missing negative/positive pivot polarity, truncated proof missing `□`, and
       tautology self-resolution. -/
theorem resolutionChecker64_controls :
    (∀ (α : BitVec 64) (c : Clause64), ClauseSat α c ↔ clauseSatBitwise α c = true) ∧
    (checkResolution64 unsatFormula3 unsatSteps3 = true ∧ ¬ FormulaSat unsatFormula3) ∧
    (checkResolution64 unsatFormulaBit63 unsatStepsBit63 = true ∧ ¬ FormulaSat unsatFormulaBit63) ∧
    (FormulaSat satFormula2 ∧ ∀ steps : List ResStep64, checkResolution64 satFormula2 steps = false) ∧
    (FormulaSat #[] ∧ ∀ steps : List ResStep64, checkResolution64 #[] steps = false) ∧
    (FormulaSat tautologyFormula ∧
      checkResolution64 tautologyFormula tautologySelfSteps = false ∧
      ∀ steps : List ResStep64, checkResolution64 tautologyFormula steps = false) ∧
    (runResolution64 unsatFormula3 oobIndexSteps = none ∧
      checkResolution64 unsatFormula3 oobIndexSteps = false) ∧
    (runResolution64 unsatFormula3 oobSecondIndexSteps = none ∧
      checkResolution64 unsatFormula3 oobSecondIndexSteps = false) ∧
    (runResolution64 invalidPivotFormula invalidPivotSteps = none ∧
      checkResolution64 invalidPivotFormula invalidPivotSteps = false) ∧
    (runResolution64 unsatFormula3 flippedPivotSteps3 = none ∧
      checkResolution64 unsatFormula3 flippedPivotSteps3 = false) ∧
    (runResolution64 unsatFormula3 swappedPolaritySteps3 = none ∧
      checkResolution64 unsatFormula3 swappedPolaritySteps3 = false) ∧
    (runResolution64 unsatFormula3 missingNegPivotSteps3 = none ∧
      checkResolution64 unsatFormula3 missingNegPivotSteps3 = false) ∧
    (runResolution64 unsatFormula3 missingPosPivotSteps3 = none ∧
      checkResolution64 unsatFormula3 missingPosPivotSteps3 = false) ∧
    checkResolution64 unsatFormula3 truncatedSteps3 = false := by
  have hUnsat3 : checkResolution64 unsatFormula3 unsatSteps3 = true := by decide
  have hUnsat63 : checkResolution64 unsatFormulaBit63 unsatStepsBit63 = true := by decide
  refine ⟨clauseSat_iff_bitwise,
    ⟨hUnsat3, (checkResolution64_sound unsatFormula3 unsatSteps3 hUnsat3).1⟩,
    ⟨hUnsat63, (checkResolution64_sound unsatFormulaBit63 unsatStepsBit63 hUnsat63).1⟩,
    ⟨satFormula2_sat, checkResolution64_eq_false_of_sat satFormula2 satFormula2_sat⟩,
    ⟨emptyFormula_sat, checkResolution64_eq_false_of_sat #[] emptyFormula_sat⟩,
    ⟨tautologyFormula_sat, by decide,
      checkResolution64_eq_false_of_sat tautologyFormula tautologyFormula_sat⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    by decide⟩

end PhysProofSystem.ResolutionChecker64
