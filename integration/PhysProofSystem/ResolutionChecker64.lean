import Init

/-!
# PhysProofSystem.ResolutionChecker64 — 64-Variable Bitmask Resolution Proof Checker (Specification & Soundness)

Zero-Mathlib (`import Init` only) formal specification and soundness contract for a fixed-width,
64-variable propositional resolution proof checker designed to compile directly onto the verified
RV64IM processor `PhysProofSoC.Core64` in `CHIP-2b`.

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
- RV64IM machine code, `Stage3Isa` execution, or `Core64` RTL verification (deferred to `CHIP-2b`).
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

/-- **Main Theorem 1 (`checkResolution64_sound`):**
    For EVERY 64-variable CNF `formula` and EVERY step list `steps` (including arbitrary
    out-of-bounds, malformed, or self-referencing steps), if `checkResolution64 formula steps = true`,
    then `formula` is unsatisfiable (`¬ FormulaSat formula`) and every truth assignment
    `α : BitVec 64` falsifies at least one clause `c ∈ formula`. -/
theorem checkResolution64_sound (formula : Array Clause64) (steps : List ResStep64)
    (hOk : checkResolution64 formula steps = true) :
    ¬ FormulaSat formula ∧ ∀ α : BitVec 64, ∃ c ∈ formula, ¬ ClauseSat α c := by
  sorry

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
  sorry

end PhysProofSystem.ResolutionChecker64
