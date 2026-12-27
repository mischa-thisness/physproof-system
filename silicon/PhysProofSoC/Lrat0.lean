import Init

/-!
# PhysProofSoC.Lrat0 — Pure-`CIC_0` Formalization of Verified Metal's `stage0-lrat-check` & `VCG -> CNF` Gate

Strictly pure Calculus of Inductive Constructions (`CIC_0`):
- `import Init` ONLY
- ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `Quot.lift`, ZERO `opaque`, ZERO `sorry`
- ZERO `BitVec`, ZERO `String`, ZERO `ofReduceBool`, ZERO `native_decide`

Bridges [`verified-metal`](https://github.com/mischa-thisness/verified-metal)'s `#![no_std]` zero-heap
M-mode `Stage-0` admission pipeline (`stage0-lrat-check` + `vm_isa_rv64::stage0_vcg`) directly into
`physproof-system` (`Lean v4.37.0` `silicon/`):
1. **RUP + `Add`/`Delete` Proof Checker (`verifyLrat0`)**:
   Models `stage0-lrat-check/src/lib.rs` (`check_hint_lit`, `finish_hint`, `delete_active`,
   monotonic `Add` IDs, and empty-clause termination) and proves universal unsatisfiability
   soundness (`verifyLrat0_sound_unsat`) over all `v : Nat → Bool`. It is not an exact copy: the Rust
   checker also rejects tautological added clauses, literals out of range and capacity overruns, and
   the model scans lists, so its running time is not that of the Rust code.
2. **Stage-0 In-TCB `VCG -> CNF` Exact Clause-Binding Gate (`verifyStage0VcgLrat0`)**:
   Mirrors `verify_vmp_container_against_vcg_cnf_with_scratch` (`vmp.rs`) and proves universal
   soundness (`verifyStage0VcgLrat0_sound_unsat`), certifying the exact 6-obligation, 7-clause
   Stage-0 RV64IM VCG witness (`stage0KernelVcgWitness_verified`).
3. **4/4 Constructively Refuted Mutants (`lrat0_all_four_mutants_killed`)**:
   - `L1` Forged dummy-UNSAT CNF substitution (`[[+1], [-1]]` vs. 7-clause Stage-0 VCG CNF);
   - `L2` Non-unit / tampered RUP hint order (`HintNotUnit`);
   - `L3` Use-after-`Delete` clause reference (`InvalidHintClause`);
   - `L4` Valid RUP steps missing final empty clause `□` (`MissingEmptyClause`).
-/

namespace PhysProofSoC.Lrat0

/-! ### Pure `CIC_0` Equality & Boolean Combinators (Zero Typeclass / `propext` Overhead) -/

def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

theorem natEq_refl : ∀ (n : Nat), natEq n n = true
  | 0 => rfl
  | n + 1 => natEq_refl n

theorem eq_of_natEq_true : ∀ {a b : Nat}, natEq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (eq_of_natEq_true h)

def boolEq : Bool → Bool → Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

theorem eq_of_boolEq_true : ∀ {a b : Bool}, boolEq a b = true → a = b
  | false, false, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h
  | true, true, _ => rfl

theorem and_left_of_true : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_right_of_true : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

theorem or_elim_true : ∀ {a b : Bool}, (a || b) = true → (a = true ∨ b = true)
  | true, _, _ => Or.inl rfl
  | false, true, _ => Or.inr rfl
  | false, false, h => Bool.noConfusion h

/-! ### Literals, Clauses, CNFs & Truth Semantics -/

structure Lit0 where
  var : Nat
  neg : Bool

def negLit (l : Lit0) : Lit0 :=
  { var := l.var, neg := !l.neg }

def litEq (a b : Lit0) : Bool :=
  natEq a.var b.var && boolEq a.neg b.neg

theorem eq_of_litEq_true : ∀ {a b : Lit0}, litEq a b = true → a = b
  | ⟨va, na⟩, ⟨vb, nb⟩, h =>
    have hv : va = vb := eq_of_natEq_true (and_left_of_true h)
    have hn : na = nb := eq_of_boolEq_true (and_right_of_true h)
    match va, vb, hv, na, nb, hn with
    | _, _, rfl, _, _, rfl => rfl

def clauseEq : List Lit0 → List Lit0 → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => litEq x y && clauseEq xs ys

theorem eq_of_clauseEq_true : ∀ {c1 c2 : List Lit0}, clauseEq c1 c2 = true → c1 = c2
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | _ :: _, _ :: _, h =>
    have hx := eq_of_litEq_true (and_left_of_true h)
    have hxs := eq_of_clauseEq_true (and_right_of_true h)
    match hx, hxs with
    | rfl, rfl => rfl

def cnfEq : List (List Lit0) → List (List Lit0) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | c1 :: cs1, c2 :: cs2 => clauseEq c1 c2 && cnfEq cs1 cs2

theorem eq_of_cnfEq_true : ∀ {f1 f2 : List (List Lit0)}, cnfEq f1 f2 = true → f1 = f2
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | _ :: _, _ :: _, h =>
    have hc := eq_of_clauseEq_true (and_left_of_true h)
    have hcs := eq_of_cnfEq_true (and_right_of_true h)
    match hc, hcs with
    | rfl, rfl => rfl

def evalLit (v : Nat → Bool) (l : Lit0) : Bool :=
  match l.neg with
  | false => v l.var
  | true => !(v l.var)

theorem evalLit_negLit_of_false (v : Nat → Bool) :
    ∀ (l : Lit0), evalLit v l = false → evalLit v (negLit l) = true
  | ⟨x, false⟩, h => by
    dsimp only [evalLit, negLit] at *
    rw [h]
    rfl
  | ⟨x, true⟩, h => by
    dsimp only [evalLit, negLit] at *
    cases hx : v x with
    | false =>
      rw [hx] at h
      exact Bool.noConfusion h
    | true => rfl

theorem evalLit_false_of_negLit_true (v : Nat → Bool) :
    ∀ (l : Lit0), evalLit v (negLit l) = true → evalLit v l = false
  | ⟨x, false⟩, h => by
    dsimp only [evalLit, negLit] at *
    cases hx : v x with
    | false => rfl
    | true =>
      rw [hx] at h
      exact Bool.noConfusion h
  | ⟨x, true⟩, h => by
    change v x = true at h
    change (!v x) = false
    rw [h]
    rfl

def evalClause (v : Nat → Bool) : List Lit0 → Bool
  | [] => false
  | l :: ls => evalLit v l || evalClause v ls

def evalCnf (v : Nat → Bool) : List (List Lit0) → Bool
  | [] => true
  | c :: cs => evalClause v c && evalCnf v cs

def allLitsTrue (v : Nat → Bool) : List Lit0 → Bool
  | [] => true
  | l :: ls => evalLit v l && allLitsTrue v ls

def negateClause : List Lit0 → List Lit0
  | [] => []
  | l :: ls => negLit l :: negateClause ls

theorem allLitsTrue_negateClause_of_evalClause_false (v : Nat → Bool) :
    ∀ (c : List Lit0), evalClause v c = false → allLitsTrue v (negateClause c) = true
  | [], _ => rfl
  | l :: ls, h => by
    unfold evalClause at h
    unfold negateClause allLitsTrue
    cases hl : evalLit v l with
    | true =>
      rw [hl] at h
      exact Bool.noConfusion h
    | false =>
      rw [hl] at h
      have hNeg : evalLit v (negLit l) = true := evalLit_negLit_of_false v l hl
      have hRest : allLitsTrue v (negateClause ls) = true :=
        allLitsTrue_negateClause_of_evalClause_false v ls h
      rw [hNeg, hRest]
      rfl

/-! ### Epoch Mark Store & RUP Hint Propagation (`stage0-lrat-check`) -/

def litMarked (marks : List Lit0) (target : Lit0) : Bool :=
  match marks with
  | [] => false
  | m :: ms => litEq m target || litMarked ms target

theorem evalLit_true_of_litMarked (v : Nat → Bool) :
    ∀ (marks : List Lit0) (target : Lit0),
      allLitsTrue v marks = true → litMarked marks target = true → evalLit v target = true
  | [], _, _, hMark => Bool.noConfusion hMark
  | m :: ms, target, hAll, hMark => by
    unfold allLitsTrue at hAll
    unfold litMarked at hMark
    have hm : evalLit v m = true := and_left_of_true hAll
    have hms : allLitsTrue v ms = true := and_right_of_true hAll
    cases or_elim_true hMark with
    | inl hEq =>
      have hSame : m = target := eq_of_litEq_true hEq
      rw [← hSame]
      exact hm
    | inr hTail =>
      exact evalLit_true_of_litMarked v ms target hms hTail

/-- Accumulator mirroring `unit : Option usize` in `stage0-lrat-check/src/lib.rs:153-198`. -/
inductive UnitAcc0 where
  | noneFalsified : UnitAcc0
  | oneUnit : Lit0 → UnitAcc0

inductive HintOutcome0 where
  | conflict : HintOutcome0
  | unit : Lit0 → HintOutcome0
  | invalid : HintOutcome0

/-- Exact functional mirror of `check_hint_lit` + `finish_hint` (`stage0-lrat-check/src/lib.rs`). -/
def scanHintClause0 (marks : List Lit0) (acc : UnitAcc0) : List Lit0 → HintOutcome0
  | [] =>
    match acc with
    | .noneFalsified => .conflict
    | .oneUnit u => .unit u
  | l :: ls =>
    match litMarked marks l with
    | true => .invalid  -- `HintSatisfied`: RUP hint must never already be satisfied
    | false =>
      match litMarked marks (negLit l) with
      | true => scanHintClause0 marks acc ls
      | false =>
        match acc with
        | .noneFalsified => scanHintClause0 marks (.oneUnit l) ls
        | .oneUnit prev =>
          match litEq prev l with
          | true => scanHintClause0 marks (.oneUnit prev) ls
          | false => .invalid  -- `HintNotUnit`: two distinct unassigned literals

def checkHint0 (marks : List Lit0) (clause : List Lit0) : HintOutcome0 :=
  scanHintClause0 marks .noneFalsified clause

def accProp (v : Nat → Bool) : UnitAcc0 → Prop
  | .noneFalsified => False
  | .oneUnit u => evalLit v u = true

def outcomeProp (v : Nat → Bool) : HintOutcome0 → Prop
  | .conflict => False
  | .unit u => evalLit v u = true
  | .invalid => True

theorem accSatisfied_of_scanHint (v : Nat → Bool) (marks : List Lit0)
    (hMarks : allLitsTrue v marks = true) :
    ∀ (clause : List Lit0) (acc : UnitAcc0),
      (evalClause v clause = true ∨ accProp v acc) →
      outcomeProp v (scanHintClause0 marks acc clause)
  | [], .noneFalsified, hDisj => by
    dsimp only [scanHintClause0, accProp, outcomeProp] at *
    cases hDisj with
    | inl hCl => exact Bool.noConfusion hCl
    | inr hAcc => exact hAcc
  | [], .oneUnit u, hDisj => by
    dsimp only [scanHintClause0, accProp, outcomeProp] at *
    cases hDisj with
    | inl hCl => exact Bool.noConfusion hCl
    | inr hAcc => exact hAcc
  | l :: ls, acc, hDisj => by
    unfold scanHintClause0
    cases hSat : litMarked marks l with
    | true => exact True.intro
    | false =>
      dsimp only
      cases hNeg : litMarked marks (negLit l) with
      | true =>
        dsimp only
        have hNegTrue : evalLit v (negLit l) = true :=
          evalLit_true_of_litMarked v marks (negLit l) hMarks hNeg
        have hlFalse : evalLit v l = false := evalLit_false_of_negLit_true v l hNegTrue
        have hNext : evalClause v ls = true ∨ accProp v acc := by
          cases hDisj with
          | inl hCl =>
            unfold evalClause at hCl
            rw [hlFalse] at hCl
            exact Or.inl hCl
          | inr hAcc => exact Or.inr hAcc
        exact accSatisfied_of_scanHint v marks hMarks ls acc hNext
      | false =>
        dsimp only
        cases acc with
        | noneFalsified =>
          dsimp only
          have hNext : evalClause v ls = true ∨ accProp v (.oneUnit l) := by
            cases hDisj with
            | inl hCl =>
              unfold evalClause at hCl
              cases or_elim_true hCl with
              | inl hl => exact Or.inr hl
              | inr hls => exact Or.inl hls
            | inr hFalse => exact False.elim hFalse
          exact accSatisfied_of_scanHint v marks hMarks ls (.oneUnit l) hNext
        | oneUnit prev =>
          dsimp only
          cases hSame : litEq prev l with
          | false => exact True.intro
          | true =>
            dsimp only
            have hEq : prev = l := eq_of_litEq_true hSame
            have hNext : evalClause v ls = true ∨ accProp v (.oneUnit prev) := by
              cases hDisj with
              | inl hCl =>
                unfold evalClause at hCl
                cases or_elim_true hCl with
                | inl hl =>
                  dsimp only [accProp]
                  rw [hEq]
                  exact Or.inr hl
                | inr hls => exact Or.inl hls
              | inr hPrev => exact Or.inr hPrev
            exact accSatisfied_of_scanHint v marks hMarks ls (.oneUnit prev) hNext

theorem checkHint0_conflict_unsat (v : Nat → Bool) (marks : List Lit0) (clause : List Lit0)
    (hMarks : allLitsTrue v marks = true)
    (hClause : evalClause v clause = true)
    (hConf : checkHint0 marks clause = .conflict) : False := by
  have hMain := accSatisfied_of_scanHint v marks hMarks clause .noneFalsified (Or.inl hClause)
  unfold checkHint0 at hConf
  rw [hConf] at hMain
  exact hMain

theorem checkHint0_unit_sound (v : Nat → Bool) (marks : List Lit0) (clause : List Lit0) (u : Lit0)
    (hMarks : allLitsTrue v marks = true)
    (hClause : evalClause v clause = true)
    (hUnit : checkHint0 marks clause = .unit u) : evalLit v u = true := by
  have hMain := accSatisfied_of_scanHint v marks hMarks clause .noneFalsified (Or.inl hClause)
  unfold checkHint0 at hUnit
  rw [hUnit] at hMain
  exact hMain

/-! ### Active Clause Directory, Monotonic IDs, `Add` & `Delete` Steps -/

structure ClauseEntry0 where
  id : Nat
  lits : List Lit0

abbrev ClauseDb0 := List ClauseEntry0

def evalDb (v : Nat → Bool) : ClauseDb0 → Bool
  | [] => true
  | e :: es => evalClause v e.lits && evalDb v es

def lookupClause0 : ClauseDb0 → Nat → Option (List Lit0)
  | [], _ => none
  | e :: es, targetId =>
    match natEq e.id targetId with
    | true => some e.lits
    | false => lookupClause0 es targetId

theorem evalClause_of_lookupClause0 (v : Nat → Bool) :
    ∀ (db : ClauseDb0) (cid : Nat) (cl : List Lit0),
      evalDb v db = true → lookupClause0 db cid = some cl → evalClause v cl = true
  | [], _, _, _, hLook => by cases hLook
  | e :: es, cid, cl, hDb, hLook => by
    unfold evalDb at hDb
    unfold lookupClause0 at hLook
    have he : evalClause v e.lits = true := and_left_of_true hDb
    have hes : evalDb v es = true := and_right_of_true hDb
    cases hId : natEq e.id cid with
    | true =>
      rw [hId] at hLook
      dsimp only at hLook
      injection hLook with hEq
      rw [← hEq]
      exact he
    | false =>
      rw [hId] at hLook
      dsimp only at hLook
      exact evalClause_of_lookupClause0 v es cid cl hes hLook

/-- Fail-closed active clause deletion mirroring `delete_active` (`stage0-lrat-check/src/lib.rs:144`). -/
def deleteOne0 : ClauseDb0 → Nat → Option ClauseDb0
  | [], _ => none
  | e :: es, delId =>
    match natEq e.id delId with
    | true => some es
    | false =>
      match deleteOne0 es delId with
      | none => none
      | some rest => some (e :: rest)

theorem deleteOne0_preserves_evalDb (v : Nat → Bool) :
    ∀ (db db' : ClauseDb0) (delId : Nat),
      evalDb v db = true → deleteOne0 db delId = some db' → evalDb v db' = true
  | [], _, _, _, hDel => by cases hDel
  | e :: es, db', delId, hDb, hDel => by
    unfold evalDb at hDb
    unfold deleteOne0 at hDel
    have he : evalClause v e.lits = true := and_left_of_true hDb
    have hes : evalDb v es = true := and_right_of_true hDb
    cases hId : natEq e.id delId with
    | true =>
      rw [hId] at hDel
      dsimp only at hDel
      injection hDel with hEq
      rw [← hEq]
      exact hes
    | false =>
      rw [hId] at hDel
      dsimp only at hDel
      cases hRec : deleteOne0 es delId with
      | none =>
        rw [hRec] at hDel
        dsimp only at hDel
        cases hDel
      | some rest =>
        rw [hRec] at hDel
        dsimp only at hDel
        injection hDel with hEq
        rw [← hEq]
        unfold evalDb
        have hRest : evalDb v rest = true := deleteOne0_preserves_evalDb v es rest delId hes hRec
        rw [he, hRest]
        rfl

def deleteMany0 : ClauseDb0 → List Nat → Option ClauseDb0
  | db, [] => some db
  | db, d :: ds =>
    match deleteOne0 db d with
    | none => none
    | some db1 => deleteMany0 db1 ds

theorem deleteMany0_preserves_evalDb (v : Nat → Bool) :
    ∀ (ids : List Nat) (db db' : ClauseDb0),
      evalDb v db = true → deleteMany0 db ids = some db' → evalDb v db' = true
  | [], db, db', hDb, hDel => by
    unfold deleteMany0 at hDel
    injection hDel with hEq
    rw [← hEq]
    exact hDb
  | d :: ds, db, db', hDb, hDel => by
    unfold deleteMany0 at hDel
    cases h1 : deleteOne0 db d with
    | none =>
      rw [h1] at hDel
      dsimp only at hDel
      cases hDel
    | some db1 =>
      rw [h1] at hDel
      dsimp only at hDel
      have hDb1 : evalDb v db1 = true := deleteOne0_preserves_evalDb v db db1 d hDb h1
      exact deleteMany0_preserves_evalDb v ds db1 db' hDb1 hDel

/-- Walk ordered RUP `hints`, failing closed on trailing hints after conflict (`TrailingHints`). -/
def rupChain0 (db : ClauseDb0) (marks : List Lit0) : List Nat → Bool
  | [] => false
  | hId :: rest =>
    match lookupClause0 db hId with
    | none => false
    | some hClause =>
      match checkHint0 marks hClause with
      | .invalid => false
      | .conflict =>
        match rest with
        | [] => true
        | _ :: _ => false  -- `TrailingHints` rejected!
      | .unit u => rupChain0 db (u :: marks) rest

theorem rupChain0_derives_contradiction (v : Nat → Bool) (db : ClauseDb0)
    (hDb : evalDb v db = true) :
    ∀ (hints : List Nat) (marks : List Lit0),
      allLitsTrue v marks = true → rupChain0 db marks hints = true → False
  | [], _, _, hRup => Bool.noConfusion hRup
  | hId :: rest, marks, hMarks, hRup => by
    unfold rupChain0 at hRup
    cases hLook : lookupClause0 db hId with
    | none =>
      rw [hLook] at hRup
      dsimp only at hRup
      exact Bool.noConfusion hRup
    | some hClause =>
      rw [hLook] at hRup
      dsimp only at hRup
      have hClTrue : evalClause v hClause = true :=
        evalClause_of_lookupClause0 v db hId hClause hDb hLook
      cases hChk : checkHint0 marks hClause with
      | invalid =>
        rw [hChk] at hRup
        dsimp only at hRup
        exact Bool.noConfusion hRup
      | conflict =>
        exact checkHint0_conflict_unsat v marks hClause hMarks hClTrue hChk
      | unit u =>
        rw [hChk] at hRup
        dsimp only at hRup
        have hu : evalLit v u = true :=
          checkHint0_unit_sound v marks hClause u hMarks hClTrue hChk
        have hMarks' : allLitsTrue v (u :: marks) = true := by
          unfold allLitsTrue
          rw [hu, hMarks]
          rfl
        exact rupChain0_derives_contradiction v db hDb rest (u :: marks) hMarks' hRup

theorem rup_implies_clause_true (v : Nat → Bool) (db : ClauseDb0) (target : List Lit0)
    (hints : List Nat) (hDb : evalDb v db = true)
    (hRup : rupChain0 db (negateClause target) hints = true) :
    evalClause v target = true := by
  cases hEval : evalClause v target with
  | true => rfl
  | false =>
    have hMarks : allLitsTrue v (negateClause target) = true :=
      allLitsTrue_negateClause_of_evalClause_false v target hEval
    exact False.elim (rupChain0_derives_contradiction v db hDb hints (negateClause target) hMarks hRup)

inductive StepKind0 where
  | add : Nat → List Lit0 → List Nat → StepKind0
  | delete : List Nat → StepKind0

def isEmptyClause : List Lit0 → Bool
  | [] => true
  | _ :: _ => false

theorem evalClause_false_of_isEmptyClause (v : Nat → Bool) :
    ∀ (c : List Lit0), isEmptyClause c = true → evalClause v c = false
  | [], _ => rfl
  | _ :: _, h => Bool.noConfusion h

/-- Strict monotonic ID check (`lastId < id`) via `Nat.ble (lastId + 1) id`. -/
def runSteps0 (db : ClauseDb0) (lastId : Nat) (derivedEmpty : Bool) : List StepKind0 → Bool
  | [] => derivedEmpty
  | .add id lits hints :: rest =>
    match Nat.ble (lastId + 1) id with
    | false => false
    | true =>
      match rupChain0 db (negateClause lits) hints with
      | false => false
      | true =>
        runSteps0 ({ id := id, lits := lits } :: db) id (derivedEmpty || isEmptyClause lits) rest
  | .delete ids :: rest =>
    match deleteMany0 db ids with
    | none => false
    | some db' => runSteps0 db' lastId derivedEmpty rest

theorem runSteps0_unsat (v : Nat → Bool) :
    ∀ (steps : List StepKind0) (db : ClauseDb0) (lastId : Nat) (derivedEmpty : Bool),
      evalDb v db = true →
      (derivedEmpty = true → False) →
      runSteps0 db lastId derivedEmpty steps = true →
      False
  | [], _, _, true, _, hNotEmpty, _ => hNotEmpty rfl
  | [], _, _, false, _, _, hRun => Bool.noConfusion hRun
  | .add id lits hints :: rest, db, lastId, derivedEmpty, hDb, hNotEmpty, hRun => by
    unfold runSteps0 at hRun
    cases hId : Nat.ble (lastId + 1) id with
    | false =>
      rw [hId] at hRun
      dsimp only at hRun
      exact Bool.noConfusion hRun
    | true =>
      rw [hId] at hRun
      dsimp only at hRun
      cases hRup : rupChain0 db (negateClause lits) hints with
      | false =>
        rw [hRup] at hRun
        dsimp only at hRun
        exact Bool.noConfusion hRun
      | true =>
        rw [hRup] at hRun
        dsimp only at hRun
        have hLitsTrue : evalClause v lits = true :=
          rup_implies_clause_true v db lits hints hDb hRup
        have hDb' : evalDb v ({ id := id, lits := lits } :: db) = true := by
          unfold evalDb
          rw [hLitsTrue, hDb]
          rfl
        have hNotEmpty' : (derivedEmpty || isEmptyClause lits) = true → False := by
          intro hOr
          cases or_elim_true hOr with
          | inl hPrev => exact hNotEmpty hPrev
          | inr hEmp =>
            have hFalse : evalClause v lits = false := evalClause_false_of_isEmptyClause v lits hEmp
            rw [hLitsTrue] at hFalse
            exact Bool.noConfusion hFalse
        exact runSteps0_unsat v rest ({ id := id, lits := lits } :: db) id
          (derivedEmpty || isEmptyClause lits) hDb' hNotEmpty' hRun
  | .delete ids :: rest, db, lastId, derivedEmpty, hDb, hNotEmpty, hRun => by
    unfold runSteps0 at hRun
    cases hDel : deleteMany0 db ids with
    | none =>
      rw [hDel] at hRun
      dsimp only at hRun
      exact Bool.noConfusion hRun
    | some db' =>
      rw [hDel] at hRun
      dsimp only at hRun
      have hDb' : evalDb v db' = true := deleteMany0_preserves_evalDb v ids db db' hDb hDel
      exact runSteps0_unsat v rest db' lastId derivedEmpty hDb' hNotEmpty hRun

def indexOrigClauses0 : Nat → List (List Lit0) → ClauseDb0
  | _, [] => []
  | nextId, c :: cs => { id := nextId, lits := c } :: indexOrigClauses0 (nextId + 1) cs

theorem evalDb_indexOrigClauses0 (v : Nat → Bool) :
    ∀ (orig : List (List Lit0)) (nextId : Nat),
      evalCnf v orig = true → evalDb v (indexOrigClauses0 nextId orig) = true
  | [], _, _ => rfl
  | c :: cs, nextId, hCnf => by
    unfold evalCnf at hCnf
    unfold indexOrigClauses0 evalDb
    have hc : evalClause v c = true := and_left_of_true hCnf
    have hcs : evalDb v (indexOrigClauses0 (nextId + 1) cs) = true :=
      evalDb_indexOrigClauses0 v cs (nextId + 1) (and_right_of_true hCnf)
    rw [hc, hcs]
    rfl

/-- Top-level pure-`CIC_0` LRAT verifier (`1`-based original clause indexing). -/
def verifyLrat0 (orig : List (List Lit0)) (steps : List StepKind0) : Bool :=
  runSteps0 (indexOrigClauses0 1 orig) orig.length false steps

/-- **Headline Pure-`CIC_0` Theorem 1 (`verifyLrat0_sound_unsat`)**:
    Whenever `verifyLrat0 orig steps = true`, `orig` has ZERO satisfying assignments (`UNSAT`). -/
theorem verifyLrat0_sound_unsat (orig : List (List Lit0)) (steps : List StepKind0)
    (hOk : verifyLrat0 orig steps = true) :
    ∀ (v : Nat → Bool), evalCnf v orig = true → False := by
  intro v hSat
  have hDb : evalDb v (indexOrigClauses0 1 orig) = true :=
    evalDb_indexOrigClauses0 v orig 1 hSat
  exact runSteps0_unsat v steps (indexOrigClauses0 1 orig) orig.length false
    hDb (fun hF => Bool.noConfusion hF) hOk

/-! ### Stage-0 In-TCB `VCG -> CNF + VMP1` Exact Clause-Binding Gate -/

/-- Model of `verify_vmp_container_against_vcg_cnf` (`stage0-lrat-check/src/vmp.rs`), without the checks
    of the Rust code that `verifyLrat0` leaves out (see the file header):
    enforces `expectedVcgCnf == containerCnf` BEFORE accepting the LRAT stream. -/
def verifyStage0VcgLrat0
    (expectedVcgCnf : List (List Lit0))
    (containerCnf : List (List Lit0))
    (steps : List StepKind0) : Bool :=
  cnfEq expectedVcgCnf containerCnf && verifyLrat0 containerCnf steps

/-- **Headline Pure-`CIC_0` Theorem 2 (`verifyStage0VcgLrat0_sound_unsat`)**:
    If the Stage-0 VCG-bound gate accepts `(containerCnf, steps)`, then `containerCnf` equals
    the true M-mode `expectedVcgCnf` AND `expectedVcgCnf` is universally unsatisfiable. -/
theorem verifyStage0VcgLrat0_sound_unsat
    (expectedVcgCnf containerCnf : List (List Lit0))
    (steps : List StepKind0)
    (hGate : verifyStage0VcgLrat0 expectedVcgCnf containerCnf steps = true) :
    containerCnf = expectedVcgCnf ∧ (∀ v : Nat → Bool, evalCnf v expectedVcgCnf = true → False) := by
  unfold verifyStage0VcgLrat0 at hGate
  have hEqBool : cnfEq expectedVcgCnf containerCnf = true := and_left_of_true hGate
  have hLrat : verifyLrat0 containerCnf steps = true := and_right_of_true hGate
  have hEq : expectedVcgCnf = containerCnf := eq_of_cnfEq_true hEqBool
  refine ⟨Eq.symm hEq, ?_⟩
  intro v hSat
  rw [hEq] at hSat
  exact verifyLrat0_sound_unsat containerCnf steps hLrat v hSat

/-! ### Concrete Stage-0 6-Obligation VCG Witness & 4/4 Mandatory Negative Controls -/

def pos (x : Nat) : Lit0 := { var := x, neg := false }
def neg (x : Nat) : Lit0 := { var := x, neg := true }

/-- Exact 7-clause Stage-0 RV64IM VCG refutation CNF from `vm_isa_rv64::stage0_vcg`:
    6 discharged capability/WCET unit clauses `[+1]..[+6]` + negated conjunction `[-1..-6]`. -/
def stage0KernelVcgCnf : List (List Lit0) :=
  [ [pos 1], [pos 2], [pos 3], [pos 4], [pos 5], [pos 6],
    [neg 1, neg 2, neg 3, neg 4, neg 5, neg 6] ]

/-- Exact 1-step binary LRAT proof embedded in `vm-stage0` (`verified_uart_packet_kernel_vmp_pcbm`). -/
def stage0KernelLratSteps : List StepKind0 :=
  [ .add 8 [] [1, 2, 3, 4, 5, 6, 7] ]

theorem stage0KernelVcgWitness_verified :
    verifyStage0VcgLrat0 stage0KernelVcgCnf stage0KernelVcgCnf stage0KernelLratSteps = true ∧
    (∀ v : Nat → Bool, evalCnf v stage0KernelVcgCnf = true → False) :=
  ⟨rfl, (verifyStage0VcgLrat0_sound_unsat
    stage0KernelVcgCnf stage0KernelVcgCnf stage0KernelLratSteps rfl).2⟩

/-- **Mutant `L1` (`mutantL1_dummy_cnf_forgery_killed`)**:
    Forged 2-clause dummy UNSAT CNF `[[+1], [-1]]` + valid 1-step LRAT passes unbound LRAT
    (`verifyLrat0 = true`), YET is deterministically rejected (`= false`) by `verifyStage0VcgLrat0`! -/
def forgedDummyCnf : List (List Lit0) := [ [pos 1], [neg 1] ]
def forgedDummySteps : List StepKind0 := [ .add 3 [] [1, 2] ]

theorem mutantL1_dummy_cnf_forgery_killed :
    verifyLrat0 forgedDummyCnf forgedDummySteps = true ∧
    verifyStage0VcgLrat0 stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false :=
  ⟨rfl, rfl⟩

/-- **Mutant `L2` (`mutantL2_tampered_rup_hint_killed`)**:
    Putting non-unit Clause 7 before unit propagations `[1..6]` (`HintNotUnit`) is rejected (`= false`). -/
def tamperedHintOrderSteps : List StepKind0 :=
  [ .add 8 [] [7, 1, 2, 3, 4, 5, 6] ]

theorem mutantL2_tampered_rup_hint_killed :
    verifyLrat0 stage0KernelVcgCnf tamperedHintOrderSteps = false := rfl

/-- **Mutant `L3` (`mutantL3_use_after_delete_killed`)**:
    Deleting Clause `1` and subsequently citing Hint `1` is rejected (`= false`). -/
def useAfterDeleteSteps : List StepKind0 :=
  [ .delete [1], .add 8 [] [1, 2, 3, 4, 5, 6, 7] ]

theorem mutantL3_use_after_delete_killed :
    verifyLrat0 stage0KernelVcgCnf useAfterDeleteSteps = false := rfl

/-- **Mutant `L4` (`mutantL4_missing_empty_clause_killed`)**:
    Valid RUP `Add` step deriving `[pos 1]` without ever deriving empty clause `[]` is rejected (`= false`). -/
def missingEmptyClauseSteps : List StepKind0 :=
  [ .add 8 [pos 1] [1] ]

theorem mutantL4_missing_empty_clause_killed :
    verifyLrat0 stage0KernelVcgCnf missingEmptyClauseSteps = false := rfl

/-- **Combined Pure-`CIC_0` Headline Bundle (`lrat0_stage0_cic0_headline_bundle`)**:
    Packages universal LRAT soundness, universal Stage-0 VCG-binding soundness, concrete
    RV64IM Stage-0 witness verification, and all 4/4 mutant kills under `0` axioms / `0` `Quot`. -/
theorem lrat0_stage0_cic0_headline_bundle :
    (∀ orig steps, verifyLrat0 orig steps = true → ∀ v, evalCnf v orig = true → False) ∧
    (∀ expectedCnf containerCnf steps,
      verifyStage0VcgLrat0 expectedCnf containerCnf steps = true →
      containerCnf = expectedCnf ∧ (∀ v, evalCnf v expectedCnf = true → False)) ∧
    verifyStage0VcgLrat0 stage0KernelVcgCnf stage0KernelVcgCnf stage0KernelLratSteps = true ∧
    verifyStage0VcgLrat0 stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false ∧
    verifyLrat0 stage0KernelVcgCnf tamperedHintOrderSteps = false ∧
    verifyLrat0 stage0KernelVcgCnf useAfterDeleteSteps = false ∧
    verifyLrat0 stage0KernelVcgCnf missingEmptyClauseSteps = false :=
  ⟨verifyLrat0_sound_unsat,
   verifyStage0VcgLrat0_sound_unsat,
   rfl, rfl, rfl, rfl, rfl⟩

/-! ### Canonical Wire-Codec Self-Test Fixture (`AArch64` Wire Parity & Mutant `L5`)

**Epistemic Boundary (`CNL-20261220-BC75` PR-0a):** The definitions below formalize ONLY the
canonical 7-clause wire-codec fixture (`[+1]..[+6], [-1..-6]`) and exact CNF-equality rejection
of forged dummy containers (`verifyStage0VcgLrat0`). They do **NOT** formally verify any
imperative Rust VCG analyzer, and do **NOT** attest AArch64 hardware `VTTBR_EL2` Stage-2,
`DART`, or `SMMUv3` isolation (current `vm-stage0-aarch64` runs an `E0` MMU-off EL0 UART stub). -/

/-- Canonical 7-clause wire-codec self-test fixture mirroring the 19-byte constant CNF wire
    format used by `verified-metal`'s experimental AArch64 VCG stub (`E0`, unverified imperative
    analyzer; does NOT attest hardware Stage-2 isolation). -/
def aarch64Stage0KernelVcgCnf : List (List Lit0) :=
  [ [pos 1], [pos 2], [pos 3], [pos 4], [pos 5], [pos 6],
    [neg 1, neg 2, neg 3, neg 4, neg 5, neg 6] ]

/-- Canonical 1-step binary LRAT wire-codec self-test proof for the 7-clause fixture. -/
def aarch64Stage0KernelLratSteps : List StepKind0 :=
  [ .add 8 [] [1, 2, 3, 4, 5, 6, 7] ]

/-- **Wire-Fixture Definitional Equality (`dualIsaStage0VcgCnf_eq`)**:
    Records that the RV64GC and AArch64 wire-codec fixtures share the identical 7-clause
    constant CNF literal (`rfl`); this is strictly a wire-codec fixture identity, not a
    hardware-isolation or binary-safety proof. -/
theorem dualIsaStage0VcgCnf_eq : aarch64Stage0KernelVcgCnf = stage0KernelVcgCnf := rfl

/-- **Wire-Codec Self-Test Witness (`aarch64Stage0KernelVcgWitness_verified`)**:
    Checks that `verifyStage0VcgLrat0` accepts the 7-clause wire fixture + 1-step LRAT proof
    and derives propositional unsatisfiability of that fixture over all `v : Nat → Bool`
    (does NOT verify binary semantics or AArch64 Stage-2 hardware isolation). -/
theorem aarch64Stage0KernelVcgWitness_verified :
    verifyStage0VcgLrat0 aarch64Stage0KernelVcgCnf aarch64Stage0KernelVcgCnf aarch64Stage0KernelLratSteps = true ∧
    (∀ v : Nat → Bool, evalCnf v aarch64Stage0KernelVcgCnf = true → False) :=
  ⟨rfl, (verifyStage0VcgLrat0_sound_unsat
    aarch64Stage0KernelVcgCnf aarch64Stage0KernelVcgCnf aarch64Stage0KernelLratSteps rfl).2⟩

/-- **Mutant `L5` (`mutantL5_aarch64_dummy_cnf_forgery_killed`)**:
    Wire-binding negative control: a forged 2-clause dummy CNF `[[+1], [-1]]` + 1-step LRAT
    passes unbound `verifyLrat0` (`= true`), yet is rejected (`= false`) by `verifyStage0VcgLrat0`
    when bound to the 7-clause wire fixture `aarch64Stage0KernelVcgCnf`. -/
theorem mutantL5_aarch64_dummy_cnf_forgery_killed :
    verifyLrat0 forgedDummyCnf forgedDummySteps = true ∧
    verifyStage0VcgLrat0 aarch64Stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false :=
  ⟨rfl, rfl⟩

/-- **Pure-`CIC_0` LRAT & Wire-Binding Bundle (`lrat0_dual_isa_stage0_cic0_bundle`)**:
    Packages universal `verifyLrat0` RUP soundness, universal `verifyStage0VcgLrat0` exact-CNF
    binding soundness, canonical 7-clause wire-codec self-tests, fixture identity
    (`dualIsaStage0VcgCnf_eq`), and `5/5` wire-binding mutant controls (`L1..L5`) under strictly
    `0` axioms / `0` `Quot` / `0` `opaque`. Does NOT verify Rust VCGs or hardware Stage-2. -/
theorem lrat0_dual_isa_stage0_cic0_bundle :
    (∀ orig steps, verifyLrat0 orig steps = true → ∀ v, evalCnf v orig = true → False) ∧
    (∀ expectedCnf containerCnf steps,
      verifyStage0VcgLrat0 expectedCnf containerCnf steps = true →
      containerCnf = expectedCnf ∧ (∀ v, evalCnf v expectedCnf = true → False)) ∧
    (verifyStage0VcgLrat0 stage0KernelVcgCnf stage0KernelVcgCnf stage0KernelLratSteps = true ∧
      (∀ v : Nat → Bool, evalCnf v stage0KernelVcgCnf = true → False)) ∧
    (verifyStage0VcgLrat0 aarch64Stage0KernelVcgCnf aarch64Stage0KernelVcgCnf aarch64Stage0KernelLratSteps = true ∧
      (∀ v : Nat → Bool, evalCnf v aarch64Stage0KernelVcgCnf = true → False)) ∧
    aarch64Stage0KernelVcgCnf = stage0KernelVcgCnf ∧
    (verifyLrat0 forgedDummyCnf forgedDummySteps = true ∧
      verifyStage0VcgLrat0 stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false) ∧
    verifyLrat0 stage0KernelVcgCnf tamperedHintOrderSteps = false ∧
    verifyLrat0 stage0KernelVcgCnf useAfterDeleteSteps = false ∧
    verifyLrat0 stage0KernelVcgCnf missingEmptyClauseSteps = false ∧
    (verifyLrat0 forgedDummyCnf forgedDummySteps = true ∧
      verifyStage0VcgLrat0 aarch64Stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false) :=
  ⟨verifyLrat0_sound_unsat,
   verifyStage0VcgLrat0_sound_unsat,
   stage0KernelVcgWitness_verified,
   aarch64Stage0KernelVcgWitness_verified,
   dualIsaStage0VcgCnf_eq,
   mutantL1_dummy_cnf_forgery_killed,
   mutantL2_tampered_rup_hint_killed,
   mutantL3_use_after_delete_killed,
   mutantL4_missing_empty_clause_killed,
   mutantL5_aarch64_dummy_cnf_forgery_killed⟩

/-! ### Canonical Wire-Codec Self-Test Fixture (`x86-64` Wire Parity & Mutant `L6`)

**Epistemic Boundary (`CNL-20261220-BC75` PR-0a):** The definitions below formalize ONLY the
canonical 7-clause wire-codec fixture (`[+1]..[+6], [-1..-6]`) and exact CNF-equality rejection
of forged dummy containers (`verifyStage0VcgLrat0`). They do **NOT** formally verify any
imperative Rust VCG analyzer, and do **NOT** attest x86-64 hardware `VMX`, `EPT`, or `VT-d`
isolation (current `vm-stage0-x86_64` runs an `E0` Ring-0 Rust software interpreter over `.bss`
`GUEST_RAM` with zero hardware `VMXON`/`VMLAUNCH`/`EPT`/`VT-d` execution). -/

/-- Canonical 7-clause wire-codec self-test fixture mirroring the 19-byte constant CNF wire
    format used by `verified-metal`'s experimental x86-64 VCG stub (`E0`, unverified imperative
    analyzer; does NOT attest hardware `VMX`/`EPT`/`VT-d` isolation). -/
def x86_64Stage0KernelVcgCnf : List (List Lit0) :=
  [ [pos 1], [pos 2], [pos 3], [pos 4], [pos 5], [pos 6],
    [neg 1, neg 2, neg 3, neg 4, neg 5, neg 6] ]

/-- Canonical 1-step binary LRAT wire-codec self-test proof for the 7-clause fixture
    (`STAGE0_VCG_CANONICAL_LRAT = [b'a', 8, 0, 1, 2, 3, 4, 5, 6, 7, 0]`). -/
def x86_64Stage0KernelLratSteps : List StepKind0 :=
  [ .add 8 [] [1, 2, 3, 4, 5, 6, 7] ]

/-- **Wire-Fixture Definitional Equality (`triIsaStage0VcgCnf_eq`)**:
    Records that the RV64GC, AArch64, and x86-64 wire-codec fixtures all share the identical
    7-clause constant CNF literal (`⟨rfl, rfl⟩`); strictly a wire-codec fixture identity, not
    a multi-ISA hardware-isolation or binary-safety proof. -/
theorem triIsaStage0VcgCnf_eq :
    aarch64Stage0KernelVcgCnf = stage0KernelVcgCnf ∧
    x86_64Stage0KernelVcgCnf = stage0KernelVcgCnf := ⟨rfl, rfl⟩

/-- **Wire-Codec Self-Test Witness (`x86_64Stage0KernelVcgWitness_verified`)**:
    Checks that `verifyStage0VcgLrat0` accepts the 7-clause wire fixture + 1-step LRAT proof
    and derives propositional unsatisfiability of that fixture over all `v : Nat → Bool`
    (does NOT verify binary semantics or x86-64 hardware `VMX`/`EPT`/`VT-d` isolation). -/
theorem x86_64Stage0KernelVcgWitness_verified :
    verifyStage0VcgLrat0 x86_64Stage0KernelVcgCnf x86_64Stage0KernelVcgCnf x86_64Stage0KernelLratSteps = true ∧
    (∀ v : Nat → Bool, evalCnf v x86_64Stage0KernelVcgCnf = true → False) :=
  ⟨rfl, (verifyStage0VcgLrat0_sound_unsat
    x86_64Stage0KernelVcgCnf x86_64Stage0KernelVcgCnf x86_64Stage0KernelLratSteps rfl).2⟩

/-- **Mutant `L6` (`mutantL6_x86_64_dummy_cnf_forgery_killed`)**:
    Wire-binding negative control: a forged 2-clause dummy CNF `[[+1], [-1]]` + 1-step LRAT
    passes unbound `verifyLrat0` (`= true`), yet is rejected (`= false`) by `verifyStage0VcgLrat0`
    when bound to the 7-clause wire fixture `x86_64Stage0KernelVcgCnf`. -/
theorem mutantL6_x86_64_dummy_cnf_forgery_killed :
    verifyLrat0 forgedDummyCnf forgedDummySteps = true ∧
    verifyStage0VcgLrat0 x86_64Stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false :=
  ⟨rfl, rfl⟩

/-- **Pure-`CIC_0` LRAT & Wire-Binding Bundle (`lrat0_tri_isa_stage0_cic0_bundle`)**:
    Packages universal `verifyLrat0` RUP soundness, universal `verifyStage0VcgLrat0` exact-CNF
    binding soundness, canonical 7-clause wire-codec self-tests, wire-fixture equality
    (`triIsaStage0VcgCnf_eq`), and `6/6` wire-binding mutant controls (`L1..L6`) under strictly
    `0` axioms / `0` `Quot` / `0` `opaque`. Formally verifies ONLY the propositional LRAT checker
    and exact-CNF binding gate — NOT imperative Rust VCGs or AArch64/x86-64 hardware isolation. -/
theorem lrat0_tri_isa_stage0_cic0_bundle :
    (∀ orig steps, verifyLrat0 orig steps = true → ∀ v, evalCnf v orig = true → False) ∧
    (∀ expectedCnf containerCnf steps,
      verifyStage0VcgLrat0 expectedCnf containerCnf steps = true →
      containerCnf = expectedCnf ∧ (∀ v, evalCnf v expectedCnf = true → False)) ∧
    (verifyStage0VcgLrat0 stage0KernelVcgCnf stage0KernelVcgCnf stage0KernelLratSteps = true ∧
      (∀ v : Nat → Bool, evalCnf v stage0KernelVcgCnf = true → False)) ∧
    (verifyStage0VcgLrat0 aarch64Stage0KernelVcgCnf aarch64Stage0KernelVcgCnf aarch64Stage0KernelLratSteps = true ∧
      (∀ v : Nat → Bool, evalCnf v aarch64Stage0KernelVcgCnf = true → False)) ∧
    (verifyStage0VcgLrat0 x86_64Stage0KernelVcgCnf x86_64Stage0KernelVcgCnf x86_64Stage0KernelLratSteps = true ∧
      (∀ v : Nat → Bool, evalCnf v x86_64Stage0KernelVcgCnf = true → False)) ∧
    (aarch64Stage0KernelVcgCnf = stage0KernelVcgCnf ∧
      x86_64Stage0KernelVcgCnf = stage0KernelVcgCnf) ∧
    (verifyLrat0 forgedDummyCnf forgedDummySteps = true ∧
      verifyStage0VcgLrat0 stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false) ∧
    verifyLrat0 stage0KernelVcgCnf tamperedHintOrderSteps = false ∧
    verifyLrat0 stage0KernelVcgCnf useAfterDeleteSteps = false ∧
    verifyLrat0 stage0KernelVcgCnf missingEmptyClauseSteps = false ∧
    (verifyLrat0 forgedDummyCnf forgedDummySteps = true ∧
      verifyStage0VcgLrat0 aarch64Stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false) ∧
    (verifyLrat0 forgedDummyCnf forgedDummySteps = true ∧
      verifyStage0VcgLrat0 x86_64Stage0KernelVcgCnf forgedDummyCnf forgedDummySteps = false) :=
  ⟨verifyLrat0_sound_unsat,
   verifyStage0VcgLrat0_sound_unsat,
   stage0KernelVcgWitness_verified,
   aarch64Stage0KernelVcgWitness_verified,
   x86_64Stage0KernelVcgWitness_verified,
   triIsaStage0VcgCnf_eq,
   mutantL1_dummy_cnf_forgery_killed,
   mutantL2_tampered_rup_hint_killed,
   mutantL3_use_after_delete_killed,
   mutantL4_missing_empty_clause_killed,
   mutantL5_aarch64_dummy_cnf_forgery_killed,
   mutantL6_x86_64_dummy_cnf_forgery_killed⟩

end PhysProofSoC.Lrat0
