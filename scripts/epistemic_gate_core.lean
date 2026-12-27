import Lean

/-!
# Layer 2 Indigenous Epistemic Gate (`epistemic_gate_core.lean`)

Zero-Mathlib, zero-Batteries, pure `Lean.Meta` compile-time epistemic auditor for
`physproof-system`, adapted strictly from `PhysProof/PhysProof/Linter.lean`
(`vacuousDecl` + `unusedPhysicsHyp` + two-sided underscore/anonymous binder confinement).

Enforces across every CI-audited theorem:
  1. Zero `sorry` in theorem type or proof term.
  2. Vacuous conclusion & syntactic tautology rejection:
     - `True` (including conjunctions / WHNF-reducible `True`)
     - `∃ _, True` and `∃ x, x = x`
     - Syntactic reflexivity `a = a`
     - Syntactic restated implication `P → P`
  3. WHNF-unfolded recursive hypothesis contradiction check (unfolding `def`/`abbrev`,
     `And`/`Prod`/`PProd`, `Exists`/`Sigma`/`PSigma`/`Subtype`, and 1-constructor `structure`
     fields, while respecting legitimate negations `¬ P` unless `P` reduces to `True`):
     - Rejects `False`, `Empty`, `PEmpty`, and `¬ True` even inside wrapper defs/structures.
  4. WHNF-unfolded forbidden static-checker hypothesis leak check:
     - Rejects leaked internal constant-time static checker hypotheses on non-soundness theorems,
       even when wrapped in helper definitions or structures.
  5. Unused explicit `Prop` hypothesis detection (including dead `let`/`have _ := h` redexes)
     plus exact two-sided confinement of `_`-prefixed and unused anonymous explicit `Prop` binders.
  6. Hypotheses that cheap tactics refute, such as `n < 0`, `n = 0` with `n = 1`, or `Fin 0`. This is
     a search, not a decision procedure: a theorem that passes may still have impossible hypotheses.
     Only a witness theorem shows that they can hold.

Rules 3 to 6 also look inside the parts of a conclusion `(∀ x, H x → P x) ∧ Q`, at any depth. They do
not look below `∃`, `↔` or a definition in the conclusion.
-/

namespace PhysProofSystem.EpistemicGate

open Lean Meta Elab Command

structure AuditConfig where
  theorems : Array Name
  forbiddenCheckerHeads : Array Name := #[
    `PhysProofISA.ConstTime.checkInstrCt,
    `PhysProofISA.ConstTime.checkBlockCt,
    `PhysProofISA.ConstTime.checkBlockCtOk,
    `PhysProofISA.ConstTime.checkLoopCt
  ]
  allowedCheckerMetaTheorems : Array Name := #[
    `PhysProofISA.ConstTime.checkInstrCt_event_sound,
    `PhysProofISA.ConstTime.checkInstrCt_step_alu_sound,
    `PhysProofISA.ConstTime.checkInstrCt_step_load_sound,
    `PhysProofISA.ConstTime.checkInstrCt_step_jalr_sound,
    `PhysProofISA.ConstTime.checkInstrCt_step_branch_sound,
    `PhysProofISA.ConstTime.checkBlockCt_append_step,
    `PhysProofISA.ConstTime.checkBlockCt_trace_sound,
    `PhysProofISA.ConstTime.checkLeafCt_trace_sound,
    `PhysProofISA.ConstTime.checkLoopCt_sound,
    `PhysProofISA.ConstTime.checkBlockCt_trace_sound_pmp,
    `PhysProofISA.ConstTime.checkBlockCt_trace_sound_stage3Pmp,
    `PhysProofISA.ConstTime.checkLeafCt_trace_sound_pmp,
    `PhysProofISA.ConstTime.checkLeafCt_trace_sound_stage3Pmp,
    `PhysProofISA.ConstTime.checkLoopCt_sound_pmp,
    `PhysProofISA.ConstTime.checkLoopCt_sound_stage3Pmp,
    `PhysProofOS.SuperoptCryptoCerts.mutant_ct_eq_secret_branch_rejected,
    `PhysProofSoC.RtlConstTime.rtl_checkBlockCt_trace_sound,
    `PhysProofSoC.RtlConstTime.rtl_checkLeafCt_trace_sound,
    `PhysProofSoC.RtlConstTime.rtl_checkLoopCt_trace_sound,
    `PhysProofSoC.RtlConstTime.rtl_checkLeafCt_trace_sound_stage3Pmp,
    `PhysProofSoC.RtlConstTime.rtl_checkLoopCt_trace_sound_stage3Pmp,
    -- These two bundles repeat the soundness theorems above as parts of a conjunction.
    `PhysProofSoC.RtlConstTime.rtl_const_time_headline_bundle,
    `PhysProofSoC.RtlConstTime.rtl_const_time_stage3Pmp_headline_bundle
  ]
  pinnedUnderscorePropDecls : Array String := #[]
  pinnedUnusedAnonPropDecls : Array String := #[]

private partial def forallTelescopeSafe {α : Type} (ty : Expr) (k : Array Expr → Expr → MetaM α) :
    MetaM α := do
  forallTelescope ty fun xs body => do
    let bodyRed ← withReducible (whnf body)
    if bodyRed.isForall then
      forallTelescopeSafe bodyRed fun ys concl =>
        k (xs ++ ys) concl
    else
      forallTelescopeReducing body fun ys concl =>
        k (xs ++ ys) concl

private partial def isTrueExpr (e : Expr) : MetaM Bool := do
  let er ← withReducible (whnf e)
  if er.isConstOf ``True then
    return true
  if let some (lhs, rhs) := er.app2? ``And then
    return (← isTrueExpr lhs) && (← isTrueExpr rhs)
  if (← whnf er).isConstOf ``True then
    return true
  return false

private partial def hasTrueExistsBody (ty : Expr) : MetaM Bool := do
  let tyr ← withReducible (whnf ty)
  if let some (_, pred) := tyr.app2? ``Exists then
    let pred ← if pred.isLambda then pure pred else withReducible (whnf pred)
    if pred.isLambda then
      return ← lambdaTelescope pred fun _ body => do
        if ← isTrueExpr body then return true
        hasTrueExistsBody body
  if let some (lhs, rhs) := tyr.app2? ``And then
    let lhsVac ← do if ← isTrueExpr lhs then pure true else hasTrueExistsBody lhs
    if lhsVac then
      let rhsVac ← do if ← isTrueExpr rhs then pure true else hasTrueExistsBody rhs
      return rhsVac
  return false

private partial def hasReflExistsBody (ty : Expr) : MetaM Bool := do
  let tyr ← withReducible (whnf ty)
  if let some (_, pred) := tyr.app2? ``Exists then
    let pred ← if pred.isLambda then pure pred else withReducible (whnf pred)
    if pred.isLambda then
      return ← lambdaTelescope pred fun _ body => do
        let br ← withReducible (whnf body)
        if let some (_, lhs, rhs) := br.eq? then
          if lhs == rhs then return true
        hasReflExistsBody br
  if let some (lhs, rhs) := tyr.app2? ``And then
    let lhsRefl ← do
      if ← isTrueExpr lhs then pure true
      else if let some (_, a, b) := (← withReducible (whnf lhs)).eq? then
        if a == b then pure true else hasReflExistsBody lhs
      else hasReflExistsBody lhs
    if lhsRefl then
      if ← isTrueExpr rhs then return true
      if let some (_, a, b) := (← withReducible (whnf rhs)).eq? then
        if a == b then return true
      return ← hasReflExistsBody rhs
  return false

private def isFalseAtom (e : Expr) : Bool :=
  e.isConstOf ``False || e.isConstOf ``Empty || e.isConstOf ``PEmpty

private partial def findContradictionHyp (fuel : Nat) (seenStructs : Array Name) (e : Expr) :
    MetaM (Option String) := do
  if fuel == 0 then return none
  let raw := e.consumeMData
  let er ← withReducible (whnf raw)
  -- Catch syntactic negation `Not P` and `P → False` BEFORE full `whnf` unfolds `Not`.
  if let some inner := er.app1? ``Not then
    if ← isTrueExpr inner then
      return some "negated `True` (`¬ True`) contradiction hypothesis"
    return none
  if let .forallE _ dom body _ := er then
    if !body.hasLooseBVar 0 && isFalseAtom body.consumeMData then
      if ← isTrueExpr dom then
        return some "`True → False` contradiction hypothesis"
      return none
  if isFalseAtom er then
    return some s!"direct uninhabited contradiction `{er}`"
  let ew ← whnf er
  if let .forallE _ dom body _ := ew then
    if !body.hasLooseBVar 0 && isFalseAtom body.consumeMData then
      if ← isTrueExpr dom then
        return some "`True → False` contradiction hypothesis"
      return none
  if isFalseAtom ew then
    return some s!"WHNF-unfolded contradiction `{ew}`"
  if let some (lhs, rhs) := ew.app2? ``And then
    if let some hit ← findContradictionHyp (fuel - 1) seenStructs lhs then return some hit
    return ← findContradictionHyp (fuel - 1) seenStructs rhs
  if let some (lhs, rhs) := ew.app2? ``Prod then
    if let some hit ← findContradictionHyp (fuel - 1) seenStructs lhs then return some hit
    return ← findContradictionHyp (fuel - 1) seenStructs rhs
  if let some (lhs, rhs) := ew.app2? ``PProd then
    if let some hit ← findContradictionHyp (fuel - 1) seenStructs lhs then return some hit
    return ← findContradictionHyp (fuel - 1) seenStructs rhs
  for exConst in #[``Exists, ``Sigma, ``PSigma, ``Subtype] do
    if let some (dom, pred) := ew.app2? exConst then
      if let some hit ← findContradictionHyp (fuel - 1) seenStructs dom then return some hit
      let predW ← whnf pred
      if predW.isLambda then
        let hit ← lambdaTelescope predW fun _ body =>
          findContradictionHyp (fuel - 1) seenStructs body
        if hit.isSome then return hit
  -- Unfold single-constructor non-recursive structure/inductive fields in hypothesis position.
  let fn := ew.getAppFn
  if let .const c us := fn then
    let env ← getEnv
    if !seenStructs.contains c then
      if let some (.inductInfo indVal) := env.find? c then
        if (isStructure env c || (!indVal.isRec && indVal.numIndices == 0 && indVal.ctors.length == 1)) then
          if let some ctorName := indVal.ctors[0]? then
            let args := ew.getAppArgs
            if args.size ≥ indVal.numParams then
              let ctorApp := mkAppN (mkConst ctorName us) (args.extract 0 indVal.numParams)
              let ctorTy ← inferType ctorApp
              let seen' := seenStructs.push c
              let hit ← forallTelescope ctorTy fun fxs _ => do
                for fx in fxs do
                  let fd ← fx.fvarId!.getDecl
                  if let some h ← findContradictionHyp (fuel - 1) seen' fd.type then
                    return some s!"inside structure/wrapper `{c}` field `{fd.userName}`: {h}"
                return none
              if hit.isSome then return hit
  return none

private def exprContainsAnyConst (targets : Array Name) (e : Expr) : Option Name :=
  e.getUsedConstants.find? (targets.contains ·)

private partial def findForbiddenCheckerInHyp (fuel : Nat) (seenStructs : Array Name)
    (forbidden : Array Name) (e : Expr) : MetaM (Option Name) := do
  if fuel == 0 || forbidden.isEmpty then return none
  if let some hit := exprContainsAnyConst forbidden e then
    return some hit
  let ew ← whnf e
  if let some hit := exprContainsAnyConst forbidden ew then
    return some hit
  if let some (lhs, rhs) := ew.app2? ``And then
    if let some hit ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden lhs then return some hit
    return ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden rhs
  if let some (lhs, rhs) := ew.app2? ``Prod then
    if let some hit ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden lhs then return some hit
    return ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden rhs
  if let some (lhs, rhs) := ew.app2? ``PProd then
    if let some hit ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden lhs then return some hit
    return ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden rhs
  if let some (_, lhs, rhs) := ew.eq? then
    if let some hit ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden lhs then return some hit
    return ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden rhs
  for exConst in #[``Exists, ``Sigma, ``PSigma, ``Subtype] do
    if let some (dom, pred) := ew.app2? exConst then
      if let some hit ← findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden dom then return some hit
      let predW ← whnf pred
      if predW.isLambda then
        let hit ← lambdaTelescope predW fun _ body =>
          findForbiddenCheckerInHyp (fuel - 1) seenStructs forbidden body
        if hit.isSome then return hit
  let fn := ew.getAppFn
  if let .const c us := fn then
    let env ← getEnv
    if !seenStructs.contains c then
      if let some (.inductInfo indVal) := env.find? c then
        if (isStructure env c || (!indVal.isRec && indVal.numIndices == 0 && indVal.ctors.length == 1)) then
          if let some ctorName := indVal.ctors[0]? then
            let args := ew.getAppArgs
            if args.size ≥ indVal.numParams then
              let ctorApp := mkAppN (mkConst ctorName us) (args.extract 0 indVal.numParams)
              let ctorTy ← inferType ctorApp
              let seen' := seenStructs.push c
              let hit ← forallTelescope ctorTy fun fxs _ => do
                for fx in fxs do
                  let fd ← fx.fvarId!.getDecl
                  if let some h ← findForbiddenCheckerInHyp (fuel - 1) seen' forbidden fd.type then
                    return some h
                return none
              if hit.isSome then return hit
  return none

-- Adapted directly from PhysProof/PhysProof/Linter.lean (`unusedPhysicsHyp` + dead-binding analysis).

private def peelLams (e : Expr) (maxK : Nat) : Array Expr × Expr := Id.run do
  let mut tys : Array Expr := #[]
  let mut cur := e
  for _ in [:maxK] do
    match cur.consumeMData with
    | .lam _ ty b _ =>
      tys := tys.push ty
      cur := b
    | _ => break
  return (tys, cur)

private def headForallBinders (ty : Expr) (n : Nat) : Array (Name × BinderInfo) := Id.run do
  let mut acc : Array (Name × BinderInfo) := #[]
  let mut e := ty
  for _ in [:n] do
    match e.consumeMData with
    | .forallE bn _ body bi =>
      acc := acc.push (bn, bi)
      e := body
    | _ => break
  return acc

private partial def lambdaBoundedTelescopePastLets {α : Type} (e : Expr) (n : Nat)
    (acc : Array Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  if n == 0 then
    k acc e
  else
    match e.consumeMData with
    | .lam bn ty body bi =>
      withLocalDecl bn bi ty fun fvar =>
        lambdaBoundedTelescopePastLets (body.instantiate1 fvar) (n - 1) (acc.push fvar) k
    | .letE bn ty val body nonDep =>
      withLetDecl bn ty val (nondep := nonDep) fun fvar =>
        lambdaBoundedTelescopePastLets (body.instantiate1 fvar) n acc fun xs inner =>
          k xs (Expr.letE bn ty val (inner.abstract #[fvar]) nonDep)
    | _ =>
      k acc e

private partial def hasDeadBindingAux (e : Expr) : StateM (Std.HashSet Expr) Bool := do
  if (← get).contains e then return false
  modify (·.insert e)
  match e with
  | .letE _ ty v b _ =>
    if !b.hasLooseBVar 0 then return true
    if ← hasDeadBindingAux ty then return true
    if ← hasDeadBindingAux v then return true
    hasDeadBindingAux b
  | .app f a =>
    let fn := e.getAppFn.consumeMData
    if fn.isLambda then
      let args := e.getAppArgs
      let (tys, remBody) := peelLams fn args.size
      let k := tys.size
      for j in [:k] do
        if !remBody.hasLooseBVar (k - 1 - j) then return true
      if ← hasDeadBindingAux remBody then return true
      for ty in tys do
        if ← hasDeadBindingAux ty then return true
      for arg in args do
        if ← hasDeadBindingAux arg then return true
      return false
    else
      if ← hasDeadBindingAux f then return true
      hasDeadBindingAux a
  | .lam _ ty b _ | .forallE _ ty b _ =>
    if ← hasDeadBindingAux ty then return true
    hasDeadBindingAux b
  | .proj _ _ s | .mdata _ s => hasDeadBindingAux s
  | _ => return false

private def hasDeadBinding (e : Expr) : Bool :=
  (hasDeadBindingAux e).run' {}

private partial def hasEssentialBVarAux (depth : Nat) (e : Expr) :
    StateM (Std.HashMap (Expr × Nat) Bool) Bool := do
  if e.looseBVarRange ≤ depth then return false
  let key := (e, depth)
  if let some cached := (← get)[key]? then return cached
  let res ← match e with
    | .bvar idx => pure (idx == depth)
    | .letE _ ty v b _ => do
      if ← hasEssentialBVarAux (depth + 1) b then pure true
      else if b.hasLooseBVar 0 then
        if ← hasEssentialBVarAux 0 b then
          if ← hasEssentialBVarAux depth v then pure true
          else hasEssentialBVarAux depth ty
        else pure false
      else pure false
    | .app f a => do
      let fn := e.getAppFn.consumeMData
      if fn.isLambda then
        let args := e.getAppArgs
        let (tys, remBody) := peelLams fn args.size
        let k := tys.size
        if ← hasEssentialBVarAux (depth + k) remBody then pure true
        else
          let mut found := false
          for i in [k : args.size] do
            if ← hasEssentialBVarAux depth args[i]! then
              found := true
              break
          if found then pure true
          else
            let mut live : Array Bool := Array.replicate k false
            for rev in [:k] do
              let j := k - 1 - rev
              let mut isLive := false
              if remBody.hasLooseBVar (k - 1 - j) then
                if ← hasEssentialBVarAux (k - 1 - j) remBody then
                  isLive := true
              if !isLive then
                for j' in [j + 1 : k] do
                  if live[j']! then
                    let ty' := tys[j']!
                    if ty'.hasLooseBVar (j' - 1 - j) then
                      if ← hasEssentialBVarAux (j' - 1 - j) ty' then
                        isLive := true
                        break
              live := live.set! j isLive
            for j in [:k] do
              if live[j]! then
                if ← hasEssentialBVarAux depth args[j]! then
                  found := true
                  break
                if ← hasEssentialBVarAux (depth + j) tys[j]! then
                  found := true
                  break
            pure found
      else
        if ← hasEssentialBVarAux depth f then pure true
        else hasEssentialBVarAux depth a
    | .lam _ ty b _ | .forallE _ ty b _ => do
      if ← hasEssentialBVarAux depth ty then pure true
      else hasEssentialBVarAux (depth + 1) b
    | .proj _ _ s | .mdata _ s => hasEssentialBVarAux depth s
    | _ => pure false
  modify (·.insert key res)
  return res

private partial def collectEssentialFVarsAux (e : Expr) :
    StateM (Std.HashSet Expr × Std.HashSet FVarId × Std.HashMap (Expr × Nat) Bool) Unit := do
  if !e.hasFVar then return
  if (← get).1.contains e then return
  modify fun (vis, used, bmap) => (vis.insert e, used, bmap)
  match e with
  | .fvar id => modify fun (vis, used, bmap) => (vis, used.insert id, bmap)
  | .letE _ ty v b _ =>
    collectEssentialFVarsAux b
    if b.hasLooseBVar 0 then
      let (live, bmap') := (hasEssentialBVarAux 0 b).run (← get).2.2
      modify fun (vis, used, _) => (vis, used, bmap')
      if live then
        collectEssentialFVarsAux ty
        collectEssentialFVarsAux v
  | .app f a =>
    let fn := e.getAppFn.consumeMData
    if fn.isLambda then
      let args := e.getAppArgs
      let (tys, remBody) := peelLams fn args.size
      let k := tys.size
      collectEssentialFVarsAux remBody
      for i in [k : args.size] do
        collectEssentialFVarsAux args[i]!
      let mut live : Array Bool := Array.replicate k false
      for rev in [:k] do
        let j := k - 1 - rev
        let mut isLive := false
        if remBody.hasLooseBVar (k - 1 - j) then
          let (l, bmap') := (hasEssentialBVarAux (k - 1 - j) remBody).run (← get).2.2
          modify fun (vis, used, _) => (vis, used, bmap')
          if l then isLive := true
        if !isLive then
          for j' in [j + 1 : k] do
            if live[j']! then
              let ty' := tys[j']!
              if ty'.hasLooseBVar (j' - 1 - j) then
                let (l, bmap') := (hasEssentialBVarAux (j' - 1 - j) ty').run (← get).2.2
                modify fun (vis, used, _) => (vis, used, bmap')
                if l then
                  isLive := true
                  break
        live := live.set! j isLive
      for j in [:k] do
        if live[j]! then
          collectEssentialFVarsAux tys[j]!
          collectEssentialFVarsAux args[j]!
    else
      collectEssentialFVarsAux f
      collectEssentialFVarsAux a
  | .lam _ ty b _ | .forallE _ ty b _ =>
    collectEssentialFVarsAux ty
    collectEssentialFVarsAux b
  | .proj _ _ s | .mdata _ s => collectEssentialFVarsAux s
  | _ => return

private def collectEssentialFVars (e : Expr) : Std.HashSet FVarId :=
  ((collectEssentialFVarsAux e).run ({}, {}, {})).2.2.1

private def usedEssentially (e : Expr) (fvar : FVarId) : Bool :=
  if hasDeadBinding e then (collectEssentialFVars e).contains fvar else e.containsFVar fvar

private def isStaticAnonBinder (bn : Name) : Bool :=
  bn.isAnonymous || bn.hasMacroScopes

private structure HypUsageResult where
  unusedNamed : Array Name := #[]
  hasUnderscoreProp : Bool := false
  hasUnusedAnonProp : Bool := false

private def analyzeHypUsage (ty val : Expr) : MetaM HypUsageResult := do
  let k := ty.getNumHeadForalls
  let tyBinders := headForallBinders ty k
  let hasUnder ← forallBoundedTelescope ty (some k) fun xs _ => do
    let mut found := false
    for i in [:xs.size] do
      let (bn, bi) := tyBinders[i]!
      let clean := bn.eraseMacroScopes
      if bi.isExplicit && !bn.hasMacroScopes && !clean.isAnonymous &&
          clean.toString.startsWith "_" then
        let d ← xs[i]!.fvarId!.getDecl
        if ← isProp d.type then
          found := true
    return found
  lambdaBoundedTelescopePastLets val k #[] fun xs body => do
    let concl ← instantiateForall ty xs
    let dead := hasDeadBinding body
    let essBody := if dead then collectEssentialFVars body else {}
    let mut unusedNamed : Array Name := #[]
    let mut hasUnusedAnon := false
    for i in [:xs.size] do
      let (bn, bi) := tyBinders[i]!
      if bi.isExplicit then
        let x := xs[i]!
        let decl ← x.fvarId!.getDecl
        if ← isProp decl.type then
          let usedInBody :=
            (if dead then essBody.contains x.fvarId! else body.containsFVar x.fvarId!) ||
            usedEssentially concl x.fvarId!
          let mut usedInLater := false
          for j in [i + 1 : xs.size] do
            let laterDecl ← xs[j]!.fvarId!.getDecl
            if usedEssentially laterDecl.type x.fvarId! then
              usedInLater := true
          if !usedInBody && !usedInLater then
            let clean := bn.eraseMacroScopes
            if isStaticAnonBinder bn then
              hasUnusedAnon := true
            else if !clean.toString.startsWith "_" then
              unusedNamed := unusedNamed.push clean
    return {
      unusedNamed := unusedNamed
      hasUnderscoreProp := hasUnder
      hasUnusedAnonProp := hasUnusedAnon
    }

/--
Try to derive `False` from the hypotheses of a theorem with statement `type`, and return the tactic
that did it. The conclusion is not unfolded, because hypotheses inside a definition belong to what
the theorem says. A theorem that concludes `False` states on purpose that its hypotheses contradict
each other, so it is skipped.
-/
private def refuteHypotheses? (type : Expr) : MetaM (Option String) :=
  forallTelescope type fun xs concl => Term.TermElabM.run' do
    if xs.isEmpty || concl.consumeMData.isConstOf ``False then return none
    for (label, tac) in [
        ("contradiction", ← `(tactic| contradiction)),
        ("omega", ← `(tactic| omega)),
        ("Fin.elim0", ← `(tactic| exact Fin.elim0 ‹Fin 0›)),
        ("simp_all", ← `(tactic| (simp_all; done)))] do
      let refuted ← withoutModifyingState <| tryCatchRuntimeEx
        (withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats do
          let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
          let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
          return rest.isEmpty && !(← instantiateMVars goal).hasSorry)
        (fun _ => return false)
      if refuted then return some label
    return none

/-- Rules 3 and 4 and the restated conclusion `P → P`, for the hypotheses `xs` of the conclusion `ty`. -/
private def findBadHypothesis? (cfg : AuditConfig) (allowChecker : Bool) (declName : Name)
    (xs : Array Expr) (ty : Expr) : MetaM (Option String) := do
  let tyr ← withReducible (whnf ty)
  for x in xs do
    let d ← x.fvarId!.getDecl
    if let some cHit ← findContradictionHyp 16 #[] d.type then
      return some s!"vacuous contradiction in hypothesis `{d.userName}` of `{declName}`: {cHit}"
    if !allowChecker then
      if let some chkHit ← findForbiddenCheckerInHyp 16 #[] cfg.forbiddenCheckerHeads d.type then
        return some s!"leaked internal checker `{chkHit}` in hypothesis `{d.userName}` of `{declName}`"
    if ← isProp d.type then
      let dtyr ← withReducible (whnf d.type)
      if d.binderInfo.isExplicit && dtyr == tyr then
        return some s!"syntactic restated implication `P → P` via hypothesis `{d.userName}` in `{declName}`"
  return none

/-- Replace a proof `helper a b` by the body of the theorem `helper`, so that its binders can be read. -/
private partial def unfoldTheoremHead (fuel : Nat) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if fuel == 0 then return e
  if let .const c us := e.getAppFn then
    if let some (.thmInfo val) := (← getEnv).find? c then
      return ← unfoldTheoremHead (fuel - 1)
        ((val.value.instantiateLevelParams val.levelParams us).beta e.getAppArgs)
  return e

/--
Apply rules 3 to 6 to the hypotheses inside each part of a conclusion `A ∧ B`, at any depth. Unused
hypotheses are only found where the proof of the part can be read off: from `And.intro`, directly or
through a helper theorem.
-/
private partial def auditConjuncts (cfg : AuditConfig) (allowChecker : Bool) (declName : Name)
    (type : Expr) (proof? : Option Expr) : MetaM (Option String × Bool × Bool) :=
  forallTelescope type fun xs concl => do
    let some (lhs, rhs) := (← withReducible (whnf concl)).app2? ``And | return (none, false, false)
    let (lhsPf?, rhsPf?) ← do
      let some proof := proof? | pure (none, none)
      let proof ← unfoldTheoremHead 8 (proof.beta xs)
      match proof.app4? ``And.intro with
      | some (_, _, a, b) => pure (some a, some b)
      | none => pure (none, none)
    let mut hasUnder := false
    let mut hasAnon := false
    for (part, partPf?) in [(lhs, lhsPf?), (rhs, rhsPf?)] do
      let part ← withReducible (whnf part)
      if part.isForall then
        let err? ← forallTelescope part fun ys ty => do
          -- `¬ P` is a conclusion here, so `P` is not a hypothesis.
          if (← withReducible (whnf ty)).isAppOf ``Not then
            findBadHypothesis? cfg allowChecker declName ys ty
          else
            forallTelescopeSafe ty fun zs ty => findBadHypothesis? cfg allowChecker declName (ys ++ zs) ty
        if err?.isSome then return (err?, hasUnder, hasAnon)
        if let some tac ← refuteHypotheses? part then
          return (some s!"impossible hypotheses in a part of the conclusion of `{declName}`: `{tac}` derives `False` from them",
                  hasUnder, hasAnon)
        if let some partPf := partPf? then
          let usage ← analyzeHypUsage part (← unfoldTheoremHead 8 partPf)
          hasUnder := hasUnder || usage.hasUnderscoreProp
          hasAnon := hasAnon || usage.hasUnusedAnonProp
          if !usage.unusedNamed.isEmpty then
            return (some s!"unused explicit Prop hypothesis/hypotheses {usage.unusedNamed.toList} in a part of the conclusion of `{declName}`",
                    hasUnder, hasAnon)
      let (err?, u, a) ← auditConjuncts cfg allowChecker declName part partPf?
      hasUnder := hasUnder || u
      hasAnon := hasAnon || a
      if err?.isSome then return (err?, hasUnder, hasAnon)
    return (none, hasUnder, hasAnon)

def auditSingleTheorem (cfg : AuditConfig) (declName : Name) : MetaM (Option String × Bool × Bool) := do
  let env ← getEnv
  let some info := env.find? declName
    | return (some s!"declaration `{declName}` not found in environment", false, false)
  let (.thmInfo val) := info
    | return (some s!"declaration `{declName}` is not a theorem", false, false)
  if val.type.hasSorry || val.value.hasSorry then
    return (some s!"theorem `{declName}` contains `sorry`", false, false)
  -- Raw syntactic reflexivity check `a = a`.
  let rawEq? ← forallTelescope val.type fun _ rawTy => do
    if let some (_, lhs, rhs) := rawTy.consumeMData.eq? then
      if lhs == rhs then
        return some s!"syntactic reflexivity tautology `a = a` in `{declName}`"
    return none
  if let some err := rawEq? then
    return (some err, false, false)
  -- Telescoped conclusion & hypothesis audit.
  let allowChecker := cfg.allowedCheckerMetaTheorems.contains declName
  let stmtErr? ← forallTelescopeSafe val.type fun xs ty => do
    if ← isTrueExpr ty then
      return some s!"vacuous `True` conclusion in `{declName}`"
    if ← hasTrueExistsBody ty then
      return some s!"vacuous `∃ _, True` conclusion in `{declName}`"
    if ← hasReflExistsBody ty then
      return some s!"vacuous `∃ x, x = x` conclusion in `{declName}`"
    findBadHypothesis? cfg allowChecker declName xs ty
  if let some err := stmtErr? then
    return (some err, false, false)
  if let some tac ← refuteHypotheses? val.type then
    return (some s!"impossible hypotheses in `{declName}`: `{tac}` derives `False` from them", false, false)
  let usage ← analyzeHypUsage val.type val.value
  if !usage.unusedNamed.isEmpty then
    return (some s!"unused explicit Prop hypothesis/hypotheses {usage.unusedNamed.toList} in `{declName}`",
            usage.hasUnderscoreProp, usage.hasUnusedAnonProp)
  let (partErr?, partUnder, partAnon) ← auditConjuncts cfg allowChecker declName val.type val.value
  return (partErr?, usage.hasUnderscoreProp || partUnder, usage.hasUnusedAnonProp || partAnon)

def runAuditSuite (label : String) (cfg : AuditConfig) : MetaM Unit := do
  let mut failures : Array String := #[]
  let mut foundUnder : Array String := #[]
  let mut foundAnon : Array String := #[]
  -- A checker name that no longer exists would silently forbid nothing.
  let env ← getEnv
  if (env.getModuleIdx? `PhysProofISA.ConstTime).isSome then
    for chk in cfg.forbiddenCheckerHeads do
      unless env.contains chk do
        failures := failures.push s!"forbidden checker `{chk}` does not exist"
  for thm in cfg.theorems do
    let (err?, hasU, hasA) ← auditSingleTheorem cfg thm
    if let some err := err? then
      failures := failures.push err
    if hasU then
      foundUnder := foundUnder.push thm.toString
    if hasA then
      foundAnon := foundAnon.push thm.toString
  let sortedUnder := foundUnder.qsort (· < ·)
  let pinnedUnder := cfg.pinnedUnderscorePropDecls.qsort (· < ·)
  if sortedUnder != pinnedUnder then
    let unpinned := sortedUnder.filter (!pinnedUnder.contains ·)
    let stale := pinnedUnder.filter (!sortedUnder.contains ·)
    failures := failures.push s!"underscore Prop hypothesis confinement mismatch (found {sortedUnder.size}, pinned {pinnedUnder.size}) — unpinned: {unpinned.toList}; stale: {stale.toList}"
  let sortedAnon := foundAnon.qsort (· < ·)
  let pinnedAnon := cfg.pinnedUnusedAnonPropDecls.qsort (· < ·)
  if sortedAnon != pinnedAnon then
    let unpinned := sortedAnon.filter (!pinnedAnon.contains ·)
    let stale := pinnedAnon.filter (!sortedAnon.contains ·)
    failures := failures.push s!"unused anonymous Prop hypothesis confinement mismatch (found {sortedAnon.size}, pinned {pinnedAnon.size}) — unpinned: {unpinned.toList}; stale: {stale.toList}"
  if !failures.isEmpty then
    let joined := String.intercalate "\n  - " failures.toList
    throwError s!"Layer 2 Epistemic Gate [{label}] FAILED ({failures.size} violation(s)):\n  - {joined}"
  IO.println s!"Layer 2 Epistemic Gate [{label}] PASSED: {cfg.theorems.size} theorems audited, 0 violations, {sortedUnder.size} confined underscore binder(s), {sortedAnon.size} confined anon binder(s)."

def runSelfTests : TermElabM Unit := withoutModifyingEnv do
  let elabClosed (stx : TSyntax `term) (exp? : Option Expr := none) : TermElabM Expr := do
    let e ← Term.elabTerm stx exp?
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let addTestThm (declNm : Name) (ty val : Expr) : MetaM Unit :=
    addDecl <| Declaration.thmDecl ⟨⟨declNm, [], ty⟩, val, [declNm]⟩
  let addTestDef (declNm : Name) (ty val : Expr) : MetaM Unit :=
    addDecl <| Declaration.defnDecl ⟨⟨declNm, [], ty⟩, val, ReducibilityHints.regular 0, DefinitionSafety.safe, [declNm]⟩

  -- Register synthetic checker symbol and wrapper def inside withoutModifyingEnv.
  let fakeChecker := `_epistemicSelfTest_checkBlockCtOk
  let fcTy ← elabClosed (← `(Nat → Bool))
  let fcVal ← elabClosed (← `(fun (_ : Nat) => true)) (some fcTy)
  addTestDef fakeChecker fcTy fcVal

  let safePreName := `_epistemicSelfTest_SafePre
  let spTy ← elabClosed (← `(Nat → Prop))
  let spVal ← elabClosed (← `(fun (n : Nat) => n = n ∧ False)) (some spTy)
  addTestDef safePreName spTy spVal

  let wrappedChkName := `_epistemicSelfTest_WrappedChecker
  let wcTy ← elabClosed (← `(Nat → Prop))
  let wcVal := Expr.lam `n (mkConst ``Nat)
    (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
      (mkApp (mkConst fakeChecker) (.bvar 0))
      (mkConst ``Bool.true)) .default
  addTestDef wrappedChkName wcTy wcVal

  -- Also test a genuine 1-constructor structure smuggling `False` in a field.
  let badStructName := `_epistemicSelfTest_BadWrap
  let badStructCtor := badStructName ++ `mk
  addDecl <| Declaration.inductDecl [] 1 [
    InductiveType.mk badStructName
      (Expr.forallE `n (mkConst ``Nat) (.sort .zero) .default)
      [Constructor.mk badStructCtor
        (Expr.forallE `n (mkConst ``Nat)
          (Expr.forallE `ok (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (.bvar 0) (.bvar 0))
            (Expr.forallE `boom (mkConst ``False)
              (mkApp (mkConst badStructName) (.bvar 2)) .default) .default) .default)]
  ] false

  let cfg : AuditConfig := AuditConfig.mk #[] #[fakeChecker] #[] #[] #[]

  -- `reason` starts the expected error, so that another rule cannot kill the mutant instead.
  let assertKilledBy := fun (reason lbl : String) (nm : Name) => (do
    let (err?, _, _) ← auditSingleTheorem cfg nm
    let some err := err?
      | throwError s!"Layer 2 self-test FAILED: mutant `{lbl}` ({nm}) slipped past gate!"
    unless err.startsWith reason do
      throwError s!"Layer 2 self-test FAILED: mutant `{lbl}` ({nm}) was rejected for another reason: {err}" : MetaM Unit)

  -- Mutant 1: direct `(h : False)` + `False.elim`
  let m1Ty ← elabClosed (← `(False → (0 : Nat) = 1))
  let m1Val ← elabClosed (← `(fun h => False.elim h)) (some m1Ty)
  addTestThm `_m1_direct_false m1Ty m1Val
  assertKilledBy "vacuous contradiction" "direct (h : False)" `_m1_direct_false

  -- Mutant 2: wrapper `def SafePre (n : Nat) := n = n ∧ False`
  let m2Ty := Expr.forallE `n (mkConst ``Nat)
    (Expr.forallE `h (mkApp (mkConst safePreName) (.bvar 0))
      (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 1)) .default) .default
  let m2Val := Expr.lam `n (mkConst ``Nat)
    (Expr.lam `h (mkApp (mkConst safePreName) (.bvar 0))
      (mkApp2 (mkConst ``False.elim [0])
        (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 1))
        (mkApp3 (mkConst ``And.right)
          (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (.bvar 1) (.bvar 1))
          (mkConst ``False) (.bvar 0))) .default) .default
  addTestThm `_m2_wrapped_def_false m2Ty m2Val
  assertKilledBy "vacuous contradiction" "wrapper def SafePre := ... ∧ False" `_m2_wrapped_def_false

  -- Mutant 3: `structure BadWrap` smuggling `False` in field (via `cases` / recursor)
  let m3Ty := Expr.forallE `n (mkConst ``Nat)
    (Expr.forallE `h (mkApp (mkConst badStructName) (.bvar 0))
      (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 1)) .default) .default
  let m3Rec := mkConst (badStructName ++ `rec) [.zero]
  let m3Motive := Expr.lam `w (mkApp (mkConst badStructName) (.bvar 1))
    (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 1)) .default
  let m3Minor := Expr.lam `ok (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (.bvar 1) (.bvar 1))
    (Expr.lam `boom (mkConst ``False)
      (mkApp2 (mkConst ``False.elim [0])
        (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 1))
        (.bvar 0)) .default) .default
  let m3Val := Expr.lam `n (mkConst ``Nat)
    (Expr.lam `h (mkApp (mkConst badStructName) (.bvar 0))
      (mkAppN m3Rec #[.bvar 1, m3Motive, m3Minor, .bvar 0]) .default) .default
  addTestThm `_m3_wrapped_struct_false m3Ty m3Val
  assertKilledBy "vacuous contradiction" "wrapper structure BadWrap with False field" `_m3_wrapped_struct_false

  -- Mutant 4: leaked direct `checkBlockCtOk n = true`
  let m4Ty := Expr.forallE `n (mkConst ``Nat)
    (Expr.forallE `hchk (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
        (mkApp (mkConst fakeChecker) (.bvar 0)) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 1) (mkNatLit 0)) (.bvar 1))
      .default) .default
  let m4Val := Expr.lam `n (mkConst ``Nat)
    (Expr.lam `hchk (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
        (mkApp (mkConst fakeChecker) (.bvar 0)) (mkConst ``Bool.true))
      (mkApp (mkConst ``Nat.add_zero) (.bvar 1)) .default) .default
  addTestThm `_m4_leaked_checker_direct m4Ty m4Val
  assertKilledBy "leaked internal checker" "leaked checkBlockCtOk = true (direct)" `_m4_leaked_checker_direct

  -- Mutant 5: leaked `checkBlockCtOk` inside wrapper `def`
  let m5Ty := Expr.forallE `n (mkConst ``Nat)
    (Expr.forallE `hw (mkApp (mkConst wrappedChkName) (.bvar 0))
      (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 1) (mkNatLit 0)) (.bvar 1))
      .default) .default
  let m5Val := Expr.lam `n (mkConst ``Nat)
    (Expr.lam `hw (mkApp (mkConst wrappedChkName) (.bvar 0))
      (mkApp (mkConst ``Nat.add_zero) (.bvar 1)) .default) .default
  addTestThm `_m5_leaked_checker_wrapped m5Ty m5Val
  assertKilledBy "leaked internal checker" "leaked checkBlockCtOk = true (wrapped def)" `_m5_leaked_checker_wrapped

  -- Mutant 6: restated conclusion `P → P`
  let m6Ty ← elabClosed (← `(∀ P : Prop, P → P))
  let m6Val ← elabClosed (← `(fun (_ : Prop) (h : _) => h)) (some m6Ty)
  addTestThm `_m6_restated_imp m6Ty m6Val
  assertKilledBy "syntactic restated implication" "restated conclusion P → P" `_m6_restated_imp

  -- Mutant 7: vacuous `True` conclusion
  let m7Ty ← elabClosed (← `(∀ _n : Nat, True))
  let m7Val ← elabClosed (← `(fun _ => trivial)) (some m7Ty)
  addTestThm `_m7_vacuous_true m7Ty m7Val
  assertKilledBy "vacuous `True` conclusion" "vacuous True conclusion" `_m7_vacuous_true

  -- Mutant 8: vacuous `∃ n, n = n`
  let m8Ty ← elabClosed (← `(∃ n : Nat, n = n))
  let m8Val ← elabClosed (← `(⟨0, rfl⟩)) (some m8Ty)
  addTestThm `_m8_exists_refl m8Ty m8Val
  assertKilledBy "vacuous `∃ x, x = x` conclusion" "vacuous ∃ n, n = n" `_m8_exists_refl

  -- Mutant 9: syntactic `a = a`
  let m9Ty ← elabClosed (← `(∀ n : Nat, n = n))
  let m9Val ← elabClosed (← `(fun n => rfl)) (some m9Ty)
  addTestThm `_m9_eq_refl m9Ty m9Val
  assertKilledBy "syntactic reflexivity" "syntactic a = a" `_m9_eq_refl

  -- Mutant 10: unused explicit Prop hyp with dead `let _ := hUnused` (clean binder name, no macro scopes)
  let (m10Ty, m10Val) ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let gt ← mkAppM ``GT.gt #[n, mkNatLit 0]
    withLocalDeclD `hUnused gt fun hUnused => do
      let concl ← mkEq (mkApp2 (mkConst ``Nat.add) n (mkNatLit 0)) n
      let proof := mkApp (mkConst ``Nat.add_zero) n
      let deadLet := Expr.letE `_ gt hUnused proof true
      pure (← mkForallFVars #[n, hUnused] concl, ← mkLambdaFVars #[n, hUnused] deadLet)
  addTestThm `_m10_unused_prop_dead_let m10Ty m10Val
  assertKilledBy "unused explicit Prop" "unused explicit Prop hyp (dead let)" `_m10_unused_prop_dead_let

  -- Mutant 11: unallowlisted `_`-prefixed Prop hyp caught by two-sided confinement
  let (m11Ty, m11Val) ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let gt ← mkAppM ``GT.gt #[n, mkNatLit 0]
    withLocalDeclD `_hSneaky gt fun hSneaky => do
      let concl ← mkEq (mkApp2 (mkConst ``Nat.add) n (mkNatLit 0)) n
      let proof := mkApp (mkConst ``Nat.add_zero) n
      pure (← mkForallFVars #[n, hSneaky] concl, ← mkLambdaFVars #[n, hSneaky] proof)
  addTestThm `_m11_unallowlisted_underscore m11Ty m11Val
  let (_, hasU, _) ← auditSingleTheorem cfg `_m11_unallowlisted_underscore
  unless hasU do
    throwError "Layer 2 self-test FAILED: unallowlisted underscore Prop hyp was not detected!"

  -- Mutant 12: unallowlisted unused anonymous `(_ : n > 0)` Prop hyp caught by two-sided confinement
  let (m12Ty, m12Val) ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let gt ← mkAppM ``GT.gt #[n, mkNatLit 0]
    withLocalDeclD Name.anonymous gt fun hAnon => do
      let concl ← mkEq (mkApp2 (mkConst ``Nat.add) n (mkNatLit 0)) n
      let proof := mkApp (mkConst ``Nat.add_zero) n
      pure (← mkForallFVars #[n, hAnon] concl, ← mkLambdaFVars #[n, hAnon] proof)
  addTestThm `_m12_unallowlisted_anon m12Ty m12Val
  let (_, _, hasA) ← auditSingleTheorem cfg `_m12_unallowlisted_anon
  unless hasA do
    throwError "Layer 2 self-test FAILED: unallowlisted unused anonymous Prop hyp was not detected!"

  -- Mutants 13 to 18: hypotheses that no value satisfies.
  let mut impossible := 0
  for (label, stx) in [
      ("n < 0", ← `((fun n h => absurd h (Nat.not_lt_zero n) : ∀ n : Nat, n < 0 → n = 7))),
      ("n = 0 and n = 1", ← `((fun n h₀ h₁ => by omega : ∀ n : Nat, n = 0 → n = 1 → n = 7))),
      ("i : Fin 0", ← `((fun i => i.elim0 : ∀ i : Fin 0, i.val = 7))),
      ("1 = 2", ← `((fun n h => absurd h (by decide) : ∀ n : Nat, (1 : Nat) = 2 → n = 7))),
      ("decide (n < 0) = true", ← `((fun n h => by simp at h : ∀ n : Nat, decide (n < 0) = true → n = 7))),
      ("m = m + 1", ← `((fun n h => absurd (h 0) (by decide) : ∀ n : Nat, (∀ m : Nat, m = m + 1) → n = 7)))] do
    impossible := impossible + 1
    let val ← elabClosed stx
    let nm := (`_impossible_hyps).appendIndexAfter impossible
    addTestThm nm (← inferType val) val
    let (err?, _, _) ← auditSingleTheorem cfg nm
    unless (err?.getD "").startsWith "impossible hypotheses" do
      throwError s!"Layer 2 self-test FAILED: impossible hypotheses `{label}` were not detected ({err?})"

  -- Mutants 19 to 23: the same faults inside one part of a conjunction.
  let fakeOk := mkIdent fakeChecker
  let hUnused := mkIdent `hUnused  -- a clean name, without macro scopes
  let mut inConjunct := 0
  for (label, reason, stx) in [
      ("n < 0", "impossible hypotheses",
        ← `((⟨fun n h => absurd h (Nat.not_lt_zero n), Nat.add_zero⟩ :
              (∀ n : Nat, n < 0 → n = 7) ∧ (∀ n : Nat, n + 0 = n)))),
      ("False, two levels deep", "vacuous contradiction",
        ← `((⟨Nat.add_zero, Nat.zero_add, fun _ h => h.elim⟩ :
              (∀ n : Nat, n + 0 = n) ∧ (∀ n : Nat, 0 + n = n) ∧ (∀ n : Nat, False → n = 7)))),
      ("leaked checker", "leaked internal checker",
        ← `((⟨Nat.add_zero, fun n _ => Nat.zero_add n⟩ :
              (∀ n : Nat, n + 0 = n) ∧ (∀ n : Nat, $fakeOk n = true → 0 + n = n)))),
      ("restated conclusion", "syntactic restated implication",
        ← `((⟨Nat.add_zero, fun _ h => h⟩ : (∀ n : Nat, n + 0 = n) ∧ (∀ n : Nat, n = 7 → n = 7)))),
      ("unused hypothesis", "unused explicit Prop",
        ← `((⟨Nat.add_zero, fun n _ => Nat.zero_add n⟩ :
              (∀ n : Nat, n + 0 = n) ∧ (∀ (n : Nat) ($hUnused : n = 7), 0 + n = n))))] do
    inConjunct := inConjunct + 1
    let val ← elabClosed stx
    let nm := (`_in_conjunct).appendIndexAfter inConjunct
    addTestThm nm (← inferType val) val
    assertKilledBy reason s!"{label} inside a conjunct" nm

  -- Clean control: a used, satisfiable hypothesis inside a conjunct MUST PASS.
  let partVal ← elabClosed (← `((⟨Nat.add_zero, fun _ h => Nat.succ_lt_succ h⟩ :
    (∀ n : Nat, n + 0 = n) ∧ (∀ n : Nat, n < 7 → n + 1 < 8))))
  addTestThm `_clean_conjunct (← inferType partVal) partVal
  if let (some err, _, _) ← auditSingleTheorem cfg `_clean_conjunct then
    throwError s!"Layer 2 self-test FAILED: clean conjunct control rejected: {err}"

  -- Clean control: a theorem may conclude `False` from hypotheses that contradict each other.
  let absurdVal ← elabClosed (← `((fun n h => Nat.not_lt_zero n h : ∀ n : Nat, n < 0 → False)))
  addTestThm `_clean_concludes_false (← inferType absurdVal) absurdVal
  if let (some err, _, _) ← auditSingleTheorem cfg `_clean_concludes_false then
    throwError s!"Layer 2 self-test FAILED: a theorem that concludes `False` was rejected: {err}"

  -- Clean control: legitimate negation `a ≠ b` + used Prop hyp + nontrivial conclusion MUST PASS.
  let (cTy, cVal) ← withLocalDeclD `a (mkConst ``Nat) fun a => do
    withLocalDeclD `b (mkConst ``Nat) fun b => do
      let neTy ← mkAppM ``Ne #[a, b]
      let eqTy ← mkEq a (mkApp2 (mkConst ``Nat.add) b (mkNatLit 1))
      withLocalDeclD `hne neTy fun hne => do
        withLocalDeclD `h eqTy fun h => do
          let concl := mkApp2 (mkConst ``And) neTy eqTy
          let proof := mkApp4 (mkConst ``And.intro) neTy eqTy hne h
          pure (← mkForallFVars #[a, b, hne, h] concl, ← mkLambdaFVars #[a, b, hne, h] proof)
  addTestThm `_clean_control cTy cVal
  let (cErr?, cU, cA) ← auditSingleTheorem cfg `_clean_control
  if let some err := cErr? then
    throwError s!"Layer 2 self-test FAILED: clean control rejected: {err}"
  if cU || cA then
    throwError "Layer 2 self-test FAILED: clean control falsely flagged underscore/anon hyp"

  IO.println "Layer 2 Epistemic Gate self-test PASSED: 23/23 adversarial mutants killed, 3/3 clean controls passed."

end PhysProofSystem.EpistemicGate
