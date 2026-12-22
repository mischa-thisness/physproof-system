import Lean

/-!
# Axiom audit of compiled PhysProof modules

Loads compiled modules and checks every constant in them, not a hand-written list of names.
`scripts/proof_gate.py` calls it as

    lake env lean --run scripts/audit_env.lean <module>...

and passes every module that the package builds. Modules reached through imports are audited as
well, unless they come from the Lean toolchain. The audit fails on

* a module that does not load, no modules at all, or no theorems at all;
* an `axiom` declared outside the toolchain;
* a constant that depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`
  (`sorry` and `native_decide` show up here);
* an `unsafe`, `partial` or `opaque` constant. The kernel replay skips the first two, and theorems
  about an `opaque` constant say nothing about the value that runs. The proof packages need none of
  them. The compiler adds helpers of these kinds next to ordinary definitions; those are accepted
  (see `isCompilerHelper`).

The dependency walk reads the stored terms. It does not use `Lean.collectAxioms`, which trusts an
axiom list that each audited module wrote into its own `.olean`. The modules are loaded as data:
none of their initializers, macros or environment extensions run here.
-/

open Lean

namespace PhysProofSystem.AuditEnv

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Longest list of names printed for one kind of violation. -/
def maxShown : Nat := 20

/-- Constants and the constants that mention them directly. -/
structure Graph where
  users : Std.HashMap Name (Array Name) := {}
  axioms : Array Name := #[]

/-- Follow the terms of every constant in `roots`, including those of toolchain constants. -/
partial def buildGraph (env : Environment) (roots : Array ConstantInfo) : Except String Graph := do
  let mut g : Graph := {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  for ci in roots do seen := seen.insert ci.name
  while h : todo.size > 0 do
    let ci := todo[todo.size - 1]
    todo := todo.pop
    if ci matches .axiomInfo _ then g := { g with axioms := g.axioms.push ci.name }
    for dep in ci.getUsedConstantsAsSet do
      g := { g with users := g.users.alter dep fun us? => some ((us?.getD #[]).push ci.name) }
      unless seen.contains dep do
        seen := seen.insert dep
        let some depInfo := env.find? dep | throw s!"`{ci.name}` mentions the unknown constant `{dep}`"
        todo := todo.push depInfo
  return g

/-- Every constant that depends on `ax`, directly or not. -/
def Graph.dependents (g : Graph) (ax : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert ax
  let mut todo := #[ax]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    for u in g.users.getD n #[] do
      unless seen.contains u do
        seen := seen.insert u
        todo := todo.push u
  return seen

/--
Lean compiles a recursive definition `f` through `f._unsafe_rec`, and `T.ctorIdx` through
`T.ctorIdx._impl`. Accept such a helper only next to a definition of its own module that the kernel
checks. A source-level `partial def f` does not qualify, because its `f` is opaque. The helper itself
must be an `unsafe` or `partial` definition: the kernel does not let a theorem or a safe definition
mention one, so it cannot support a proof. An `opaque` constant with such a name could.
-/
def isCompilerHelper (env : Environment) (ci : ConstantInfo) : Bool :=
  match ci.name, ci with
  | .str base "_unsafe_rec", .defnInfo _ | .str base "_impl", .defnInfo _ =>
    env.getModuleIdxFor? base == env.getModuleIdxFor? ci.name &&
      match env.find? base with
      | some (.defnInfo d) => d.safety == .safe
      | _ => false
  | _, _ => false

/-- Why a constant is not acceptable whatever its axioms are. -/
def kindProblem? (env : Environment) (ci : ConstantInfo) : Option String :=
  if ci matches .axiomInfo _ then some "declares an axiom"
  else if isCompilerHelper env ci then none
  else if ci.isUnsafe then some "is unsafe"
  else if ci.isPartial then some "is partial"
  else if ci matches .opaqueInfo _ then some "is opaque"
  else none

def audit (modules : Array Name) : IO UInt32 := do
  let failures ← IO.mkRef 0
  let fail (msg : String) : IO Unit := do
    failures.modify (· + 1)
    IO.eprintln s!"  - {msg}"
  if modules.isEmpty then
    fail "no modules given"
    return 1
  let toolchain ← IO.FS.realPath (← findSysroot)
  initSearchPath toolchain
  let env ← importModules (modules.map fun m => { module := m }) {}
  -- Select the modules to audit: everything that was loaded from outside the toolchain.
  let mut audited : Array (Name × ModuleData) := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    let file ← IO.FS.realPath (← findOLean m)
    unless file.toString.startsWith (toolchain.toString ++ System.FilePath.pathSeparator.toString) do
      audited := audited.push (m, data)
  for m in modules do
    unless audited.any (·.1 == m) do fail s!"module `{m}` was not audited"
  let roots := audited.flatMap (·.2.constants)
  for (m, data) in audited do
    for ci in data.constants do
      if let some problem := kindProblem? env ci then fail s!"`{ci.name}` ({m}) {problem}"
  match buildGraph env roots with
  | .error e => fail e
  | .ok graph =>
    for ax in graph.axioms.filter (!allowedAxioms.contains ·) do
      let dependents := graph.dependents ax
      for (m, data) in audited do
        let bad := data.constants.filter fun ci => ci.name != ax && dependents.contains ci.name
        for ci in bad.take maxShown do fail s!"`{ci.name}` ({m}) depends on the axiom `{ax}`"
        if bad.size > maxShown then fail s!"... and {bad.size - maxShown} more constants of {m}"
  let mut theorems := 0
  for (m, data) in audited do
    let n := (data.constants.filter (· matches .thmInfo _)).size
    theorems := theorems + n
    let imports := ",".intercalate (data.imports.toList.map (·.module.toString))
    IO.println s!"module {m} constants={data.constants.size} theorems={n} imports={imports}"
  if theorems == 0 then fail "no theorems found"
  let n ← failures.get
  if n > 0 then
    IO.eprintln s!"Axiom audit FAILED: {n} finding(s)."
    return 1
  IO.println s!"Axiom audit PASSED: modules={audited.size} constants={roots.size} theorems={theorems}"
  return 0

end PhysProofSystem.AuditEnv

def main (args : List String) : IO UInt32 :=
  PhysProofSystem.AuditEnv.audit (args.toArray.map String.toName)
