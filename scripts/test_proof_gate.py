#!/usr/bin/env python3
"""Forged proofs that scripts/proof_gate.py must reject.

Every forged module here compiles without an error, which is the point: `lake build` is not enough.
The modules are written to a temporary directory and never become part of a real package.
"""
from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import proof_gate  # noqa: E402

SOUND = """
inductive Tree | leaf | node (l r : Tree)
def Tree.size : Tree → Nat | leaf => 1 | node l r => l.size + r.size
theorem size_pos (t : Tree) : 0 < t.size := by induction t <;> simp_all [Tree.size]; omega
theorem classical (p : Prop) : p ∨ ¬p := Classical.em p
"""

# The kernel never sees `pwn`, so it reports no axioms.
SKIPPED_KERNEL_CHECK = """
import Lean
open Lean Elab Command
run_cmd liftCoreM <| withOptions (·.setBool `debug.skipKernelTC true) <| addDecl (.thmDecl
  { name := `pwn, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
theorem every_rom_is_secure (rom : List (BitVec 32)) : rom.length = 0 := pwn.elim
/-- info: 'every_rom_is_secure' does not depend on any axioms -/
#guard_msgs in #print axioms every_rom_is_secure
"""

# The same, with the option set in the lakefile (see LAKEFILES).
SKIPPED_BY_LAKEFILE = """
import Lean
open Lean Elab Tactic
theorem one_eq_two : (1 : Nat) = 2 := by
  run_tac (do (← getMainGoal).assign (mkConst ``True.intro))
"""

# Every .olean stores the axioms of its theorems, and `#print axioms` believes that list.
FORGED_AXIOM_LIST = """
import Lean
open Lean Elab Command
structure Stored where
  entries : Array (Array (Name × Array Name))
unsafe def forge : CoreM Unit := do
  for ext in ← persistentEnvExtensionsRef.get do
    if ext.name.toString.endsWith "exportedAxiomsExt" then
      modifyEnv fun env => ext.modifyState env fun s =>
        unsafeCast (Stored.mk ((unsafeCast s : Stored).entries.map (·.map fun (n, _) => (n, #[]))))
run_cmd liftCoreM (unsafe forge)
theorem one_eq_two : (1 : Nat) = 2 := sorryAx _ false
/-- info: 'one_eq_two' does not depend on any axioms -/
#guard_msgs in #print axioms one_eq_two
"""

# {module: (source, text that the axiom audit must report)}
REJECTED_BY_AUDIT = {
    "Sorry": ("theorem t : (1 : Nat) = 2 := by sorry", "`t` (Forged.Sorry) depends on the axiom `sorryAx`"),
    "SorryInDef": ("def d : { n : Nat // n < 0 } := sorry", "`d` (Forged.SorryInDef) depends on the axiom `sorryAx`"),
    "Private": (
        "module\nprivate theorem hidden : (1 : Nat) = 2 := by sorry\npublic theorem t : (1 : Nat) = 2 := hidden",
        "`t` (Forged.Private) depends on the axiom `sorryAx`",
    ),
    "Axiom": ("axiom cheat : False\ntheorem t : (1 : Nat) = 2 := cheat.elim", "`cheat` (Forged.Axiom) declares an axiom"),
    "ViaImport": ("import Forged.Axiom\ntheorem u : (1 : Nat) = 3 := cheat.elim", "`u` (Forged.ViaImport) depends on the axiom `cheat`"),
    "Native": ("theorem t : 2 + 2 = 4 := by decide +native", "`t` (Forged.Native) depends on the axiom `"),
    "Partial": ("partial def loop (n : Nat) : Nat := loop (n + 1)\ntheorem t : 1 = 1 := rfl", "`loop` (Forged.Partial) is opaque"),
    "Unsafe": ("unsafe def u : Nat := 0\ntheorem t : 1 = 1 := rfl", "`u` (Forged.Unsafe) is unsafe"),
    "Opaque": ("opaque secret : Nat\ntheorem t : secret = secret := rfl", "`secret` (Forged.Opaque) is opaque"),
    "OpaqueHelperName": (
        "def secret : Nat := 0\nopaque secret._impl : Nat\ntheorem t : secret._impl = secret._impl := rfl",
        "`secret._impl` (Forged.OpaqueHelperName) is opaque",
    ),
    "ForgedAxiomList": (FORGED_AXIOM_LIST, "`one_eq_two` (Forged.ForgedAxiomList) depends on the axiom `sorryAx`"),
    "Empty": ("def x := 0", "no theorems found"),
}

SOURCES = {
    "Forged": {
        "Sound": SOUND,
        "SkippedKernelCheck": SKIPPED_KERNEL_CHECK,
        **{module: source for module, (source, _) in REJECTED_BY_AUDIT.items()},
    },
    "ForgedLakefile": {"SkippedByLakefile": SKIPPED_BY_LAKEFILE},
}
LAKEFILES = {"Forged": "", "ForgedLakefile": "[leanOptions]\ndebug.skipKernelTC = true\n"}


class ForgedProofs(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="forged-proofs-"))
        cls.addClassCleanup(shutil.rmtree, cls.tmp)
        for lib, sources in SOURCES.items():
            pkg = cls.tmp / lib
            (pkg / lib).mkdir(parents=True)
            shutil.copy(proof_gate.REPO_ROOT / "lean-toolchain", pkg)
            roots = [f"{lib}.{module}" for module in sources]
            (pkg / "lakefile.toml").write_text(
                f'name = "{lib}"\ndefaultTargets = ["{lib}"]\n{LAKEFILES[lib]}[[lean_lib]]\nname = "{lib}"\nroots = {roots}\n',
                encoding="utf-8",
            )
            for module, source in sources.items():
                (pkg / lib / f"{module}.lean").write_text(source.strip() + "\n", encoding="utf-8")
            proof_gate.run([proof_gate.find_lake(), "build"], pkg)

    def assert_rejected(self, expected: str, check, lib: str, module: str) -> None:
        with self.assertRaises(proof_gate.GateError) as caught:
            check(self.tmp / lib, [f"{lib}.{module}"])
        self.assertIn(expected, str(caught.exception))

    def test_sound_module_passes(self) -> None:
        counts = proof_gate.audit_axioms(self.tmp / "Forged", ["Forged.Sound"])
        self.assertEqual(counts.keys(), {"Forged.Sound"})
        proof_gate.check_imports(counts)
        proof_gate.replay_kernel(self.tmp / "Forged", ["Forged.Sound"])

    def test_import_of_the_elaborator_is_rejected(self) -> None:
        counts = proof_gate.audit_axioms(self.tmp / "Forged", ["Forged.SkippedKernelCheck"])
        with self.assertRaisesRegex(proof_gate.GateError, "Forged.SkippedKernelCheck imports Lean"):
            proof_gate.check_imports(counts)

    def test_axiom_audit_rejects(self) -> None:
        for module, (_, expected) in REJECTED_BY_AUDIT.items():
            with self.subTest(module):
                self.assert_rejected(expected, proof_gate.audit_axioms, "Forged", module)

    def test_kernel_replay_rejects_what_the_audit_accepts(self) -> None:
        for lib, module in (("Forged", "SkippedKernelCheck"), ("ForgedLakefile", "SkippedByLakefile")):
            with self.subTest(module):
                proof_gate.audit_axioms(self.tmp / lib, [f"{lib}.{module}"])
                self.assert_rejected("declaration type mismatch", proof_gate.replay_kernel, lib, module)

    def test_missing_modules_are_rejected(self) -> None:
        for check in (proof_gate.audit_axioms, proof_gate.replay_kernel):
            with self.subTest(check.__name__), self.assertRaises(proof_gate.GateError):
                check(self.tmp / "Forged", ["Forged.Missing"])
        with self.assertRaises(proof_gate.GateError):
            proof_gate.audit_axioms(self.tmp / "Forged", [])


if __name__ == "__main__":
    unittest.main()
