#!/usr/bin/env python3
"""Controls for `rv64_enum_search.cpp`: it finds what is known to exist and nothing for a wrong specification."""

from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import rv64_cegis_superopt as cegis  # noqa: E402

CXX = next((c for c in ("g++", "clang++") if shutil.which(c)), None)
SMALL = ("--ops", "add sub sltu", "--imm", "slli 3 srli 3 61 addi 1 8")


@unittest.skipUnless(CXX, "no C++ compiler (g++ or clang++)")
class TestRv64EnumSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.dir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.dir.cleanup)
        cls.exe = pathlib.Path(cls.dir.name) / "rv64_enum_search"
        source = SCRIPT_DIR / "rv64_enum_search.cpp"
        subprocess.run([CXX, "-O3", "-march=native", "-std=c++17", "-pthread", "-o", str(cls.exe), str(source)], check=True)
        cls.specs = {s.name: s for s in cegis.build_crypto_target_specs()}

    def search(self, *args: str) -> tuple[int, list[list[int]]]:
        """The length of the programs found (0 if none) and their machine words."""
        res = subprocess.run([str(self.exe), *args], capture_output=True, text=True)
        self.assertIn(res.returncode, (0, 1), res.stderr)
        length = re.search(r"length (\d+): \d+ programs", res.stdout)
        self.assertEqual(res.returncode, 0 if length else 1, res.stdout)
        words = [[int(w, 16) for w in line.split()] for line in re.findall(r"words: (.*)", res.stdout)]
        self.assertEqual(bool(length), bool(words), res.stdout)
        return (int(length[1]) if length else 0), words

    def assert_verified(self, name: str, programs: list[list[int]]) -> None:
        for words in programs:
            verdict = cegis.verify_candidate_python(self.specs[name], words)
            self.assertTrue(verdict.ok, f"{name}: {[hex(w) for w in words]}: {verdict.reason}")

    def test_planted_programs_are_found(self) -> None:
        res = subprocess.run([str(self.exe), "--self-test", "1000"], capture_output=True, text=True)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual(res.stdout, "self-test: 1000 planted programs, all found, 0 inconclusive\n")

    def test_known_kernels_are_found(self) -> None:
        for name, args, length in (
            ("p61_add_mod", ("p61_add", "6", *SMALL), 6),
            ("p61_mod_reduce", ("p61_mod", "7", *SMALL), 7),
            ("ct_select64", ("ct_select", "5", "--max-mul", "0", "--imm", "addi -1 sltiu 1"), 5),
            ("ct_eq64", ("ct_eq", "4"), 2),
        ):
            with self.subTest(name):
                found, programs = self.search(*args)
                self.assertEqual(found, length)
                self.assert_verified(name, programs)
                # Never longer than the program in the repository (whose length includes `ret`).
                self.assertLess(found, len(cegis.cegis_synthesize_target(self.specs[name], backend="python").opt_words))

    def test_the_multiplication_is_found(self) -> None:
        # One of 60 parts of the search at length 8, chosen because it contains a solution.
        found, programs = self.search("p61_mul", "8", "--part", "19/60", "--ops", "add sltu mul mulhu", "--imm", "slli 3 srli 3")
        self.assertEqual(found, len(cegis.opt_p61_mul_words()) - 1)
        self.assert_verified("p61_mul", programs)

    def test_a_wrong_specification_finds_nothing(self) -> None:
        # The same searches, with one expected result changed on one of the test vectors.
        self.assertEqual(self.search("p61_add", "6", *SMALL, "--wrong"), (0, []))
        self.assertEqual(self.search("ct_select", "4", "--imm", "addi -1 sltiu 1", "--wrong"), (0, []))
        self.assertEqual(self.search("ct_eq", "4", "--wrong"), (0, []))

    def test_a_missing_instruction_is_noticed(self) -> None:
        self.assertEqual(self.search("p61_add", "6", "--ops", "add sub sltu", "--imm", "slli 3 srli 3 61"), (0, []))

    def test_bad_arguments_are_refused(self) -> None:
        for args in (("p61_add",), ("nothing", "3"), ("p61_add", "3", "--ops", "div"), ("p61_add", "3", "--ops", "add add"), ("p61_add", "3", "--imm", "slli 64"), ("p61_add", "0")):
            res = subprocess.run([str(self.exe), *args], capture_output=True, text=True)
            self.assertEqual(res.returncode, 2, args)


if __name__ == "__main__":
    unittest.main()
