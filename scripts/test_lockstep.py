#!/usr/bin/env python3
"""Tests of the Python part of scripts/lockstep/, without the machine models."""
from __future__ import annotations

import random
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "scripts" / "lockstep"))

import compare as cmp  # noqa: E402
import lockstep  # noqa: E402
import rv64  # noqa: E402
from faults import FAULTS  # noqa: E402
from generate import DRAM, DRAM_SIZE, Program, directed_programs, parse, random_programs  # noqa: E402

LW = rv64.encode("lw", rd=5, rs1=6, imm=-4)
NOP = 0x13


def compare(pair: tuple[str, str], a: list[str], b: list[str], ends: tuple[str, str] = ("end limit", "end limit")) -> tuple[cmp.Divergence | None, cmp.Tally]:
    tally = cmp.Tally()
    return cmp.compare(Program("p", 10), pair, (a, ends[0]), (b, ends[1]), tally), tally


class Instructions(unittest.TestCase):
    def test_known_words(self) -> None:
        """Words from an assembler, so that encoder and decoder cannot agree on a common error."""
        for word, name, fields in [
            (0x00A58533, "add", {"rd": 10, "rs1": 11, "rs2": 10}),
            (0xFFC32283, "lw", {"rd": 5, "rs1": 6, "imm": -4}),
            (0xFE533C23, "sd", {"rs1": 6, "rs2": 5, "imm": -8}),
            (0xFE000EE3, "beq", {"rs1": 0, "rs2": 0, "imm": -4}),
            (0x30529073, "csrrw", {"rd": 0, "rs1": 5, "csr": 0x305}),
            (0x4035D593, "srai", {"rd": 11, "rs1": 11, "imm": 3}),
            (0x02B50533, "mul", {"rd": 10, "rs1": 10, "rs2": 11}),
        ]:
            with self.subTest(name):
                insn = rv64.decode(word)
                self.assertEqual((insn.name, {key: getattr(insn, key) for key in fields}), (name, fields))
                self.assertEqual(rv64.encode(name, **fields), word)

    def test_every_instruction_survives_encoding(self) -> None:
        for name in rv64.TABLE:
            with self.subTest(name):
                self.assertEqual(rv64.decode(rv64.encode(name)).name, name)

    def test_words_that_are_no_instruction(self) -> None:
        for word in (0, 0xFFFFFFFF, 0x00003063, 0x0000707B):
            self.assertIsNone(rv64.decode(word))


class Programs(unittest.TestCase):
    def test_text_format(self) -> None:
        programs = [*directed_programs(), *random_programs(3, range(5))]
        again = parse("# a comment\n" + "".join(p.text() for p in programs))
        self.assertEqual(again, programs)
        self.assertEqual(len({p.name for p in programs}), len(programs))
        for program in programs:
            self.assertTrue(all(DRAM <= a < DRAM + DRAM_SIZE and a % 4 == 0 for a in program.words), program.name)

    def test_a_program_depends_only_on_seed_and_number(self) -> None:
        self.assertEqual(random_programs(1, range(2, 4)), random_programs(1, range(4))[2:])
        self.assertNotEqual(random_programs(1, range(1))[0].words, random_programs(2, range(1))[0].words)


class Traces(unittest.TestCase):
    def test_reading(self) -> None:
        text = "# lockstep trace 1 x\nprogram a\n80000000 00000013 3\nend halt walks=1\nprogram b\nend limit\n"
        self.assertEqual(
            list(cmp.read_trace(iter(text.splitlines(True)))),
            [("a", ["80000000 00000013 3"], "end halt walks=1"), ("b", [], "end limit")],
        )

    def test_broken_traces(self) -> None:
        for text in ("", "# lockstep trace 2 x\n", "# lockstep trace 1 x\nprogram a\n80000000 00000013 3\n", "# lockstep trace 1 x\nprogram a\nprogram b\nend limit\n"):
            with self.subTest(text), self.assertRaises(ValueError):
                list(cmp.read_trace(iter(text.splitlines(True))))

    def test_steps(self) -> None:
        step = cmp.parse_step("80002004 - 0 trap=12:80002004 pc=80000500 priv=3 mcause=c")
        self.assertEqual((step.pc, step.word, step.priv, step.trap), (0x80002004, None, 0, (12, 0x80002004)))
        self.assertEqual(step.changes, {"pc": 0x80000500, "priv": 3, "mcause": 12})


class Comparison(unittest.TestCase):
    def test_equal(self) -> None:
        steps = [f"80000000 {NOP:08x} 3", f"80000004 {LW:08x} 3 x5=7"]
        self.assertEqual(compare(cmp.SOC_TWIN, steps, steps), (None, cmp.Tally(steps=cmp.Counter({cmp.SOC_TWIN: 2}))))

    def test_every_part_of_a_step_is_compared(self) -> None:
        base = f"80000000 {LW:08x} 3 x5=7"
        for other, item in [
            (f"80000000 {LW:08x} 3 x5=8", "x5"),
            (f"80000000 {LW:08x} 3", "x5"),
            (f"80000000 {LW:08x} 3 x5=7 x6=1", "x6"),
            (f"80000000 {LW:08x} 3 x5=7 [80003000]=1", "[80003000]"),
            (f"80000000 {LW:08x} 3 x5=7 uart=41", "uart"),
            (f"80000000 {LW:08x} 3 x5=7 mstatus=0", "mstatus"),
            (f"80000000 {LW:08x} 3 x5=7 pc=80000000", "pc"),
            (f"80000000 {LW:08x} 3 x5=7 priv=0", "priv"),
            (f"80000000 {LW:08x} 3 x5=7 trap=5:0", "trap"),
            (f"80000000 {NOP:08x} 3 x5=7", "word"),
            (f"80000004 {LW:08x} 3 pc=80000004 x5=7", "where"),
        ]:
            for pair in cmp.PAIRS:
                with self.subTest(item, pair=pair):
                    self.assertEqual(compare(pair, [base], [other])[0].items, [item])

    def test_the_end_is_compared(self) -> None:
        step = f"80000000 {NOP:08x} 3"
        self.assertIsNotNone(compare(cmp.SOC_TWIN, [step], [step, step])[0])
        self.assertIsNotNone(compare(cmp.SOC_TWIN, [step], [step], ("end halt", "end limit"))[0])
        self.assertEqual(compare(cmp.SOC_TWIN, [step], [step], ("end limit walks=1", "end limit walks=2"))[0].items, ["walks"])
        self.assertIsNone(compare(cmp.ISA_SOC, [step], [step], ("end limit", "end limit walks=2"))[0])

    def test_a_rewritten_value_is_no_difference(self) -> None:
        first = f"80000000 {LW:08x} 3 x5=7"
        self.assertIsNone(compare(cmp.SOC_TWIN, [first, f"80000004 {LW:08x} 3"], [first, f"80000004 {LW:08x} 3 x5=7"])[0])


class Rules(unittest.TestCase):
    DIV = rv64.encode("div", rd=5, rs1=6, rs2=7)

    def test_a_rule_covers_its_pair_only(self) -> None:
        a = f"80000000 {self.DIV:08x} 3 trap=2:{self.DIV:x} pc=80000500 mcause=2"
        b = f"80000000 {self.DIV:08x} 3 x5=1"
        divergence, tally = compare(cmp.ISA_SOC, [a], [b])
        self.assertIsNone(divergence)
        self.assertEqual(tally.rules, {(cmp.ISA_SOC, "rest_of_m"): 1})
        self.assertIsNotNone(compare(cmp.SOC_TWIN, [a], [b])[0])
        self.assertIsNotNone(compare(cmp.ISA_SOC, [b], [a])[0], "the model that has `div` must not be the one without M")

    def test_the_program_is_not_compared_after_a_rule_that_stops(self) -> None:
        a = [f"80000000 {self.DIV:08x} 3 trap=2:{self.DIV:x} pc=80000500 mcause=2", f"80000500 {NOP:08x} 3"]
        b = [f"80000000 {self.DIV:08x} 3 x5=1", f"80000004 {NOP:08x} 3 x9=9"]
        self.assertIsNone(compare(cmp.ISA_SOC, a, b)[0])

    def test_a_rule_that_does_not_stop_hides_nothing_else(self) -> None:
        mret = rv64.WORDS["mret"]
        a, b = f"80000000 {mret:08x} 3 mstatus=a00000000", f"80000000 {mret:08x} 3 mstatus=a00000080"
        self.assertIsNone(compare(cmp.ISA_VM, [a], [b])[0])
        self.assertEqual(compare(cmp.ISA_VM, [a], [b + " x5=1"])[0].items, ["x5"])
        self.assertEqual(compare(cmp.ISA_VM, [a], [b.replace("a00000080", "a00000081")])[0].items, ["mstatus"])
        self.assertEqual(compare(cmp.ISA_VM, [a, f"80000004 {NOP:08x} 3"], [b, f"80000004 {NOP:08x} 3 x7=1"])[0].step, 1)

    def test_the_interrupt_enable_stack_of_the_emulator_is_checked(self) -> None:
        """Stage3Isa leaves MIE (8) and MPIE (80) alone, so only the rule can say what they must become."""
        mret, ecall = rv64.WORDS["mret"], rv64.WORDS["ecall"]
        write = f"80000000 {rv64.encode('csrrw', rs1=5, csr=0x300):08x} 3 mstatus="
        trap = f"80000004 {ecall:08x} 3 trap=11:0 pc=80000500 mcause=b mepc=80000004"
        back = f"80000004 {mret:08x} 3 pc=80000500"
        for start, a, b, accepted in [
            ("a00001808", trap, f"{trap} mstatus=a00001880", True),
            ("a00001808", trap, f"{trap} mstatus=a00001888", False),
            ("a00001888", trap, f"{trap} mstatus=a00001800", False),
            ("a00001880", back + " mstatus=a00000080", back + " mstatus=a00000088", True),
            ("a00001888", back + " mstatus=a00000088", back + " mstatus=a00000080", False),
            ("a00001808", f"80000004 {NOP:08x} 3", f"80000004 {NOP:08x} 3 mstatus=a00001800", False),
        ]:
            with self.subTest(b):
                self.assertEqual(compare(cmp.ISA_VM, [write + start, a], [write + start, b])[0] is None, accepted)

    def test_a_rule_accepts_only_what_the_instruction_does(self) -> None:
        illegal = f"80000000 {{0:08x}} 3 trap=2:{{0:x}} pc=80000500 mcause=2"
        for name, fields, pair, other in [
            ("div", {}, cmp.ISA_SOC, "[80003000]=1"),
            ("pp.zeroize", {"rs1": 6}, cmp.ISA_SOC, "[80001008]=0"),
            ("sret", {}, cmp.ISA_SOC, "satp=0"),
            ("subw", {}, cmp.ISA_VM, "x9=1"),
            ("csrrsi", {"csr": 0x343}, cmp.ISA_VM, "mepc=1"),
        ]:
            word = rv64.encode(name, **fields)
            traps, retires = illegal.format(word), f"80000000 {word:08x} 3"
            for line, accepted in ((retires, True), (f"{retires} {other}", False)):
                with self.subTest(line):
                    lines = [[traps], [line]] if pair == cmp.ISA_SOC else [[line], [traps]]
                    self.assertEqual(compare(pair, *lines)[0] is None, accepted)

    def test_a_misaligned_jump_must_not_write_the_link_register(self) -> None:
        jal = rv64.encode("jal", rd=1, imm=6)
        jump = f"80000000 {jal:08x} 3 pc=80000006 x1=80000004"
        trap = f"80000000 {jal:08x} 3 trap=0:80000006 pc=80000500 mepc=80000000 mtval=80000006"
        self.assertIsNone(compare(cmp.ISA_VM, [jump], [trap])[0])
        self.assertIsNotNone(compare(cmp.ISA_VM, [jump], [f"{trap} x1=80000004"])[0])

    def test_an_outside_reference_uses_the_rules_for_the_specification(self) -> None:
        self.assertIsNone(compare(("lean-isa", "sail"), [f"80000000 {self.DIV:08x} 3 trap=2:{self.DIV:x}"], [f"80000000 {self.DIV:08x} 3 x5=1"])[0])
        subw = rv64.encode("subw", rd=5, rs1=6, rs2=7)
        a, b = f"80000000 {subw:08x} 3 x5=1", f"80000000 {subw:08x} 3 trap=2:{subw:x}"
        self.assertIsNone(compare(cmp.ISA_VM, [a], [b])[0])
        self.assertIsNotNone(compare(("lean-isa", "sail"), [a], [b])[0])

    def test_no_rule_covers_a_step_without_an_instruction(self) -> None:
        for word in ("-", "ffffffff"):
            a, b = f"80000000 {word} 0 x5=1 mtval=1 mepc=4", f"80000000 {word} 0 x5=2 mtval=2 mepc=8"
            for pair in (*cmp.PAIRS, ("lean-isa", "sail")):
                with self.subTest(word, pair=pair):
                    self.assertEqual(compare(pair, [a], [b])[0].items, ["mepc", "mtval", "x5"])

    def test_every_rule_has_an_entry(self) -> None:
        text = (REPO / "isa" / "DEVIATIONS.md").read_text(encoding="utf-8")
        self.assertEqual(cmp.unknown_entries(text), [])
        self.assertIn("DEV-VM-001", cmp.unknown_entries(text.replace("| DEV-VM-001 |", "| DEV-VM-999 |")))
        self.assertTrue(all(rule.about and rule.pairs for rule in cmp.RULES))


class Minimising(unittest.TestCase):
    def test_only_the_needed_words_stay(self) -> None:
        rng = random.Random(1)
        words = {DRAM + 4 * i: rng.getrandbits(32) | 1 for i in range(300)}
        needed = {DRAM + 4 * i for i in (7, 8, 211)}

        def check(programs: list[Program]) -> list[cmp.Divergence | None]:
            return [
                cmp.Divergence(p, cmp.SOC_TWIN, 5, ["x5"], ("", ""), []) if all(p.words.get(a) == words[a] for a in needed) else None for p in programs
            ]

        first = check([Program("p", 400, words)])[0]
        small = lockstep.minimise(first, check).program
        self.assertEqual({a for a, w in small.words.items() if w != NOP}, needed)
        self.assertEqual(small.steps, 6)

    def test_the_difference_stays_the_same(self) -> None:
        """Without the word at DRAM the pair differs in something else, which must not replace the first difference."""
        words = {DRAM + 4 * i: 0x1000 + i for i in range(20)}

        def check(programs: list[Program]) -> list[cmp.Divergence | None]:
            return [cmp.Divergence(p, cmp.SOC_TWIN, 5, ["pc", "x5"] if p.words.get(DRAM) == words[DRAM] else ["walks"], ("", ""), []) for p in programs]

        first = check([Program("p", 400, words)])[0]
        small = lockstep.minimise(first, check)
        self.assertEqual(small.items, ["pc", "x5"])
        self.assertEqual({a for a, w in small.program.words.items() if w != NOP}, {DRAM})


class CoverageAndFaults(unittest.TestCase):
    def test_an_empty_run_is_reported(self) -> None:
        missing = "\n".join(lockstep.missing_coverage(cmp.Tally(), cmp.Counter()))
        for text in ("add: 0 times", "trap 5 in mode 0", "lean-soc and soc-wasm: 0 equal steps", "no program shows DEV-VM-001"):
            self.assertIn(text, missing)

    def test_all_of_memory_is_compared_in_every_profile(self) -> None:
        shards = range(1, 1 + -(-lockstep.CI_PROGRAMS // lockstep.SHARD))
        first = [lockstep.shard_programs(lockstep.CI_SEED, lockstep.CI_PROGRAMS, shard)[0].name for shard in shards]
        self.assertEqual({name.split("-")[0] for name in first}, {"base", "isa", "soc"})

    def test_every_fault_applies(self) -> None:
        for fault in FAULTS:
            with self.subTest(fault.name):
                self.assertEqual((REPO / fault.file).read_text(encoding="utf-8").count(fault.old), 1)
                self.assertNotEqual(fault.old, fault.new)
        self.assertGreaterEqual(len(FAULTS), 8)


if __name__ == "__main__":
    unittest.main()
