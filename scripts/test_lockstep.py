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
import sail  # noqa: E402
from faults import FAULTS  # noqa: E402
from generate import DRAM, DRAM_SIZE, Program, directed_programs, parse, random_programs  # noqa: E402

LW = rv64.encode("lw", rd=5, rs1=6, imm=-4)
NOP = 0x13


def compare(pair: tuple[str, str], a: list[str], b: list[str], ends: tuple[str, str] = ("end limit", "end limit")) -> tuple[cmp.Divergence | None, cmp.Tally]:
    tally = cmp.Tally()
    return cmp.compare(Program("p", 10), pair, (a, ends[0]), (b, ends[1]), tally), tally


# The state before the steps of a test: a handler, and a PMP entry that allows everything.
START = f"7ffffffc {NOP:08x} 3 mtvec=80000500 pmpaddr0=3fffffffffffff pmpcfg0=1f"
# A page table at 80008000 maps 80000000 to itself with a superpage of 1 GiB.
ENTRY = 0x80000 << 10 | 0xDF
SV39 = f"satp=8000000000080008 mstatus=a00000000 [80008010]={ENTRY:x}"


def differ(pair: tuple[str, str], a: str | list[str], b: str | list[str], state: str = "") -> cmp.Divergence | None:
    a, b = ([f"{START} {state}", *([lines] if isinstance(lines, str) else lines)] for lines in (a, b))
    return compare(pair, a, b)[0]


def trap(pc: int, word: int | None, priv: int, cause: int, tval: int, mstatus: int = 0xA00000000) -> str:
    """A step that traps. `mstatus` is the value before it, with MIE = MPIE = 0."""
    text = "-" if word is None else f"{word:08x}"
    mstatus = mstatus & ~0x1800 | priv << 11
    return f"{pc:x} {text} {priv} trap={cause}:{tval:x} pc=80000500 priv=3 mstatus={mstatus:x} mepc={pc:x} mcause={cause:x} mtval={tval:x}"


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
        a = f"80000000 {self.DIV:08x} 3 trap=2:{self.DIV:x}"
        b = f"80000000 {self.DIV:08x} 3 x5=1"
        divergence, tally = compare(cmp.ISA_SOC, [a], [b])
        self.assertIsNone(divergence)
        self.assertEqual(tally.rules, {(cmp.ISA_SOC, "rest_of_m"): 1})
        self.assertIsNotNone(compare(cmp.SOC_TWIN, [a], [b])[0])
        self.assertIsNotNone(compare(cmp.ISA_SOC, [b], [a])[0], "the model that has `div` must not be the one without M")

    def test_the_program_is_not_compared_after_a_rule_that_stops(self) -> None:
        a = [trap(0x80000000, self.DIV, 3, 2, self.DIV), f"80000500 {NOP:08x} 3"]
        b = [f"80000000 {self.DIV:08x} 3 x5=1", f"80000004 {NOP:08x} 3 x9=9"]
        self.assertIsNone(differ(cmp.ISA_SOC, a, b))

    def test_a_rule_that_does_not_stop_hides_nothing_else(self) -> None:
        write = rv64.encode("csrrw", rs1=5, csr=rv64.CSRS["mscratch"])
        a, b = f"80000000 {write:08x} 3", f"80000000 {write:08x} 3 mscratch=7"
        self.assertIsNone(differ(cmp.ISA_VM, a, b, "x5=7"))
        self.assertIn("x5", differ(cmp.ISA_VM, a, b + " x5=1", "x5=7").items)
        self.assertEqual(differ(cmp.ISA_VM, a, b.replace("mscratch", "mie"), "x5=7").items, ["mie"])
        self.assertEqual(differ(cmp.ISA_VM, [a, f"80000004 {NOP:08x} 3"], [b, f"80000004 {NOP:08x} 3 x7=1"], "x5=7").step, 2)

    def test_a_rule_accepts_only_what_the_instruction_does(self) -> None:
        for name, fields, pair, effect, other in [
            ("div", {}, cmp.ISA_SOC, "", "[80003000]=1"),
            ("pp.zeroize", {"rs1": 6}, cmp.ISA_SOC, "", "[80001008]=0"),
            ("sret", {}, cmp.ISA_SOC, " pc=0 priv=0 mstatus=a00000020", "satp=0"),
            ("subw", {}, cmp.ISA_VM, "", "x9=1"),
            ("csrrsi", {"csr": 0x343}, cmp.ISA_VM, "", "mepc=1"),
        ]:
            word = rv64.encode(name, **fields)
            traps, retires = trap(0x80000000, word, 3, 2, word), f"80000000 {word:08x} 3{effect}"
            for line, accepted in ((retires, True), (f"{retires} {other}", False)):
                with self.subTest(line):
                    lines = [traps, line] if pair == cmp.ISA_SOC else [line, traps]
                    self.assertEqual(differ(pair, *lines, "mstatus=a00000000") is None, accepted)

    def test_a_rule_accepts_only_what_its_entry_says(self) -> None:
        """For each step the second trace as the entry allows it, and then traces with another error in the same step."""

        def step(name: str, effect: str = "", priv: int = 3, **fields: int) -> str:
            return f"80000000 {rv64.encode(name, **fields):08x} {priv} {effect}".rstrip()

        def refused(name: str, cause: int, tval: int, priv: int = 3, mstatus: int = 0xA00000000, **fields: int) -> str:
            return trap(0x80000000, rv64.encode(name, **fields), priv, cause, tval, mstatus)

        def illegal(name: str, priv: int = 3, mstatus: int = 0xA00000000, **fields: int) -> str:
            return refused(name, 2, rv64.encode(name, **fields), priv, mstatus, **fields)

        m, uart, locked = "mstatus=a00000000", "x20=10000000 x5=41 mstatus=a00000000", "pmpaddr0=40004ff pmpcfg0=98 x20=10001000 mstatus=a00000000"
        sb, lbu, sd, ld = ({"rs1": 20, "rs2": 5}, {"rd": 6, "rs1": 20, "imm": 5}, {"rs1": 20, "rs2": 5}, {"rd": 6, "rs1": 20})
        sepc, stvec, sstatus, sscratch, mscratch = ({"rs1": 6, "csr": rv64.CSRS[name]} for name in ("sepc", "stvec", "sstatus", "sscratch", "mscratch"))
        absent, pmpcfg0, mtvec = ({"rs1": 2, "csr": csr} for csr in (0x7C0, 0x3A0, 0x305))
        soc, vm, sail_isa, sail_soc = cmp.ISA_SOC, cmp.ISA_VM, ("lean-isa", "sail"), ("lean-soc", "sail")
        spp = "x6=6000 mstatus=a00000000"
        for entry, pair, state, a, allowed, *errors in [
            # A trap in a step that a rule covers has to save MIE.
            ("DEV-ISA-013", soc, "mstatus=a00000008", illegal("div", mstatus=0xA00000080), step("div"), step("div", "x9=1")),
            ("DEV-ISA-013", soc, "mstatus=a00000008", illegal("div", mstatus=0xA00000008), None, step("div")),
            ("DEV-VM-001", vm, "mstatus=a00000008", step("subw"), illegal("subw", mstatus=0xA00000080), illegal("subw", mstatus=0xA00000008)),
            ("DEV-ISA-014", soc, "x6=80000703 " + m, step("csrrw", **sepc), step("csrrw", "sepc=80000700", **sepc), step("csrrw", "sepc=80000703", **sepc)),
            ("DEV-ISA-014", soc, "x6=80000703 " + m, step("csrrw", **stvec), step("csrrw", "stvec=80000700", **stvec), step("csrrw", "stvec=80000703", **stvec)),
            ("DEV-ISA-014", soc, "x6=80000703 " + m, step("csrrw", **sscratch), step("csrrw", "sscratch=80000703", **sscratch), step("csrrw", "sscratch=80000700", **sscratch)),
            ("DEV-ISA-014", soc, "x6=2 " + m, step("csrrw", **sstatus), step("csrrw", "mstatus=a00000002", **sstatus), step("csrrw", "mstatus=a00006002", **sstatus)),
            ("DEV-ISA-014", soc, spp, step("csrrw", **sstatus), None, step("csrrw", "mstatus=a00006000", **sstatus)),
            ("DEV-ISA-014", soc, "sepc=80002000 mstatus=a00020000", illegal("sret", mstatus=0xA00020000), step("sret", "pc=80002000 priv=0 mstatus=a00000020"),
             step("sret", "pc=80002000 priv=0 mstatus=a00020020"), step("sret", "pc=80002000 priv=1 mstatus=a00000020")),
            ("DEV-ISA-022", soc, "x20=10001000 " + m, refused("ld", 5, 0x10001000, **ld), step("ld", "x6=7", **ld), step("ld", "x7=7", **ld)),
            ("DEV-ISA-022", soc, "x20=10001000 " + m, refused("ld", 7, 0x10001000, **ld), None, step("ld", "x6=7", **ld)),
            ("DEV-ISA-022", soc, locked, refused("sd", 7, 0x10001000, **sd), None, step("sd", **sd)),
            ("DEV-ISA-022", sail_soc, "x20=10001000 " + m, step("sd", **sd), refused("sd", 7, 0x10001000, **sd), refused("sd", 5, 0x10001000, **sd)),
            ("DEV-ISA-022", sail_soc, locked, step("sd", **sd), None, refused("sd", 7, 0x10001000, **sd)),
            ("DEV-ISA-008", vm, "x6=41 " + m, step("csrrw", **mscratch), step("csrrw", "mscratch=41", **mscratch), step("csrrw", "mscratch=1234", **mscratch)),
            ("DEV-ISA-008", sail_isa, "x6=41 " + m, step("csrrw", **mscratch), step("csrrw", "mscratch=41", **mscratch), step("csrrw", "mscratch=40", **mscratch)),
            ("DEV-ISA-008", vm, "x6=fff " + m, step("csrrw", rs1=6, csr=0x304), step("csrrw", "mie=888", rs1=6, csr=0x304), step("csrrw", "mie=aaa", rs1=6, csr=0x304)),
            ("DEV-ISA-008", sail_isa, "x6=fff " + m, step("csrrw", rs1=6, csr=0x304), step("csrrw", "mie=aaa", rs1=6, csr=0x304), step("csrrw", "mie=1aaa", rs1=6, csr=0x304)),
            ("DEV-ISA-008", vm, "x6=fff " + m, step("csrrw", rs1=6, csr=0x344), step("csrrw", rs1=6, csr=0x344), step("csrrw", "mip=222", rs1=6, csr=0x344)),
            ("DEV-VM-001", vm, m, illegal("csrrsi", **absent), illegal("csrrsi", **absent)),
            ("DEV-VM-001", vm, m, step("csrrsi", **absent), None, illegal("csrrsi", **absent)),
            ("DEV-VM-001", vm, m + " pmpcfg0=0", step("csrrsi", **pmpcfg0), illegal("csrrsi", **pmpcfg0)),
            ("DEV-VM-001", vm, m + " pmpcfg0=0", step("csrrsi", "pmpcfg0=2", **pmpcfg0), None, illegal("csrrsi", **pmpcfg0)),
            ("DEV-VM-001", vm, m, step("csrrsi", "mtvec=80000502", **mtvec), None, illegal("csrrsi", **mtvec)),
            ("DEV-VM-002", vm, "mepc=80002000 mstatus=a00020880", step("mret", "pc=80002000 priv=1 mstatus=a00000088"), step("mret", "pc=80002000 priv=0 mstatus=a00000088"),
             step("mret", "pc=80002000 priv=0 mstatus=a00020088"), step("mret", "pc=80002000 priv=0 mstatus=a00000080"), step("mret", "pc=80002002 priv=0 mstatus=a00000088")),
            ("DEV-VM-002", vm, "mepc=80002000 mstatus=a00020880", step("mret", "pc=80002000 priv=1 mstatus=a00020088"), None, step("mret", "pc=80002000 priv=0 mstatus=a00000088")),
            ("DEV-VM-003", vm, SV39, step("addi", "x5=1", 0, rd=5, imm=1), step("addi", "x5=1", 0, rd=5, imm=1), step("addi", "x5=2", 0, rd=5, imm=1)),
            ("DEV-VM-003", vm, SV39, step("jal", "x1=80000004 pc=80000006", 0, rd=1, imm=6), None, refused("jal", 0, 0x80000006, 0, rd=1, imm=6)),
            ("DEV-VM-003", vm, SV39, step("csrrs", "", 0, rd=5, csr=0xC00), None, illegal("csrrs", 0, rd=5, csr=0xC00)),
            ("DEV-VM-003", vm, SV39 + " x20=1000", refused("sb", 15, 0x1000, 0, **sb), refused("sb", 7, 0x1000, 0, **sb), step("sb", "", 0, **sb)),
            ("DEV-VM-003", vm, SV39.replace("df", "9f"), trap(0x80000000, None, 0, 12, 0x80000000), trap(0x80000000, 0, 0, 2, 0), f"80000000 {NOP:08x} 0"),
            ("DEV-VM-004", vm, uart, step("lbu", "x6=60", **lbu), step("lbu", "x6=60", **lbu), step("lbu", **lbu)),
            ("DEV-VM-004", vm, uart, step("sb", "uart=41", **sb), step("sb", "uart=41", **sb), step("sb", "uart=42", **sb), step("sb", **sb)),
            ("DEV-VM-004", vm, uart, refused("sw", 7, 0x10000000, **sb), step("sw", "uart=41", **sb), step("sw", "uart=41 x9=1", **sb), step("sw", **sb)),
            ("DEV-VM-004", vm, uart + " pmpaddr0=4000000 pmpcfg0=90", refused("sb", 7, 0x10000000, **sb), None, step("sb", "uart=41", **sb)),
            ("DEV-VM-004", vm, uart, refused("sb", 7, 0x10000000, **sb), None, step("sb", "uart=41", **sb)),
            ("DEV-VM-005", vm, m, step("csrrs", "x5=2", rd=5, csr=0xB02), step("csrrs", rd=5, csr=0xB02), step("csrrs", "x5=1", rd=5, csr=0xB02)),
        ]:  # fmt: skip
            with self.subTest(entry, step=a):
                self.assertIn(entry, {rule.entry for rule in cmp.RULES})
                if allowed is not None:
                    self.assertIsNone(differ(pair, a, allowed, state))
                for error in errors:
                    with self.subTest(error=error):
                        self.assertIsNotNone(differ(pair, a, error, state))

    def test_a_register_of_the_emulated_uart_reads_back(self) -> None:
        store, load = rv64.encode("sh", rs1=20, rs2=5), rv64.encode("lhu", rd=6, rs1=20, imm=3)
        a = [f"80000000 {rv64.encode('sb', rs1=20, rs2=5, imm=3):08x} 3", trap(0x80000004, load, 3, 5, 0x10000003)]
        state = "x20=10000000 x5=4241 mstatus=a00000000"
        for value, accepted in ((0x41, True), (0x4241, False), (0, False)):
            changes = f" x6={value:x}" if value else ""
            self.assertEqual(differ(cmp.ISA_VM, a, [a[0], f"80000004 {load:08x} 3{changes}"], state) is None, accepted)
        self.assertIsNone(differ(cmp.ISA_VM, trap(0x80000000, store, 3, 7, 0x10000000), f"80000000 {store:08x} 3 uart=41", state))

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


class SailRules(unittest.TestCase):
    PAIR = ("lean-isa", "sail")

    def differ(self, a: str | list[str], b: str | list[str], state: str = "") -> cmp.Divergence | None:
        return differ(self.PAIR, a, b, state)

    def accepts(self, a: str | list[str], b: str | list[str], state: str = "") -> None:
        self.assertIsNone(self.differ(a, b, state))

    def refuses(self, a: str | list[str], b: str | list[str], state: str = "") -> None:
        with self.subTest(a=a, b=b, state=state):
            self.assertIsNotNone(self.differ(a, b, state))

    def test_no_rule_accepts_what_the_instruction_cannot_change(self) -> None:
        sfence, tvm = rv64.encode("sfence.vma"), 0xA00000000 | cmp.TVM
        for a, b, state in [
            (f"80000000 {sfence:08x} 1", trap(0x80000000, sfence, 1, 2, sfence, tvm), f"mstatus={tvm:x}"),
            (trap(0x80000000, Rules.DIV, 3, 2, Rules.DIV), f"80000000 {Rules.DIV:08x} 3 x5=1", ""),
        ]:
            self.accepts(a, b, state)
            for other in ("x3=1", "[80003000]=1", "satp=1", "uart=0", "pmpcfg0=0", "priv=0"):
                self.refuses(a, f"{b} {other}", state)
                self.refuses(f"{a} {other}", b, state)
            for effect in (" pc=", " priv=", " mstatus=", " mepc=", " mcause=", " mtval="):  # of the trap, in either trace
                self.refuses(a.replace(effect, effect + "1"), b.replace(effect, effect + "1"), state)

    def test_no_rule_accepts_a_difference_that_is_fixed(self) -> None:
        """The first line is what the Lean models did before, the second one what the specification says."""
        cycle, jump, fence = rv64.encode("csrrs", rd=5, csr=0xC00), rv64.encode("jal", rd=1, imm=6), rv64.encode("fence") | 7 << 12
        mret, sret, ecall = (rv64.WORDS[name] for name in ("mret", "sret", "ecall"))
        cases = [
            ("DEV-ISA-005b", f"80000000 {jump:08x} 3 pc=80000006 x1=80000004", trap(0x80000000, jump, 3, 0, 0x80000006), ""),
            ("DEV-ISA-006", f"80000000 {fence:08x} 3", trap(0x80000000, fence, 3, 2, fence), ""),
            ("DEV-ISA-007", trap(0x80000000, ecall, 3, 11, 0, 0xA00001808), trap(0x80000000, ecall, 3, 11, 0, 0xA00001880), "mstatus=a00001808"),
            ("DEV-ISA-007", f"80000000 {mret:08x} 3 pc=0 priv=0 mstatus=a00000080", f"80000000 {mret:08x} 3 pc=0 priv=0 mstatus=a00000088", "mstatus=a00000080"),
            ("DEV-ISA-007", f"80000000 {sret:08x} 3 pc=0 priv=0", f"80000000 {sret:08x} 3 pc=0 priv=0 mstatus=a00000020", "mstatus=a00000000"),
            ("DEV-ISA-008", f"80000000 {cycle:08x} 3", trap(0x80000000, cycle, 3, 2, cycle), ""),
            ("DEV-ISA-026", f"80000000 {mret:08x} 3 pc=0 priv=0 mstatus=a00020080", f"80000000 {mret:08x} 3 pc=0 priv=0 mstatus=a00000080", "mstatus=a00020000"),
        ]
        for entry, name, value, stored in [
            ("DEV-ISA-002", "pmpcfg0", 0x3A, "pmpcfg0=18"), ("DEV-ISA-017", "satp", 1 << 60 | 5, ""), ("DEV-ISA-017", "mepc", 0x80000703, "mepc=80000700"),
            ("DEV-ISA-017", "mtvec", 0x80000703, "mtvec=80000700"), ("DEV-ISA-017", "mstatus", 0xA00007000, "mstatus=a00000000"),
        ]:  # fmt: skip
            word = rv64.encode("csrrw", rs1=6, csr=rv64.CSRS[name])
            cases.append((entry, f"80000000 {word:08x} 3 {name}={value:x}", f"80000000 {word:08x} 3 {stored}", f"x6={value:x}"))
        for entry, before, now, state in cases:
            with self.subTest(entry, step=before):
                for pair in (("lean-isa", "sail"), ("lean-soc", "sail"), *cmp.PAIRS):
                    a, b = ([f"{START} {state}", line] for line in (before, now))
                    self.assertIsNotNone(compare(pair, a, b)[0], pair)
                    self.assertIsNone(compare(pair, b, b)[0])

    def test_a_cause_without_a_meaning_has_to_be_the_value_that_was_written(self) -> None:
        word = rv64.encode("csrrw", rs1=6, csr=rv64.CSRS["mcause"])
        a, b = f"80000000 {word:08x} 3 mcause=a", f"80000000 {word:08x} 3"
        self.accepts(a, b, "x6=a")
        self.refuses(a, b, "x6=1000000000a")
        for cause in (2, 15):
            self.refuses(f"80000000 {word:08x} 3 mcause={cause:x}", f"80000000 {word:08x} 3", f"x6={cause:x}")

    def test_status_bits_without_effect(self) -> None:
        for name, fields, bit in (("sfence.vma", {}, 20), ("csrrs", {"rd": 0, "csr": 0x180}, 20), ("wfi", {}, 21)):
            word = rv64.encode(name, **fields)
            for mstatus, accepted in ((0xA00000000 | 1 << bit, True), (0xA00000000, False)):
                with self.subTest(name, mstatus=hex(mstatus)):
                    found = self.differ(f"80000000 {word:08x} 1", trap(0x80000000, word, 1, 2, word, mstatus), f"mstatus={mstatus:x}")
                    self.assertEqual(found is None, accepted)
        sret, state = rv64.WORDS["sret"], "sepc=80002000 mstatus=a00400100"
        a, b = f"80000000 {sret:08x} 1 pc=80002000 mstatus=a00400020", trap(0x80000000, sret, 1, 2, sret, 0xA00400100)
        self.accepts(a, b, state)
        self.refuses(a.replace("pc=80002000", "pc=80003000"), b, state)
        self.refuses(f"{a} priv=3", b, state)

    def test_the_steps_of_a_counter_are_counted(self) -> None:
        word = rv64.encode("csrrs", rd=5, csr=0xB02)
        self.accepts(f"80000000 {word:08x} 3 x5=2", f"80000000 {word:08x} 3 x5=28")
        self.refuses(f"80000000 {word:08x} 3 x5=3", f"80000000 {word:08x} 3 x5=28")

    def test_the_uart_can_send_a_zero(self) -> None:
        sb = rv64.encode("sb", rs1=20, rs2=0)
        self.assertEqual(compare(cmp.SOC_TWIN, [f"80000000 {sb:08x} 3 uart=0"], [f"80000000 {sb:08x} 3"])[0].items, ["uart"])

    def test_the_uart_of_the_lean_models_is_checked(self) -> None:
        load, state = rv64.encode("lbu", rd=5, rs1=6), "x6=10000005"
        self.accepts(f"80000000 {load:08x} 3 x5=60", f"80000000 {load:08x} 3", state)
        self.refuses(f"80000000 {load:08x} 3 x5=61", f"80000000 {load:08x} 3", state)
        self.refuses(trap(0x80000000, load, 3, 5, 0x10000005), f"80000000 {load:08x} 3", state)

    STORE = f"80000008 {rv64.encode('sd', rs1=6, rs2=7):08x} 0 [80008010]=0"

    def test_an_old_translation_needs_a_change(self) -> None:
        fault, fetch = trap(0x8000000C, None, 0, 12, 0x8000000C), trap(0x8000000C, 0, 0, 2, 0)
        sfence = f"8000000c {rv64.encode('sfence.vma'):08x} 1"
        self.accepts([self.STORE, fault], [self.STORE, fetch], SV39)
        self.refuses([fault], [fetch], SV39)
        self.refuses([self.STORE, sfence, fault], [self.STORE, sfence, fetch], SV39)
        self.refuses([self.STORE, fetch], [self.STORE, fault], SV39)  # the Lean models have no TLB
        # PMP now refuses the page tables, and the reference does not read them again.
        pmp = f"80000008 {NOP:08x} 0 pmpaddr0=20002000 pmpcfg0=f"
        self.accepts([pmp, trap(0x8000000C, None, 0, 1, 0x8000000C)], [pmp, fetch], SV39)
        self.refuses([pmp, fault], [pmp, fetch], SV39)

    def test_an_old_translation_explains_only_memory_accesses(self) -> None:
        addi = rv64.encode("addi", rd=5, imm=1)
        a, b = (f"8000000c {addi:08x} 0 x5={value}" for value in (1, 2))
        self.refuses([self.STORE, a], [self.STORE, b], SV39)

    def test_the_page_walk_of_the_rules(self) -> None:
        """`State.access` is the second description of the walk, on which the rules for memory accesses rely."""
        pointer = 0x80009 << 10 | 1
        for entry, cause in [
            (ENTRY, None), (ENTRY | 1 << 53, 5), (ENTRY | 1 << 54, 13), (ENTRY | 1 << 61, 13), (ENTRY & ~2, 13), (ENTRY & ~16, 13),
            (pointer, None), (pointer | 16, 13), (pointer | 64, 13), (pointer | 128, 13), (pointer | 32, None), (pointer | 1 << 63, 13),
        ]:  # fmt: skip
            with self.subTest(hex(entry)):
                state = cmp.State(Program("p", 1))
                state.apply(cmp.parse_step(f"{START} satp=8000000000080008 mstatus=a00000000 [80008010]={entry:x} [80009000]={ENTRY:x}"))
                self.assertEqual(state.access(0x80003000, 8, 2, 0)[0], cause)

    def test_a_misaligned_access_across_a_page_may_be_refused_only_there(self) -> None:
        load = rv64.encode("ld", rd=5, rs1=6)
        for address, accepted in ((0x80002FFC, True), (0x80002FF8, False), (0x80002FF1, False)):
            a, b = trap(0x80000008, load, 0, 4, address), f"80000008 {load:08x} 0"
            with self.subTest(hex(address)):
                self.assertEqual(self.differ(a, b, f"{SV39} x6={address:x}") is None, accepted)


class SailLog(unittest.TestCase):
    """The conversion of a log. `scripts/check.py lockstep-sail` runs the simulator itself."""

    PROGRAM = Program("p", 9, {DRAM: 0x00500293, DRAM + 4: 0x00000073})

    def boot(self) -> str:
        blocks = ["Entry point: 0x7ff80000"]
        for i, word in enumerate(sail.boot_code()):
            insn = rv64.decode(word)
            blocks[-1] += f"\nmem[X,0x{sail.BOOT + 4 * i:016X}] -> 0x0000\n[{i}] [M]: 0x{sail.BOOT + 4 * i:016X} (0x{word:08X}) text"
            if insn.name in ("lui", "addi"):
                value = {0: 0x2000, 1: 0x1800}.get(i, 0)
                blocks[-1] += f"\nx{insn.rd} <- 0x{value:016X}"
            if insn.name == "csrrs":
                blocks[-1] += "\nCSR mstatus (0x300) <- 0x0000000A00001800"
            blocks.append("")
        return "\n\n".join(block.strip("\n") for block in blocks[:-1]) + "\n\n"

    STEPS = """\
[36] [M]: 0x0000000080000000 (0x00500293) addi x5, x0, 0x5
x5 <- 0x0000000000000005

[37] [M]: 0x0000000080000004 (0x00000073) ecall
trapping from M to M to handle m-call
handling exc#m-call at priv M | tval=0x0000000000000000 | tval2=0x0000000000000000 | tinst=0x0000000000000000
CSR mstatus (0x300) <- 0x0000000A00001800
CSR mcause (0x342) <- 0x000000000000000B
CSR mtval (0x343) <- 0x0000000000000000
CSR mepc (0x341) <- 0x0000000080000004

[38] [M]: 0x0000000080000500 (0x00533423) sd x5, 0x8(x6)
mem[W,0x0000000080003008] <- 0x0000000000000005

[39] [M]: 0x0000000080000504 (0x005A0023) sb x5, 0x0(x20)
mem[W,0x0000000010000000] <- 0x05

[40] [M]: 0x0000000080000508 (0x10500073) wfi
entering WAIT-WFI state at PC 0x0000000080000508

[41] [M]: 0x000000008000050C (0x00000013) addi x0, x0, 0x0
"""

    def test_conversion(self) -> None:
        steps, end = sail.convert(self.PROGRAM, self.boot() + self.STEPS)
        self.assertEqual(steps, [
            "80000000 00500293 3 x5=5",
            "80000004 00000073 3 trap=11:0 pc=80000500 mcause=b mepc=80000004",
            "80000500 00533423 3 [80003008]=5",
            "80000504 005a0023 3 uart=5",
            "80000508 10500073 3",
        ])  # fmt: skip
        self.assertEqual(end, "end halt")

    def test_a_line_that_is_not_known_is_an_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "unknown line"):
            sail.convert(self.PROGRAM, self.boot() + self.STEPS + "f1 <- 0x0000000000000005\n")

    def test_the_start_state_is_checked(self) -> None:
        """The simulator starts with an address in x11. The boot code has to clear every register."""
        x11 = next(i for i, word in enumerate(sail.boot_code()) if rv64.decode(word).rd == 11)
        for old, new in [("x11 <- 0x0000000000000000", "x11 <- 0x0000000000001000"), ("0x0000000A00001800", "0x0000000A00000000")]:
            with self.subTest(old), self.assertRaisesRegex(ValueError, "the start of the log|does not start"):
                sail.convert(self.PROGRAM, self.boot().replace(old, new) + self.STEPS)
        self.assertGreater(x11, 0)

    def test_a_log_that_is_too_short_is_an_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "the log ends"):
            sail.convert(self.PROGRAM, self.boot() + self.STEPS.split("\n\n")[0])

    def test_configuration_text(self) -> None:
        self.assertEqual(sail.read_config('{ // a comment\n "a": "x // y", "b\\"//": 1 // "c"\n}'), {"a": "x // y", 'b"//': 1})

    def test_the_image(self) -> None:
        image = sail.program_elf(self.PROGRAM)
        self.assertEqual(image[:4], b"\x7fELF")
        self.assertEqual(int.from_bytes(image[24:32], "little"), sail.BOOT)
        self.assertEqual(image[-DRAM_SIZE:][:8], bytes.fromhex("93025000 73000000"))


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
        shards = lockstep.shards(lockstep.CI_PROGRAMS)[lockstep.FIXED_SHARDS :]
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
