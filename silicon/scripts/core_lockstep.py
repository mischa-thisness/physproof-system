#!/usr/bin/env python3
"""Compares the Verilog of `PhysProofSoC.Core64` with the ISA model `stepStage3`, instruction by instruction.

    python3 silicon/scripts/core_lockstep.py [--seed N] [--programs N]     random programs and the fixed ones
    python3 silicon/scripts/core_lockstep.py --file PROGRAMS               programs in the format of scripts/lockstep/README.md
    python3 silicon/scripts/core_lockstep.py --faults                      does the test find known faults in the Verilog?
    python3 silicon/scripts/core_lockstep.py --wasm FILE                   the WebAssembly version from core_wasm.py;
                                                                           a pass is recorded in the .json file next to it

The theorem about the core (`PhysProofSoC.Core64Correct`) is about its Lean source. It says nothing about the printer and the
tools behind it, and this test does: it checks that the committed Verilog is the printed one, builds it with Verilator and
compares what every instruction does.
Needs `lake` and `verilator`, for `--wasm` instead of the latter `node`.
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import os
import random
import subprocess
import sys
from pathlib import Path

SILICON = Path(__file__).resolve().parent.parent
REPO = SILICON.parent
sys.path.insert(0, str(REPO / "scripts" / "lockstep"))
import generate  # noqa: E402
import rv64  # noqa: E402

RTL = SILICON / "rtl" / "pp_rv64im_core.v"
BIN = SILICON / ".lake" / "build" / "bin"
OUT = REPO / "build" / "check" / "core64"
DRAM, DRAM_END, UART = 0x80000000, 0x80010000, 0x10000000

BASE = [n for n in rv64.TABLE if not n.startswith(("pp.", "csr"))]
MULDIV = [n for n in BASE if n.startswith(("mul", "div", "rem"))]
ALU = [n for n in BASE if n not in rv64.LOADS and n not in rv64.STORES and n not in rv64.BRANCHES and n not in ("jal", "jalr")]
# (name, text in the Verilog, wrong text). Each is a mistake that a printer or a synthesis tool could make.
FAULTS = [
    ("arithmetic shift without sign", "$unsigned($signed(a) >>> shamt)", "(a >> shamt)"),
    ("signed comparison without sign", "($signed(a) < $signed(op_b))", "(a < op_b)"),
    ("word result without sign extension", "{{32{alu_w[31]}}, alu_w}", "{32'd0, alu_w}"),
    ("byte bank in the wrong row", "assign row3 = (addr[15:0] + 16'h0004);", "assign row3 = addr[15:0];"),
    ("no check of the jump target", "assign misaligned = (jump & (~(target[1:0] == 2'h0)));", "assign misaligned = 1'b0;"),
    ("write to x0", "assign write_rd = ((~(rd == 5'h00)) & ", "assign write_rd = (1'b1 & "),
    ("negated product without the check for a carry", "assign md_carry = (f3[2] | (a == 64'h0000000000000000));", "assign md_carry = 1'b1;"),
    ("division by zero with the sign of the dividend", " & (~(md_b == 64'h0000000000000000)))", ")"),
    ("product without the bit above 64", "assign md_sum = ({1'd0, hi} + (a[0] ? {1'd0, b} : 65'h00000000000000000));",
     "assign md_sum = {1'b0, hi + (a[0] ? b : 64'd0)};"),
    ("one round too few", "(cnt - 7'h01) : 7'h40)", "(cnt - 7'h01) : 7'h3f)"),
]
UNSUPPORTED = {n for n in rv64.TABLE if n.startswith("csr")} | {"mret", "sret", "sfence.vma"}
CORNERS = [0, 1, 2, 7, 8, 31, 32, 63, 64, 0x7FF, 0x800, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 1 << 63, (1 << 64) - 1]


def random_program(seed: int, number: int) -> generate.Program:
    """Constants in the registers, then instructions that rarely trap, because the core stops at a trap."""
    rng = random.Random(f"core64 {seed} {number}")
    words: dict[int, int] = {}
    pc = DRAM
    pool = DRAM + 0x4000

    def put(word: int) -> None:
        nonlocal pc
        words[pc] = word
        pc += 4

    # x31 points to the data, x30 and x29 near the ends of RAM or to the UART.
    pointers = {31: pool + 0x400, 30: rng.choice([DRAM_END - 8, DRAM_END - 16, pool]), 29: rng.choice([UART, UART, DRAM, pool + 4])}
    values = [rng.choice(CORNERS) if rng.random() < 0.4 else rng.getrandbits(rng.choice([8, 32, 64])) for _ in range(29)]
    for i, value in pointers.items():
        words[pool + 8 * i], words[pool + 8 * i + 4] = value & 0xFFFFFFFF, value >> 32
    for i, value in enumerate(values):
        words[pool + 8 * i], words[pool + 8 * i + 4] = value & 0xFFFFFFFF, value >> 32
    put(rv64.encode("lui", rd=31, imm=0x4000))
    put(rv64.encode("auipc", rd=30, imm=0))
    put(rv64.encode("add", rd=31, rs1=31, rs2=30))
    put(rv64.encode("addi", rd=31, rs1=31, imm=-4))
    for i in list(range(1, 31)) + [31]:
        put(rv64.encode("ld", rd=i, rs1=31, imm=8 * i))
    for i in range(0x3F0, 0x480, 4):
        words[pool + i] = rng.getrandbits(32)
    length = rng.randrange(10, 60)
    end = pc + 4 * length
    while pc < end:
        kind = rng.random()
        rd, rs1, rs2 = rng.randrange(29), rng.randrange(32), rng.randrange(32)
        if kind < 0.5:
            name = rng.choice(ALU)
            fmt = rv64.TABLE[name][0]
            imm = {"U": lambda: rng.randrange(-(1 << 19), 1 << 19) << 12, "SH6": lambda: rng.randrange(64),
                   "SH5": lambda: rng.randrange(32)}.get(fmt, lambda: rng.choice([-2048, -1, 0, 1, 2047, rng.randrange(-2048, 2048)]))()
            put(rv64.encode(name, rd=rd, rs1=rs1, rs2=rs2, **({} if fmt == "R" else {"imm": imm})))
        elif kind < 0.78:
            pointer = rng.choice([31, 31, 31, 31, 30, 29])
            imm = rng.randrange(-16, 40) if pointer == 31 else rng.randrange(0, 9)
            if rng.random() < 0.5:
                put(rv64.encode(rng.choice(list(rv64.LOADS)), rd=rd, rs1=pointer, imm=imm))
            else:
                put(rv64.encode(rng.choice(list(rv64.STORES)), rs1=pointer, rs2=rs2, imm=imm))
        elif kind < 0.93:
            skip = 4 * rng.randrange(1, 5)
            if rng.random() < 0.8:
                put(rv64.encode(rng.choice(sorted(rv64.BRANCHES)), rs1=rs1, rs2=rs2, imm=skip))
            elif rng.random() < 0.5:
                put(rv64.encode("jal", rd=rd, imm=skip))
            else:
                put(rv64.encode("auipc", rd=28, imm=0))
                put(rv64.encode("jalr", rd=rd, rs1=28, imm=skip + 4 + rng.randrange(2)))
        elif kind < 0.97:
            put(rv64.encode(rng.choice(["fence", "fence.i"])))
        elif kind < 0.985:
            put(rv64.encode(rng.choice(["ecall", "ebreak", "wfi", "mret", "csrrw"]), **{}))
        else:
            # A word that is close to an instruction, or any jump.
            word = rv64.encode(rng.choice(BASE), rd=rd, rs1=rs1, rs2=rs2) ^ (1 << rng.randrange(32))
            put(rng.choice([word, rng.getrandbits(32), rng.getrandbits(32) & ~0x7F | rng.choice([0x63, 0x67, 0x6F, 0x0F, 0x73, 0x3B, 0x1B])]))
    for _ in range(6):
        put(rv64.encode("wfi"))
    return generate.Program(f"random-{number}", 400, words)


def corner_program() -> generate.Program:
    """Every multiplication and division with every pair of the corner values, zero and the smallest numbers included."""
    pool = DRAM + 0x4000
    code = [rv64.encode("lui", rd=31, imm=0x4000), rv64.encode("auipc", rd=30, imm=0), rv64.encode("add", rd=31, rs1=31, rs2=30)]
    regs = range(1, len(CORNERS) + 1)
    code += [rv64.encode("ld", rd=i, rs1=31, imm=8 * i - 4) for i in regs]
    code += [rv64.encode(name, rd=20 + k % 10, rs1=i, rs2=j) for k, name in enumerate(MULDIV) for i in regs for j in regs]
    code.append(rv64.encode("wfi"))
    words = {DRAM + 4 * n: word for n, word in enumerate(code)}
    assert max(words) < pool
    for i, value in zip(regs, CORNERS, strict=True):
        words[pool + 8 * i], words[pool + 8 * i + 4] = value & 0xFFFFFFFF, value >> 32
    return generate.Program("mul-div-corners", len(code) + 1, words)


def lean_programs() -> bool:
    """Builds the Lean programs. True if the committed Verilog is what the printer prints."""
    OUT.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lake", "build", "lockstep_trace", "emit_core64"], cwd=SILICON, check=True, stdout=subprocess.DEVNULL)
    printed = subprocess.run([str(BIN / "emit_core64")], check=True, stdout=subprocess.PIPE).stdout
    return printed == RTL.read_bytes()


def build(rtl: Path, name: str = "obj") -> Path:
    subprocess.run(["verilator", "--cc", "--exe", "--build", "-O3", "--public-flat-rw", "-Wno-fatal", "-Wno-lint", "--top-module",
                    "pp_rv64im_core", "-Mdir", str(OUT / name), "-o", "core64", str(rtl), str(SILICON / "scripts" / "core64_tb.cpp")],
                   check=True, stdout=subprocess.DEVNULL)  # fmt: skip
    return OUT / name / "core64"


def traces(text: str):
    """(name of the program, its lines) for each program."""
    name, lines = None, []
    for line in text.splitlines():
        if line.startswith("#"):
            continue
        if line.startswith("program "):
            name, lines = line.split()[1], []
        elif line.startswith("end "):
            yield name, lines, line.split()[1]
        else:
            lines.append(line)


CSRS = ("priv=", "mstatus=", "mepc=", "mcause=", "mtval=")


def fields(line: str) -> tuple[list[str], set[str]]:
    head, rest = line.split()[:3], line.split()[3:]
    trapped = any(f.startswith("trap=") for f in rest)
    # After a trap the model goes to `mtvec`, which is 0, and sets CSRs. The core has none and stops.
    return head, {f for f in rest if not (trapped and f.startswith((*CSRS, "pc=")))}


def compare(core: str, isa: str, seen: collections.Counter) -> tuple[int, list[str]]:
    steps, errors = 0, []
    for (name, mine, end), (other, theirs, _) in zip(traces(core), traces(isa), strict=True):
        assert name == other
        for i, line in enumerate(mine):
            if line.startswith("unsupported "):
                insn = rv64.decode(int(line.split()[2], 16))
                if insn is None or insn.name not in UNSUPPORTED:
                    errors.append(f"{name}: the core refuses {line}")
                if i >= len(theirs) or theirs[i].split()[:2] != line.split()[1:]:
                    errors.append(f"{name}: {line} | {theirs[i : i + 1]}")
                seen["unsupported"] += 1
                break
            steps += 1
            if i >= len(theirs) or fields(line) != fields(theirs[i]):
                errors.append(f"{name}, step {i}:\n  core  {line}\n  model {theirs[i] if i < len(theirs) else '-'}")
                break
            word = line.split()[1]
            insn = rv64.decode(int(word, 16)) if word != "-" else None
            trap = next((f.split(":")[0] for f in line.split() if f.startswith("trap=")), "")
            seen[trap or (insn.name if insn else "?")] += 1
        else:
            if end in ("stuck", "not-stopped") or end == "halt" and len(theirs) != len(mine):
                errors.append(f"{name}: end {end}, {len(mine)} and {len(theirs)} steps")
    return steps, errors


def isa_trace(path: Path) -> str:
    return subprocess.run([str(BIN / "lockstep_trace"), "lean-isa", str(path)], check=True, stdout=subprocess.PIPE, text=True).stdout


def core_trace(core: Path, path: Path) -> str:
    node = ["node", str(SILICON / "scripts" / "core64_trace.mjs")] if core.suffix == ".wasm" else []
    return subprocess.run([*node, str(core), str(path)], check=True, stdout=subprocess.PIPE, text=True).stdout


def write_programs(seed: int, count: int) -> Path:
    path = OUT / f"programs-{seed}-{count}.txt"
    programs = [random_program(seed, n) for n in range(count)] + [corner_program()] + generate.directed_programs()
    path.write_text("".join(p.text() for p in programs))
    return path


def faults(seed: int) -> int:
    path = write_programs(seed, 300)
    source = RTL.read_text()

    def found(number: int) -> bool:
        name, good, bad = FAULTS[number]
        assert source.count(good) == 1, f"{name}: the Verilog has changed, please update FAULTS"
        rtl = OUT / f"fault{number}.v"
        rtl.write_text(source.replace(good, bad))
        return bool(compare(core_trace(build(rtl, f"fault{number}"), path), theirs, collections.Counter())[1])

    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        theirs = isa_trace(path)
        results = list(pool.map(found, range(len(FAULTS))))
    for (name, _, _), ok in zip(FAULTS, results, strict=True):
        print(f"{'found' if ok else 'MISSED'}: {name}")
    return 0 if all(results) else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--programs", type=int, default=4000)
    parser.add_argument("--file", type=Path)
    parser.add_argument("--faults", action="store_true")
    parser.add_argument("--wasm", type=Path)
    args = parser.parse_args()
    if not lean_programs():
        print(f"FAIL: {RTL.relative_to(REPO)} is not what `lake exe emit_core64` prints")
        return 1
    if args.faults:
        return faults(args.seed)
    path = args.file or write_programs(args.seed, args.programs)
    core = args.wasm or build(RTL)
    with concurrent.futures.ThreadPoolExecutor() as pool:
        mine, theirs = pool.submit(core_trace, core, path), pool.submit(isa_trace, path)
        seen: collections.Counter = collections.Counter()
        steps, errors = compare(mine.result(), theirs.result(), seen)
    for error in errors[:10]:
        print(error)
    if not args.file:
        wanted = set(BASE) | {"fence", "wfi", "unsupported"} | {f"trap={c}" for c in (0, 1, 2, 3, 5, 7, 11)}
        missing = wanted - set(seen)
        if missing:
            errors.append(f"never happened: {sorted(missing)}")
            print(errors[-1])
    if args.wasm and not errors and args.wasm.with_suffix(".json").exists():
        record = json.loads(args.wasm.with_suffix(".json").read_text())
        record["compared"] = {"programs": sum(1 for _ in traces(theirs.result())), "instructions": steps, "differences": 0}
        args.wasm.with_suffix(".json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"{'FAIL' if errors else 'PASS'}: {steps} equal steps, {len(errors)} differences, {len(seen)} kinds of steps")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
