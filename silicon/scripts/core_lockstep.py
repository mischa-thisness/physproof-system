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

HANDLER = DRAM + 0x3000
BASE = [n for n in rv64.TABLE if not n.startswith(("pp.", "csr"))]
CSR_OPS = [n for n in rv64.TABLE if n.startswith("csr")]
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
    ("handler address with its lowest bits", "(in_trap ? (mtvec & 64'hfffffffffffffffc)", "(in_trap ? mtvec"),
    ("address after the exception", "(in_trap ? pc : (csr_we ? ((csr_no == 12'h341)", "(in_trap ? pc4 : (csr_we ? ((csr_no == 12'h341)"),
    ("cause of an ecall from another mode", "4'h9 : 4'hb))", "4'h9 : 4'h8))"),
    ("mode before the exception is lost", "(mstatus & 64'hffffffffffffe777) | ({62'd0, priv} << 4'hb)", "(mstatus & 64'hffffffffffffe777) | 64'd0"),
    ("mret leaves the previous mode", "(is_mret ? ((mstatus[12:11] == 2'h3) ? (((mstatus & 64'hffffffffffffe777)",
     "(is_mret ? ((mstatus[12:11] == 2'h3) ? (((mstatus & 64'hffffffffffffff77)"),
    ("CSR write without rs1", "assign csr_writes = ((f3[1:0] == 2'h1) | (~(rs1 == 5'h00)));", "assign csr_writes = 1'b1;"),
    ("write to a read-only CSR", "(csr_no[11:10] == 2'h3)", "1'b0"),
    ("bits cleared instead of set", "(csr_rd & (~csr_src)) : (csr_rd | csr_src)", "(csr_rd | csr_src) : (csr_rd & (~csr_src))"),
    ("reserved bits of a PMP address", "((csr_no == 12'h3b2) & (~pmp_locked2)) ? (csr_new & 64'h003fffffffffffff)",
     "((csr_no == 12'h3b2) & (~pmp_locked2)) ? csr_new"),
    ("previous mode 2", "((mstatus_new[12:11] == 2'h2) ? (mstatus_new & 64'hffffffffffffe7ff) : mstatus_new)", "mstatus_new"),
    ("instruction with an exception is counted", "(in_trap ? (minstret - 64'h0000000000000001)", "(in_trap ? minstret"),
    ("goes on in a mode it lacks", "assign unsupported = (((~(priv == 2'h3)) |", "assign unsupported = ((1'b0 |"),
    ("sstatus shows all of mstatus", "(csr_no == 12'h100) ? (mstatus & 64'h00000002000de122)", "(csr_no == 12'h100) ? mstatus"),
]
CORNERS = [0, 1, 2, 7, 8, 31, 32, 63, 64, 0x800, 0x1000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 1 << 63, (1 << 64) - 1]


def set_handler(words: dict[int, int], reg: int, link: int) -> list[int]:
    """Puts a handler into the memory and returns the code that sets `mtvec`. The handler goes on behind the instruction that
    trapped. After a failed fetch it halts. It changes `link`. `reg` holds its address."""
    csr = {name: rv64.encode("csrrs", rd=link, csr=rv64.CSRS[name]) for name in ("mcause", "mepc")}
    handler = [csr["mcause"], rv64.encode("addi", rd=link, rs1=link, imm=-1), rv64.encode("beq", rs1=link, imm=20), csr["mepc"],
               rv64.encode("addi", rd=link, rs1=link, imm=4), rv64.encode("csrrw", rs1=link, csr=rv64.CSRS["mepc"]),
               rv64.encode("mret"), rv64.encode("wfi")]  # fmt: skip
    words |= {HANDLER + 4 * i: word for i, word in enumerate(handler)}
    return [rv64.encode("lui", rd=reg, imm=HANDLER - DRAM), rv64.encode("auipc", rd=link, imm=0), rv64.encode("add", rd=reg, rs1=reg, rs2=link)]


def csr_access(rng: random.Random, rd: int, rs1: int, vector: int) -> list[int]:
    """An access to a CSR that mostly keeps the machine in the mode that the core has."""
    name = rng.choice(CSR_OPS)
    csr = rng.choice([rng.choice(list(rv64.CSRS)), rng.choice(list(rv64.CSRS)), rng.choice(["mstatus", "sstatus", "mepc", "mcause", "mscratch"])])
    number = rv64.CSRS[csr] if rng.random() < 0.95 else rng.getrandbits(12)
    if csr in ("pmpcfg0", "mstatus") and rng.random() < 0.9:
        # An immediate operand has five bits: it reaches entry 0 of the PMP, but neither MPRV nor MPP.
        name = rng.choice(["csrrsi", "csrrci"]) if csr == "mstatus" else "csrrs"
        rs1 = 0 if csr == "pmpcfg0" else rs1
    access = [rv64.encode(name, rd=rd, rs1=rs1, csr=number)]
    return access + [rv64.encode("csrrw", rs1=vector, csr=rv64.CSRS["mtvec"])] if number == rv64.CSRS["mtvec"] else access


def random_program(seed: int, number: int) -> generate.Program:
    """Constants in the registers, a trap handler in nine of ten programs, then random instructions."""
    rng = random.Random(f"core64 {seed} {number}")
    words: dict[int, int] = {}
    pc = DRAM
    pool = DRAM + 0x4000

    def put(*code: int) -> None:
        nonlocal pc
        for word in code:
            words[pc] = word
            pc += 4

    # x31 points to the data, x30 and x29 near the ends of RAM or to the UART. x28 is for the handler, x27 has its address.
    pointers = {31: pool + 0x400, 30: rng.choice([DRAM_END - 8, DRAM_END - 16, pool]), 29: rng.choice([UART, UART, DRAM, pool + 4])}
    values = [rng.choice(CORNERS) if rng.random() < 0.4 else rng.getrandbits(rng.choice([8, 32, 64])) for _ in range(29)]
    for i, value in [*enumerate(values), *pointers.items()]:
        words[pool + 8 * i], words[pool + 8 * i + 4] = value & 0xFFFFFFFF, value >> 32
    put(rv64.encode("lui", rd=31, imm=0x4000), rv64.encode("auipc", rd=30, imm=0), rv64.encode("add", rd=31, rs1=31, rs2=30),
        rv64.encode("addi", rd=31, rs1=31, imm=-4))  # fmt: skip
    put(*(rv64.encode("ld", rd=i, rs1=31, imm=8 * i) for i in range(1, 32)))
    if rng.random() < 0.9:
        start = pc + 4
        put(*set_handler(words, 27, 28), rv64.encode("addi", rd=27, rs1=27, imm=DRAM - start), rv64.encode("csrrw", rs1=27, csr=rv64.CSRS["mtvec"]))
    for i in range(0x3F0, 0x480, 4):
        words[pool + i] = rng.getrandbits(32)
    length = rng.randrange(10, 60)
    end = pc + 4 * length
    while pc < end:
        kind = rng.random()
        rd, rs1, rs2 = rng.randrange(27), rng.randrange(32), rng.randrange(32)
        if kind < 0.42:
            name = rng.choice(ALU)
            fmt = rv64.TABLE[name][0]
            imm = {"U": lambda: rng.randrange(-(1 << 19), 1 << 19) << 12, "SH6": lambda: rng.randrange(64),
                   "SH5": lambda: rng.randrange(32)}.get(fmt, lambda: rng.choice([-2048, -1, 0, 1, 2047, rng.randrange(-2048, 2048)]))()  # fmt: skip
            put(rv64.encode(name, rd=rd, rs1=rs1, rs2=rs2, **({} if fmt == "R" else {"imm": imm})))
        elif kind < 0.7:
            pointer = rng.choice([31, 31, 31, 31, 30, 29, rs1])
            imm = rng.randrange(-16, 40) if pointer == 31 else rng.randrange(0, 9)
            if rng.random() < 0.5:
                put(rv64.encode(rng.choice(list(rv64.LOADS)), rd=rd, rs1=pointer, imm=imm))
            else:
                put(rv64.encode(rng.choice(list(rv64.STORES)), rs1=pointer, rs2=rs2, imm=imm))
        elif kind < 0.82:
            skip = 4 * rng.randrange(1, 5) + rng.choice([0] * 9 + [2])
            if rng.random() < 0.8:
                put(rv64.encode(rng.choice(sorted(rv64.BRANCHES)), rs1=rs1, rs2=rs2, imm=skip))
            elif rng.random() < 0.5:
                put(rv64.encode("jal", rd=rd, imm=skip))
            else:
                put(rv64.encode("auipc", rd=28, imm=0))
                put(rv64.encode("jalr", rd=rd, rs1=28, imm=skip + 4 + rng.randrange(2)))
        elif kind < 0.94:
            put(*csr_access(rng, rd, rs1, 27))
        elif kind < 0.985:
            put(rv64.encode(rng.choice(["fence", "fence.i", "sfence.vma", "ecall", "ebreak", "ecall", "ebreak"])))
        elif kind < 0.99:
            put(rv64.encode(rng.choice(["wfi", "mret", "sret"])))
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


def csr_programs() -> list[generate.Program]:
    """Reads of all 4096 numbers of CSRs, and writes of the corner values to the ones that exist."""

    def program(name: str, body: list[int]) -> generate.Program:
        words: dict[int, int] = {}
        code = [rv64.encode("auipc", rd=30, imm=0), *set_handler(words, 27, 28)]
        code += [rv64.encode("addi", rd=27, rs1=27, imm=-8), rv64.encode("csrrw", rs1=27, csr=rv64.CSRS["mtvec"]),
                 rv64.encode("lui", rd=31, imm=0x4000), rv64.encode("add", rd=31, rs1=31, rs2=30)]  # fmt: skip
        code += [rv64.encode("ld", rd=i + 1, rs1=31, imm=8 * i) for i in range(len(CORNERS))]
        words |= {DRAM + 4 * n: word for n, word in enumerate([*code, *body, rv64.encode("wfi")])}
        assert len(code) + len(body) < (HANDLER - DRAM) // 4
        for i, value in enumerate(CORNERS):
            words[DRAM + 0x4000 + 8 * i], words[DRAM + 0x4000 + 8 * i + 4] = value & 0xFFFFFFFF, value >> 32
        return generate.Program(name, 8 * len(body) + 100, words)

    programs = [program(f"csr-read-{first:x}", [rv64.encode("csrrs", rd=20, csr=n) for n in range(first, first + 1024)]) for first in range(0, 4096, 1024)]
    for name, number in rv64.CSRS.items():
        body = []
        for i in range(1, len(CORNERS) + 1):
            for op in CSR_OPS:
                body.append(rv64.encode(op, rd=20 + i % 6, rs1=i, csr=number))
                body.append(rv64.encode("csrrs", rd=20 + i % 6, csr=number))
        if name == "mtvec":  # `set_handler` again after each instruction, because the next one may trap
            body = [word for access in body for word in (access, rv64.encode("csrrw", rs1=27, csr=number))]
        programs.append(program(f"csr-write-{name}", body))
    return programs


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


def fields(line: str) -> tuple[list[str], list[str]]:
    return line.split()[:3], sorted(line.split()[3:])


def compare(core: str, isa: str, seen: collections.Counter) -> tuple[int, list[str]]:
    steps, errors = 0, []
    for (name, mine, end), (other, theirs, _) in zip(traces(core), traces(isa), strict=True):
        assert name == other
        # What decides whether the core has the mode: the values at reset, then those of the model.
        mode = {"priv": 3, "pmpcfg0": 0, "mstatus": 0xA00001800}
        for i, line in enumerate(mine):
            supported = mode["priv"] == 3 and mode["pmpcfg0"] == 0 and not mode["mstatus"] >> 17 & 1
            if line.startswith("unsupported "):  # locks of PMP entries are never seen, because any entry in use has this effect
                if supported or i >= len(theirs) or theirs[i].split()[0] != line.split()[1]:
                    errors.append(f"{name}: {line} | {theirs[i : i + 1]}")
                seen["unsupported"] += 1
                break
            steps += 1
            if not supported or i >= len(theirs) or fields(line) != fields(theirs[i]):
                errors.append(f"{name}, step {i}:\n  core  {line}\n  model {theirs[i] if i < len(theirs) else '-'}")
                break
            for field in line.split()[3:]:
                key, _, value = field.partition("=")
                if key in mode:
                    mode[key] = int(value, 16)
            word = line.split()[1]
            insn = rv64.decode(int(word, 16)) if word != "-" else None
            trap = next((f.split(":")[0] for f in line.split() if f.startswith("trap=")), "")
            seen[trap or (insn.name if insn else "?")] += 1
        else:
            if end in ("stuck", "not-stopped") or len(theirs) != len(mine):
                errors.append(f"{name}: end {end}, {len(mine)} and {len(theirs)} steps")
    return steps, errors


def isa_trace(path: Path) -> str:
    return subprocess.run([str(BIN / "lockstep_trace"), "lean-isa", str(path)], check=True, stdout=subprocess.PIPE, text=True).stdout


def core_trace(core: Path, path: Path) -> str:
    node = ["node", str(SILICON / "scripts" / "core64_trace.mjs")] if core.suffix == ".wasm" else []
    return subprocess.run([*node, str(core), str(path)], check=True, stdout=subprocess.PIPE, text=True).stdout


def write_programs(seed: int, count: int) -> Path:
    path = OUT / f"programs-{seed}-{count}.txt"
    programs = [random_program(seed, n) for n in range(count)] + [corner_program(), *csr_programs()] + generate.directed_programs()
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
        wanted = set(BASE) | set(CSR_OPS) | {"unsupported"} | {f"trap={c}" for c in (0, 1, 2, 3, 5, 7, 11)}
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
