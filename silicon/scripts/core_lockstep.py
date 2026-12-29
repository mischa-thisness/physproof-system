#!/usr/bin/env python3
"""Compares the Verilog of `PhysProofSoC.Core64` with the ISA model `stepStage3`, instruction by instruction.

    python3 silicon/scripts/core_lockstep.py [--seed N] [--programs N]     random programs and the fixed ones
    python3 silicon/scripts/core_lockstep.py --file PROGRAMS               programs in the format of scripts/lockstep/README.md
    python3 silicon/scripts/core_lockstep.py --faults                      does the test find known faults in the Verilog?
    python3 silicon/scripts/core_lockstep.py --wasm FILE                   the WebAssembly version from core_wasm.py;
                                                                           a pass is recorded in the .json file next to it

`PhysProofSoC.Core64Correct` is about the Lean `Hdl.Module` circuit, and `PhysProofSoC.Core64PrinterSound` proves soundness
of the emitted Lean Verilog string (`Core64.verilog`) against our Lean IEEE 1364-2005 subset model (`VerilogSemantics.lean`).
Neither covers the committed `.v` file on disk or external EDA tools; this test checks that `silicon/rtl/pp_rv64im_core.v`
matches the emitter byte-for-byte, builds it with Verilator, and compares what every instruction does.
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
ACC_PRIV = "assign acc_priv = (in_walk ? 2'h1 : (data_side ? (((priv == 2'h3) & mstatus[17]) ? mstatus[12:11] : priv) : priv));"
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
    ("sstatus shows all of mstatus", "(csr_no == 12'h100) ? (mstatus & 64'h00000002000de122)", "(csr_no == 12'h100) ? mstatus"),
    ("memory protection off for instructions", "((permitted & in_ram) ? 4'h1 : 4'h6)", "(in_ram ? 4'h1 : 4'h6)"),
    ("memory protection off for stores", "assign store = ((in_exec & is_store) & (permitted & in_ram));", "assign store = ((in_exec & is_store) & in_ram);"),
    ("right to run is the right to read", "(in_fetch ? pmp_cfg0[2] : ", "(in_fetch ? pmp_cfg0[0] : "),
    ("right to write is the right to read", "((in_exec & is_store) ? pmp_cfg0[1] : pmp_cfg0[0])", "pmp_cfg0[0]"),
    ("locked entry spares machine mode", "((acc_priv == 2'h3) & ((pmp_cfg0 & 8'h80) == 8'h00))", "(acc_priv == 2'h3)"),
    ("memory without an entry is open to all", "(pmp_first0 == 4'h8) ? (acc_priv == 2'h3)", "(pmp_first0 == 4'h8) ? 1'b1"),
    ("MPRV ignored", ACC_PRIV, "assign acc_priv = (in_walk ? 2'h1 : priv);"),
    ("MPRV for instructions too", ACC_PRIV,
     "assign acc_priv = (in_walk ? 2'h1 : (((priv == 2'h3) & mstatus[17]) ? mstatus[12:11] : priv));"),
    ("second word not checked", "(pmp_span[2] | pmp_span[3])) | pmp_ok1)", "(pmp_span[2] | pmp_span[3])) | 1'b1)"),
    ("third word not checked", "((~pmp_span[3]) | pmp_ok2)", "1'b1"),
    ("doubleword in two entries", "(aligned & (size == 3'h7))", "(aligned & 1'b0)"),
    ("range with its last address", "assign pmp_below0_2 = (pmp_at0 < pmp_top2);", "assign pmp_below0_2 = (pmp_at0 <= pmp_top2);"),
    ("power-of-two range half as large", "assign pmp_keep1 = (~(pmpcfg0[11] ? (((pmpaddr1 ^ (pmpaddr1 + 64'h0000000000000001)) << 2'h2)",
     "assign pmp_keep1 = (~(pmpcfg0[11] ? (((pmpaddr1 ^ (pmpaddr1 + 64'h0000000000000001)) << 2'h1)"),
    ("entries in the wrong order", "assign pmp_cfg0 = (pmp_match0_0 ? pmpcfg0[7:0] : (pmp_match0_1 ? pmpcfg0[15:8] :",
     "assign pmp_cfg0 = (pmp_match0_1 ? pmpcfg0[15:8] : (pmp_match0_0 ? pmpcfg0[7:0] :"),
    ("address of the access instead of the refused byte", "(~pmp_ok1)) ? pmp_at1 :", "(~pmp_ok1)) ? addr :"),
    ("refused byte for an aligned access", "(~in_ram)) | aligned) |", "(~in_ram))) |"),
    ("translation in machine mode", "satp[63]) & (~(acc_priv == 2'h3)))", "satp[63]) & 1'b1)"),
    ("no translation for loads and stores", "(in_fetch | (in_exec & (is_load | is_store)))", "in_fetch"),
    ("address with wrong upper bits accepted", " | (vaddr[63:38] == 26'h3ffffff)));", " | 1'b1));"),
    ("upper half of the address space refused", " | (vaddr[63:38] == 26'h3ffffff)));", " | 1'b0));"),
    ("page tables read with the rights of the program", ACC_PRIV, ACC_PRIV.replace("in_walk ? 2'h1", "in_walk ? priv")),
    ("page tables read without memory protection", "(in_walk ? ((permitted & in_ram) ? 4'h8 : 4'h6)", "(in_walk ? (in_ram ? 4'h8 : 4'h6)"),
    ("second level with the index of the third", "{(level[1] ? vaddr[29:21] : vaddr[20:12]), 3'h0}", "{vaddr[20:12], 3'h0}"),
    ("large page without its lower page number", "((pte_leaf & (~(level == 2'h0))) ? vaddr[20:12] : pte[18:10])", "pte[18:10]"),
    ("huge page without its middle page number", "((pte_leaf & level[1]) ? vaddr[29:21] : pte[27:19])", "pte[27:19]"),
    ("misaligned large page", "((~(level == 2'h0)) & (~(pte[18:10] == 9'h000)))", "1'b0"),
    ("misaligned huge page", "(level[1] & (~(pte[27:19] == 9'h000)))", "1'b0"),
    ("table where a page must be", "(((level == 2'h0) | pte[4]) | pte[6])", "((1'b0 | pte[4]) | pte[6])"),
    ("table with the bit for user pages", "(((level == 2'h0) | pte[4]) | pte[6])", "((level == 2'h0) | pte[6])"),
    ("entry that is not valid", "((~pte[0]) | ((~pte[1]) & pte[2]))", "((~pte[1]) & pte[2])"),
    ("page to write but not to read", "((~pte[0]) | ((~pte[1]) & pte[2]))", "(~pte[0])"),
    ("reserved bits of an entry", "(~(pte[63:54] == 10'h000))", "1'b0"),
    ("page never used before", "assign pte_allows = ((pte[6] & ", "assign pte_allows = ((1'b1 & "),
    ("page never written before", "(pte[2] & pte[7])", "pte[2]"),
    ("MXR ignored", "(pte[1] | (mstatus[19] & pte[3]))", "pte[1]"),
    ("right to run a page is the right to read it", "(mstatus[19] & pte[3]))) : pte[3]))", "(mstatus[19] & pte[3]))) : pte[1]))"),
    ("user program in a page of the system", "((acc_priv == 2'h0) ? pte[4] : ", "((acc_priv == 2'h0) ? 1'b1 : "),
    ("system reads a user page without SUM", "((~pte[4]) | (data_side & mstatus[18]))", "((~pte[4]) | data_side)"),
    ("system runs a user page with SUM", "((~pte[4]) | (data_side & mstatus[18]))", "((~pte[4]) | mstatus[18])"),
    ("access goes on behind the page", "assign crosses = (physical & (addr[12] ^ last[12]));", "assign crosses = 1'b0;"),
    ("page fault with the cause of an access fault", "assign acc_cause = ((need_walk | in_entry) ?", "assign acc_cause = (1'b0 ?"),
    ("physical address in mtval", "{(physical ? vaddr[63:12] : fault_addr[63:12]), fault_addr[11:0]}", "fault_addr"),
    ("load goes on as a fetch after the translation", "(data ? 4'h2 : 4'h0)", "4'h0"),
    ("address stays translated", "physical <= ((start_walk | in_walk) | in_entry);", "physical <= (physical | ((start_walk | in_walk) | in_entry));"),
    ("translation counted as an instruction", "assign begins = (in_fetch & (~physical));", "assign begins = in_fetch;"),
]
CORNERS = [0, 1, 2, 7, 8, 31, 32, 63, 64, 0x800, 0x1000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFF, 1 << 63, (1 << 64) - 1]


def set_handler(words: dict[int, int], reg: int, link: int, climb: bool = False) -> list[int]:
    """Puts a handler into the memory and returns the code that sets `mtvec`. The handler goes on behind the instruction that
    trapped. After a failed fetch it halts. It changes `link`. `reg` holds its address. With `climb` it goes on in M-mode."""
    csr = {name: rv64.encode("csrrs", rd=link, csr=rv64.CSRS[name]) for name in ("mcause", "mepc")}
    handler = [csr["mcause"], rv64.encode("addi", rd=link, rs1=link, imm=-1), rv64.encode("beq", rs1=link, imm=20), csr["mepc"],
               rv64.encode("addi", rd=link, rs1=link, imm=4), rv64.encode("csrrw", rs1=link, csr=rv64.CSRS["mepc"]),
               rv64.encode("mret"), rv64.encode("wfi")]  # fmt: skip
    if climb:
        handler[6:6] = [*mode_bits(link, 3), rv64.encode("csrrs", rs1=link, csr=rv64.CSRS["mstatus"])]
        handler[2] = rv64.encode("beq", rs1=link, imm=32)
    words |= {HANDLER + 4 * i: word for i, word in enumerate(handler)}
    return [rv64.encode("lui", rd=reg, imm=HANDLER - DRAM), rv64.encode("auipc", rd=link, imm=0), rv64.encode("add", rd=reg, rs1=reg, rs2=link)]


def mode_bits(reg: int, mode: int) -> list[int]:
    """Sets `reg` to the field `MPP` of `mstatus`."""
    return [rv64.encode("addi", rd=reg, imm=mode), rv64.encode("slli", rd=reg, rs1=reg, imm=11)]


def go_to(link: int, mode: int) -> list[int]:
    """Goes on in another mode. Changes `link`."""
    mpp = [*mode_bits(link, 3), rv64.encode("csrrc", rs1=link, csr=rv64.CSRS["mstatus"]),
           *mode_bits(link, mode), rv64.encode("csrrs", rs1=link, csr=rv64.CSRS["mstatus"])]  # fmt: skip
    return [*mpp, rv64.encode("auipc", rd=link, imm=0), rv64.encode("addi", rd=link, rs1=link, imm=16),
            rv64.encode("csrrw", rs1=link, csr=rv64.CSRS["mepc"]), rv64.encode("mret")]  # fmt: skip


def pmp_entry(rng: random.Random, places: list[int]) -> tuple[int, int]:
    """Configuration and address of a random entry whose range has an end at one of the places, or near it."""
    at = (rng.choice(places) >> 2) + rng.randrange(-1, 5)
    mode = rng.choice([0, 1, 1, 2, 3, 3])
    if mode == 3:
        ones = (1 << rng.choice([0, 0, 1, 2, 4, 9])) - 1
        at = at & ~ones & ~(ones + 1) | ones
    return rng.choice([0, 1, 3, 4, 5, 7, 7, 2]) | mode << 3 | rng.choice([0] * 9 + [0x80]), at


def csr_access(rng: random.Random, rd: int, rs1: int, vector: int) -> list[int]:
    """An access to a CSR. Few of them change `pmpcfg0` or the previous mode at random, because then most programs end soon."""
    name = rng.choice(CSR_OPS)
    csr = rng.choice([rng.choice(list(rv64.CSRS)), rng.choice(list(rv64.CSRS)), rng.choice(["mstatus", "sstatus", "mepc", "mcause", "mscratch"])])
    number = rv64.CSRS[csr] if rng.random() < 0.95 else rng.getrandbits(12)
    if csr in ("pmpcfg0", "mstatus") and rng.random() < 0.7:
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
    if rng.random() < 0.7:
        # Entries with borders in the code and the data. In most programs the last one opens the rest of the memory.
        entries = [pmp_entry(rng, [pool + 0x3F0 + 8 * rng.randrange(8), pool + 0x400, DRAM + 0x120]) if rng.random() < 0.5 else (0, 0) for _ in range(8)]
        if rng.random() < 0.85:
            entries[7] = (0x1F, (1 << 54) - 1)
        config = sum(cfg << 8 * i for i, (cfg, _) in enumerate(entries))
        table = [*((f"pmpaddr{i}", at) for i, (_, at) in enumerate(entries)), ("pmpcfg0", config)]
        for i, (name, value) in enumerate(table, 32):
            words[pool + 8 * i], words[pool + 8 * i + 4] = value & 0xFFFFFFFF, value >> 32
            put(rv64.encode("ld", rd=28, rs1=31, imm=8 * i), rv64.encode("csrrw", rs1=28, csr=rv64.CSRS[name]))
    put(*(rv64.encode("ld", rd=i, rs1=31, imm=8 * i) for i in range(1, 32)))
    if rng.random() < 0.9:
        start = pc + 4
        put(*set_handler(words, 27, 28, rng.random() < 0.5), rv64.encode("addi", rd=27, rs1=27, imm=DRAM - start), rv64.encode("csrrw", rs1=27, csr=rv64.CSRS["mtvec"]))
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
        elif kind < 0.9:
            put(*csr_access(rng, rd, rs1, 27))
        elif kind < 0.945:
            put(*go_to(28, rng.choice([0, 0, 1, 1, 3])))
        elif kind < 0.955:  # MPRV: loads and stores with the rights of the mode in MPP, without a change of mode
            put(*mode_bits(28, 0x40 | rng.choice([0, 1, 3])), rv64.encode("csrrs", rs1=28, csr=rv64.CSRS["mstatus"]))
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


def pmp_programs() -> list[generate.Program]:
    """Loads and stores of every size at every offset around the borders of protected ranges, for data in U-mode and for locked
    entries in M-mode. Each range is tried with several rights."""
    data = DRAM + 0x4000
    at = data >> 2
    shapes = {
        "four": [(2, at)], "eight": [(3, at)], "sixteen": [(3, at | 1)], "range-four": [(0, at), (1, at + 1)], "range-twelve": [(0, at), (1, at + 3)],
        "range-from-zero": [(1, at + 1)], "range-backwards": [(0, at + 2), (1, at)], "four-in-eight": [(2, at + 1), (3, at)],
        "four-before-range": [(2, at), (1, at + 2)],
    }  # fmt: skip
    programs = []
    for index, ((shape, entries), rights, locked) in enumerate((x, r, k) for x in shapes.items() for r in ((0, 7), (1, 0), (3, 1), (1, 3), (4, 5)) for k in (0, 0x80)):
        first = index % (8 - len(entries))
        config = 0 if locked else 0x1F << 56
        csrs = [] if locked else [("pmpaddr7", (1 << 54) - 1)]
        for i, (mode, address) in enumerate(entries):
            config |= (mode << 3 | rights[i] | (locked if mode else 0)) << 8 * (first + i)
            csrs.append((f"pmpaddr{first + i}", address))
        csrs.append(("pmpcfg0", config))
        words: dict[int, int] = {}
        code = [rv64.encode("auipc", rd=30, imm=0), *set_handler(words, 27, 28)]
        code += [rv64.encode("addi", rd=27, rs1=27, imm=-8), rv64.encode("csrrw", rs1=27, csr=rv64.CSRS["mtvec"]),
                 rv64.encode("lui", rd=31, imm=0x4000), rv64.encode("add", rd=31, rs1=31, rs2=30)]  # fmt: skip
        for i, (name, value) in enumerate(csrs):
            words[data + 0x100 + 8 * i], words[data + 0x104 + 8 * i] = value & 0xFFFFFFFF, value >> 32
            code += [rv64.encode("ld", rd=1, rs1=31, imm=0x100 + 8 * i), rv64.encode("csrrw", rs1=1, csr=rv64.CSRS[name])]
        if not locked:
            code += [*mode_bits(1, 0x40), rv64.encode("csrrw", rs1=1, csr=rv64.CSRS["mstatus"])]
        body = [rv64.encode(op, rs1=31, imm=offset, **{"rs2" if op in rv64.STORES else "rd": 2 + offset % 20})
                for offset in range(-9, 18) for op in (*rv64.LOADS, *rv64.STORES)]  # fmt: skip
        words |= {DRAM + 4 * n: word for n, word in enumerate([*code, *body, rv64.encode("wfi")])}
        for i in range(-16, 32, 4):
            words[data + i] = 0x01234567 * (i + 21) & 0xFFFFFFFF
        programs.append(generate.Program(f"pmp-{shape}-{rights[0]}{rights[1]}{'-locked' if locked else ''}", 9 * len(body) + 100, words))
    return programs


def page_programs() -> list[generate.Program]:
    """Page table entries of every kind at every level, for loads, stores and instructions in U- and S-mode. `flags`: all 256 values
    of the lowest byte. `bits`: a usable entry with one other bit changed, or two, and accesses farther into its page."""
    data, tables, page = DRAM + 0x4000, DRAM + 0x5000, DRAM + 0x8000
    ld, add = (lambda rd, slot: rv64.encode("ld", rd=rd, rs1=31, imm=8 * slot)), (lambda rd, rs1, rs2: rv64.encode("add", rd=rd, rs1=rs1, rs2=rs2))
    write = lambda csr, rs1: rv64.encode("csrrw", rs1=rs1, csr=rv64.CSRS[csr])  # noqa: E731
    programs = []
    for level, mode, kind in ((x, m, k) for x in range(3) for m in (0, 1) for k in ("flags", "flags-sum-mxr", "bits", "fetch", "fetch-sum")):
        rng = random.Random(f"pages {level} {mode} {kind}")
        good, first, shift = 0xCF | (0 if mode else 0x10), 256 if kind == "bits" else 0, 12 + 9 * level
        target = page if level == 0 else DRAM
        words: dict[int, int] = {page: rv64.encode("ecall")}

        def put(address: int, value: int, words: dict[int, int] = words) -> None:
            words[address], words[address + 4] = value & 0xFFFFFFFF, value >> 32 & 0xFFFFFFFF

        for upper in range(2, level, -1):
            put(tables + 0x1000 * (2 - upper), (tables + 0x1000 * (3 - upper)) >> 2 | 1)
        for n in range(256):
            entry = target >> 2 | n
            if kind == "bits":
                entry = target >> 2 | good
                entry ^= 1 << (54 + n if n < 10 else n) if n < 54 else 1 << rng.randrange(8) | 1 << rng.randrange(64)
            put(tables + 0x1000 * (2 - level) + 8 * (first + n), entry)
        status = mode << 11 | (0 if "fetch" in kind else 1 << 17) | (1 << 18 if "sum" in kind else 0) | (1 << 19 if "mxr" in kind else 0)
        start = (first << shift) - (1 << 39 if level == 2 and first else 0) + page - target
        constants = [8 << 60 | tables >> 12, (1 << 54) - 1, 0x1F << 56, status, start, 1 << shift, 1 << 12, 1 << 21]
        for i, value in enumerate(constants):
            put(data + 8 * i, value)
        code = [rv64.encode("auipc", rd=30, imm=0), *set_handler(words, 27, 28)]
        if "fetch" in kind:  # The handler goes on at x18.
            words[HANDLER] = rv64.encode("jalr", rs1=18)
        code += [rv64.encode("addi", rd=27, rs1=27, imm=-8), write("mtvec", 27), rv64.encode("lui", rd=31, imm=0x4000), add(31, 31, 30)]
        code += [ld(1, 0), write("satp", 1), ld(1, 1), write("pmpaddr7", 1), ld(1, 2), write("pmpcfg0", 1)]
        code += [ld(22, 3), ld(26, 4), ld(25, 5), ld(21, 6), ld(20, 7)]
        for _ in range(256):
            if "fetch" in kind:
                code += [rv64.encode("auipc", rd=18, imm=0), rv64.encode("addi", rd=18, rs1=18, imm=20), write("mepc", 26), write("mstatus", 22),
                         rv64.encode("mret")]  # fmt: skip
            else:
                code += [write("mstatus", 22), rv64.encode("ld", rd=2, rs1=26)]
            if "flags" in kind:
                code += [write("mstatus", 22), rv64.encode("sd", rs1=26, rs2=25, imm=8)]
            if kind == "bits":
                for step in (21, 20):
                    code += [add(23, 26, step), write("mstatus", 22), rv64.encode("ld", rd=2, rs1=23)]
            code.append(add(26, 26, 25))
        code.append(rv64.encode("wfi"))
        assert len(code) < (HANDLER - DRAM) // 4
        words |= {DRAM + 4 * n: word for n, word in enumerate(code)}
        programs.append(generate.Program(f"page-{'US'[mode]}{level}-{kind}", 8 * len(code), words))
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
        mode = {"priv": 3}
        for i, line in enumerate(mine):
            steps += 1
            if i >= len(theirs) or fields(line) != fields(theirs[i]):
                errors.append(f"{name}, step {i}:\n  core  {line}\n  model {theirs[i] if i < len(theirs) else '-'}")
                break
            for field in line.split()[3:]:
                key, _, value = field.partition("=")
                if key in mode:
                    mode[key] = int(value, 16)
            word = line.split()[1]
            insn = rv64.decode(int(word, 16)) if word != "-" else None
            trap = next((f.split(":")[0] for f in line.split() if f.startswith("trap=")), "")
            seen[f"mode {mode['priv']}"] += 1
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
    # Every third random program is from the test of the ISA model. These use page tables, and all three modes with them.
    others = (p for p in generate.random_programs(seed, range(5 * count)) if p.name.startswith("isa-"))
    programs = [next(others) if n % 3 == 0 else random_program(seed, n) for n in range(count)] + [corner_program(), *csr_programs(), *pmp_programs(), *page_programs()] + generate.directed_programs()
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
        wanted = set(BASE) | set(CSR_OPS) | {f"trap={c}" for c in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15)} | {f"mode {m}" for m in (0, 1, 3)}
        missing = wanted - set(seen)
        if missing:
            errors.append(f"never happened: {sorted(missing)}")
            print(errors[-1])
    if args.wasm and not errors and args.wasm.with_suffix(".json").exists():
        record = json.loads(args.wasm.with_suffix(".json").read_text())
        record["compared"] = {"programs": sum(1 for _ in traces(theirs.result())), "instructions": steps, "differences": 0}
        args.wasm.with_suffix(".json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"{'FAIL' if errors else 'PASS'}: {steps} equal steps, {len(errors)} differences, {len(seen)} kinds of steps")
    print("steps in modes U, S and M: " + ", ".join(str(seen[f"mode {m}"]) for m in (0, 1, 3)))
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
