#!/usr/bin/env python3
"""Choose short RV64IM kernels from fixed candidate lists and emit their Lean 4 certificates.

Per kernel, `gen_cegis_candidates` yields up to 20 hand-written programs in order of length, some of them
wrong on purpose. The first one that no counterexample rejects is taken: candidates are run on all inputs
that refuted an earlier one, and a survivor is checked by z3 or by testing. This is the counterexample
loop of CEGIS, but over a list. It cannot find a program that nobody typed in, and its result is not
claimed to be the shortest. `rv64_enum_search.cpp` does search: it enumerates all programs up to a given
length over a small instruction set. `p61_mul` and `wc_mac_block_p61` come from outside this script.

The kernels (all branch-free, with the LP64 frame conditions, instruction counts with `ret`):

  1. `wc_mac_block_p61`  : live `rustc 1.100.0` `rv64_wc_mac_block` (48 -> 14 insns, -70.8%)
  2. `p61_mul`           : `P61Rv64Mac.p61MulRoutine` + `ret` (17 -> 9 insns, -47.1%; canonical via `p61_prime`)
  3. `p61_mod_reduce`    : `rustc` Granlund-Montgomery `gmRed64` (10 -> 9 insns, -10.0%, zero `mulhu`)
  4. `p61_add_mod`       : standalone `P61Rv64Mac` `p61AddRoutine` (8 -> 7 insns, -12.5%, zero `P61` load)
  5. `ct_select64`       : idiomatic `(x & m) | (y & ~m)` (7 -> 6 insns, -14.3%, XOR-blend)
  6. `ct_eq64`           : branchy `beq` equality (5 -> 3 insns, -40.0%, 1 -> 0 branch CT upgrade)
  7. `ct_is_zero64`      : branchy `beq` zero-test (5 -> 2 insns, -60.0%, 1 -> 0 branch CT upgrade)

Backends that look for a counterexample (`--backend auto|z3|python`):
  - `z3`     : equivalence with the specification as a `BitVec(64)` query. Needs the package `z3-solver`.
               After 20 s without an answer (the kernels with a product) it falls back to `python`.
  - `python` : boundary inputs and seeded random inputs, against the specification and the baseline, and
               a check that callee-saved registers keep their values. Needs nothing.
  - `auto`   : `z3` if it is installed, otherwise `python`.

Neither the list nor the backends are trusted. Every program is proved correct for all inputs in its stated
range in `os/PhysProofOS/SuperoptCryptoCerts.lean`, without `sorry`, `bv_decide` or `native_decide`, from
`{propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import pathlib
import struct
import subprocess
import sys
import time
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
OS_DIR = SCRIPT_DIR.parent
REPO_ROOT = OS_DIR.parent

if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

# Reuse Phase 2 encoders, decoders, emulator, CT/ABI checkers, and ELF helpers cleanly (unmodified).
from rv64_superopt_search import (  # noqa: E402
    CALLEE_SAVED_REGS,
    MASK32,
    MASK64,
    MROM_BASE,
    REG_NAMES,
    RET_ADDR,
    RET_WORD,
    UART0_BASE,
    WFI_WORD,
    check_block_ct_ok,
    check_leaf_abi_frame,
    decode_rv64,
    disasm_rv64,
    emulate_leaf,
    enc_add,
    enc_addi,
    enc_and,
    enc_andi,
    enc_auipc,
    enc_b,
    enc_beq,
    enc_bne,
    enc_i,
    enc_j,
    enc_jal,
    enc_jalr,
    enc_lui,
    enc_or,
    enc_ori,
    enc_r,
    enc_s,
    enc_sb,
    enc_sll,
    enc_slli,
    enc_sltiu,
    enc_sltu,
    enc_srl,
    enc_srli,
    enc_sub,
    enc_u,
    enc_xor,
    enc_xori,
    is_branchless,
    load_imm64,
    parse_rustc_words,
    s64,
    sanitized_subprocess_env,
    sext,
    u32,
    u64,
    wrap_elf64_riscv,
    xorshift64,
)

try:
    import z3  # type: ignore[import-not-found]

    HAS_Z3 = True
except ImportError:
    z3 = None  # type: ignore[assignment]
    HAS_Z3 = False

RUSTC_CRYPTO_LEAN = OS_DIR / "PhysProofOS" / "RustcCryptoValidation.lean"
DEFAULT_LEAN_OUT = OS_DIR / "PhysProofOS" / "SuperoptCryptoCerts.lean"
DEFAULT_BIN_OUT = OS_DIR / "build" / "boot_superopt_crypto_certs.bin"
DEFAULT_ELF_OUT = OS_DIR / "build" / "boot_superopt_crypto_certs.elf"

P61 = (1 << 61) - 1
P61_MASK = P61


# ---------------------------------------------------------------------------
# Extended RV64IM Encoders (supplementing rv64_superopt_search without editing it)
# ---------------------------------------------------------------------------

def enc_mul(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 0, rs1, rs2, 0x01)


def enc_mulhu(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 3, rs1, rs2, 0x01)


def enc_slti(rd: int, rs1: int, imm12: int) -> int:
    return enc_i(0x13, rd, 2, rs1, imm12)


def enc_slt(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 2, rs1, rs2, 0x00)


def enc_srai(rd: int, rs1: int, shamt: int) -> int:
    assert 0 <= shamt < 64
    return enc_i(0x13, rd, 5, rs1, 0x400 | shamt)


def enc_sra(rd: int, rs1: int, rs2: int) -> int:
    return enc_r(0x33, rd, 5, rs1, rs2, 0x20)


def enc_bltu(rs1: int, rs2: int, off: int) -> int:
    return enc_b(6, rs1, rs2, off)


def enc_bgeu(rs1: int, rs2: int, off: int) -> int:
    return enc_b(7, rs1, rs2, off)


# ---------------------------------------------------------------------------
# Baseline Reference Machine-Word Sequences
# ---------------------------------------------------------------------------

def ref_p61_mul_words() -> List[int]:
    """Exact Phase 1 `P61Rv64Mac.p61MulRoutine ++ [ret]` (17 insns / 68 B, 16 ALU + ret)."""
    return [
        enc_addi(28, 0, -1),
        enc_srli(28, 28, 3),
        enc_mul(5, 10, 11),
        enc_mulhu(6, 10, 11),
        enc_and(7, 5, 28),
        enc_srli(5, 5, 61),
        enc_slli(6, 6, 3),
        enc_or(6, 6, 5),
        enc_add(5, 7, 6),
        enc_and(6, 5, 28),
        enc_srli(5, 5, 61),
        enc_add(10, 6, 5),
        enc_sltu(5, 10, 28),
        enc_addi(5, 5, -1),
        enc_and(5, 5, 28),
        enc_sub(10, 10, 5),
        RET_WORD,
    ]


def ref_p61_mod_reduce_words() -> List[int]:
    """Live `rustc 1.100.0` Granlund-Montgomery `gmRed64` (`mulhu` by 9, 10 insns / 40 B)."""
    return [
        enc_addi(13, 0, 9),      # addi  a3, zero, 9
        enc_mulhu(14, 10, 13),   # mulhu a4, a0, a3
        enc_sub(16, 10, 14),     # sub   a6, a0, a4
        enc_srli(16, 16, 1),     # srli  a6, a6, 1
        enc_add(14, 16, 14),     # add   a4, a6, a4
        enc_srli(14, 14, 60),    # srli  a4, a4, 60
        enc_add(10, 10, 14),     # add   a0, a0, a4
        enc_slli(14, 14, 61),    # slli  a4, a4, 61
        enc_sub(10, 10, 14),     # sub   a0, a0, a4
        RET_WORD,
    ]


def ref_p61_add_mod_words() -> List[int]:
    """Standalone `P61Rv64Mac` branchless `(a0 + a1) mod P61` (8 insns / 32 B)."""
    return [
        enc_addi(12, 0, -1),     # addi  a2, zero, -1
        enc_srli(12, 12, 3),     # srli  a2, a2, 3  (= P61)
        enc_add(10, 10, 11),     # add   a0, a0, a1
        enc_sltu(11, 10, 12),    # sltu  a1, a0, a2
        enc_addi(11, 11, -1),    # addi  a1, a1, -1
        enc_and(11, 11, 12),     # and   a1, a1, a2
        enc_sub(10, 10, 11),     # sub   a0, a0, a1
        RET_WORD,
    ]


def ref_ct_select64_words() -> List[int]:
    """Idiomatic `#![no_std]` RV64I `(x & mask) | (y & ~mask)` conditional select (7 insns / 28 B)."""
    return [
        enc_sltu(10, 0, 10),     # sltu a0, zero, a0
        enc_sub(10, 0, 10),      # sub  a0, zero, a0
        enc_and(11, 11, 10),     # and  a1, a1, a0
        enc_xori(10, 10, -1),    # xori a0, a0, -1
        enc_and(12, 12, 10),     # and  a2, a2, a0
        enc_or(10, 11, 12),      # or   a0, a1, a2
        RET_WORD,
    ]


def ref_ct_eq64_words() -> List[int]:
    """Branchy `if (a0 == a1) return 1 else return 0` (5 insns / 20 B, 1 secret `beq` — NOT CT!)."""
    return [
        enc_beq(10, 11, 12),     # beq  a0, a1, +12
        enc_addi(10, 0, 0),      # addi a0, zero, 0
        RET_WORD,                # ret
        enc_addi(10, 0, 1),      # addi a0, zero, 1
        RET_WORD,                # ret
    ]


def ref_ct_is_zero64_words() -> List[int]:
    """Branchy `if (a0 == 0) return 1 else return 0` (5 insns / 20 B, 1 secret `beq` — NOT CT!)."""
    return [
        enc_beq(10, 0, 12),      # beq  a0, zero, +12
        enc_addi(10, 0, 0),      # addi a0, zero, 0
        RET_WORD,                # ret
        enc_addi(10, 0, 1),      # addi a0, zero, 1
        RET_WORD,                # ret
    ]


# ---------------------------------------------------------------------------
# The two shifted-product kernels, and the older MAC program kept as a wrong candidate
# ---------------------------------------------------------------------------

def opt_p61_mul_words() -> List[int]:
    """`(a0 * a1) mod P61` for `a0, a1 < P61` (9 insns with `ret`).

    With `P = a * b`, the 128-bit product of `8 * a` and `b` has high word `P / 2^61` and low word
    `8 * (P % 2^61)`, so no mask constant is needed and the carry out of the 64-bit addition is the
    carry of the fold. `rv64_enum_search.cpp` finds the same program by enumeration.
    """
    return [
        enc_slli(10, 10, 3),     # a0 = 8 * a
        enc_mulhu(12, 10, 11),   # a2 = P / 2^61
        enc_mul(10, 10, 11),     # a0 = 8 * (P % 2^61)
        enc_slli(12, 12, 3),     # a2 = 8 * (P / 2^61)
        enc_add(10, 10, 12),     # a0 = their sum modulo 2^64
        enc_sltu(12, 10, 12),    # a2 = carry
        enc_srli(10, 10, 3),
        enc_add(10, 10, 12),
        RET_WORD,
    ]


def opt_wc_mac_block_words() -> List[int]:
    """`(a0 * a2 + a1) mod P61` for `a0, a1, a2 < P61` (14 insns with `ret`)."""
    return [
        enc_slli(10, 10, 3),     # a0 = 8 * k1
        enc_mulhu(13, 10, 12),   # a3 = P / 2^61
        enc_mul(10, 10, 12),     # a0 = 8 * (P % 2^61)
        enc_srli(10, 10, 3),     # a0 = P % 2^61
        enc_add(10, 10, 13),
        enc_add(10, 10, 11),     # a0 = s = P % 2^61 + P / 2^61 + k2 < 3 * 2^61
        enc_srli(11, 10, 61),
        enc_add(11, 11, 10),
        enc_addi(11, 11, 1),
        enc_srli(11, 11, 61),    # a1 = s / P61
        enc_add(10, 10, 11),
        enc_slli(10, 10, 3),
        enc_srli(10, 10, 3),     # a0 = (s + s / P61) % 2^61 = s % P61
        RET_WORD,
    ]


def mut_wc_mac_zero_if_p61_words() -> List[int]:
    """Wrong MAC used as a negative control: the double fold ends in `t <= 2^61`, and the finalizer
    turns `t = P61` into 0 but also `t = 2^61`, which should give 1."""
    return [
        enc_addi(13, 0, -1),     # a3 = -1
        enc_srli(13, 13, 3),     # a3 = P61
        enc_mul(14, 10, 12),     # a4 = lo = k1 * msg
        enc_mulhu(15, 10, 12),   # a5 = hi = mulhu(k1, msg)
        enc_and(10, 14, 13),     # a0 = r0 = lo & P61
        enc_srli(14, 14, 61),    # a4 = lo >>> 61
        enc_slli(15, 15, 3),     # a5 = hi << 3
        enc_or(15, 15, 14),      # a5 = r1 = (hi << 3) | (lo >>> 61)
        enc_add(10, 10, 15),     # a0 = r0 + r1
        enc_add(10, 10, 11),     # a0 = s = r0 + r1 + k2
        enc_and(14, 10, 13),     # a4 = s & P61
        enc_srli(10, 10, 61),    # a0 = s >>> 61
        enc_add(10, 14, 10),     # a0 = t = (s & P61) + (s >>> 61)
        enc_sltu(14, 10, 13),
        enc_sub(14, 0, 14),
        enc_and(10, 10, 14),
        RET_WORD,
    ]


# ---------------------------------------------------------------------------
# CEGIS Data Structures & Backend Selection
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class VerifyResult:
    ok: bool
    counterexample: Optional[Dict[int, int]]
    reason: str
    checked_vectors: int
    backend: str


@dataclasses.dataclass
class CegisIteration:
    iteration: int
    witness_count: int
    candidate_len: int
    candidate_words: List[int]
    candidate_disasm: List[str]
    verified: bool
    counterexample: Optional[Dict[int, int]]
    reason: str


@dataclasses.dataclass
class CegisTargetSpec:
    name: str
    baseline_label: str
    baseline_words: List[int]
    arg_regs: Tuple[int, ...]
    secret_regs: Tuple[int, ...]
    initial_witnesses: List[Dict[int, int]]
    oracle: Callable[[Dict[int, int]], int]
    boundary_probes: Callable[[], List[Dict[int, int]]]
    random_probe_gen: Callable[[int, int], List[Dict[int, int]]]
    z3_precond: Callable[[Any, Dict[int, Any]], List[Any]]
    z3_spec_expr: Callable[[Any, Dict[int, Any]], Any]


@dataclasses.dataclass
class CegisResult:
    target: str
    baseline_label: str
    baseline_words: List[int]
    opt_words: List[int]
    backend: str  # that accepted `opt_words`; for "z3" this can be "python", see `verify_candidate_z3`
    iterations: int
    witness_history: List[Dict[int, int]]
    cegis_trace: List[CegisIteration]
    candidates_enumerated: int
    rejected_ct_abi: int
    verified_vectors: int
    baseline_ct_ok: bool
    opt_ct_ok: bool
    opt_abi_ok: bool
    opt_branchless: bool
    elapsed_ms: float

    @property
    def saved_insns(self) -> int:
        return len(self.baseline_words) - len(self.opt_words)

    @property
    def reduction_pct(self) -> float:
        return 100.0 * self.saved_insns / len(self.baseline_words)


def resolve_backend(requested: str) -> str:
    if requested == "auto":
        return "z3" if HAS_Z3 else "python"
    if requested == "z3":
        if not HAS_Z3:
            raise RuntimeError(
                "Requested --backend z3, but `z3-solver` is not installed. "
                "Install `z3-solver` or pass `--backend auto` / `--backend python`."
            )
        return "z3"
    if requested == "python":
        return "python"
    raise ValueError(f"Unknown backend: {requested!r} (expected auto|z3|python)")


# ---------------------------------------------------------------------------
# Z3 SMT BitVec(64) Symbolic RV64IM Evaluator & Verifier (Optional Backend)
# ---------------------------------------------------------------------------

def z3_eval_rv64_straight_leaf(z3_mod: Any, words: Sequence[int], init_regs: Dict[int, Any]) -> Any:
    """Symbolically execute a straight-line `ret`-terminated RV64IM leaf over `z3.BitVec(64)`."""
    if not words or words[-1] != RET_WORD:
        raise ValueError("Candidate must end with `ret` (0x00008067)")
    zero = z3_mod.BitVecVal(0, 64)
    one = z3_mod.BitVecVal(1, 64)
    regs: List[Any] = [zero] * 32
    for r, sym in init_regs.items():
        if r != 0:
            regs[r] = sym

    def wreg(rd: int, val: Any) -> None:
        if rd != 0:
            regs[rd] = val

    for w in words[:-1]:
        d = decode_rv64(w)
        op = d[0]
        if op == "lui":
            wreg(d[1], z3_mod.BitVecVal(u64(sext(d[2] << 12, 32)), 64))
        elif op == "addi":
            wreg(d[1], regs[d[2]] + z3_mod.BitVecVal(u64(d[3]), 64))
        elif op == "slti":
            wreg(d[1], z3_mod.If(regs[d[2]] < z3_mod.BitVecVal(u64(d[3]), 64), one, zero))
        elif op == "sltiu":
            wreg(d[1], z3_mod.If(z3_mod.ULT(regs[d[2]], z3_mod.BitVecVal(u64(d[3]), 64)), one, zero))
        elif op == "xori":
            wreg(d[1], regs[d[2]] ^ z3_mod.BitVecVal(u64(d[3]), 64))
        elif op == "ori":
            wreg(d[1], regs[d[2]] | z3_mod.BitVecVal(u64(d[3]), 64))
        elif op == "andi":
            wreg(d[1], regs[d[2]] & z3_mod.BitVecVal(u64(d[3]), 64))
        elif op == "slli":
            wreg(d[1], regs[d[2]] << d[3])
        elif op == "srli":
            wreg(d[1], z3_mod.LShR(regs[d[2]], d[3]))
        elif op == "srai":
            wreg(d[1], regs[d[2]] >> d[3])
        elif op == "add":
            wreg(d[1], regs[d[2]] + regs[d[3]])
        elif op == "sub":
            wreg(d[1], regs[d[2]] - regs[d[3]])
        elif op == "sll":
            sh = regs[d[3]] & z3_mod.BitVecVal(63, 64)
            wreg(d[1], regs[d[2]] << sh)
        elif op == "slt":
            wreg(d[1], z3_mod.If(regs[d[2]] < regs[d[3]], one, zero))
        elif op == "sltu":
            wreg(d[1], z3_mod.If(z3_mod.ULT(regs[d[2]], regs[d[3]]), one, zero))
        elif op == "xor":
            wreg(d[1], regs[d[2]] ^ regs[d[3]])
        elif op == "srl":
            sh = regs[d[3]] & z3_mod.BitVecVal(63, 64)
            wreg(d[1], z3_mod.LShR(regs[d[2]], sh))
        elif op == "sra":
            sh = regs[d[3]] & z3_mod.BitVecVal(63, 64)
            wreg(d[1], regs[d[2]] >> sh)
        elif op == "or":
            wreg(d[1], regs[d[2]] | regs[d[3]])
        elif op == "and":
            wreg(d[1], regs[d[2]] & regs[d[3]])
        elif op == "mul":
            wreg(d[1], regs[d[2]] * regs[d[3]])
        elif op == "mulhu":
            prod128 = z3_mod.ZeroExt(64, regs[d[2]]) * z3_mod.ZeroExt(64, regs[d[3]])
            wreg(d[1], z3_mod.Extract(127, 64, prod128))
        else:
            raise ValueError(f"Unsupported op in straight-line Z3 leaf evaluator: {op}")
    return regs[10]


# z3 does not finish the queries with a 64-bit product in reasonable time.
Z3_TIMEOUT_MS = 20_000


def verify_candidate_z3(spec: CegisTargetSpec, cand_words: Sequence[int]) -> VerifyResult:
    """Equivalence as a `BitVec(64)` query. If z3 gives up, the Python backend decides by testing, and
    `backend` in the result says so."""
    if not HAS_Z3:
        raise RuntimeError("z3-solver is not installed")
    if not (check_leaf_abi_frame(cand_words) and is_branchless(cand_words) and check_block_ct_ok(cand_words, spec.secret_regs)):
        return VerifyResult(False, None, "ct_or_abi_violation", 0, "z3")

    solver = z3.Solver()
    solver.set("timeout", Z3_TIMEOUT_MS)
    sym_regs = {r: z3.BitVec(f"x{r}", 64) for r in spec.arg_regs}
    for c in spec.z3_precond(z3, sym_regs):
        solver.add(c)
    cand_expr = z3_eval_rv64_straight_leaf(z3, cand_words, sym_regs)
    spec_expr = spec.z3_spec_expr(z3, sym_regs)
    solver.add(cand_expr != spec_expr)
    chk = solver.check()
    if chk == z3.unsat:
        return VerifyResult(True, None, "z3_unsat_proved", 1, "z3")
    if chk == z3.sat:
        model = solver.model()
        cex = {r: int(model.eval(sym_regs[r], model_completion=True).as_long()) for r in spec.arg_regs}
        return VerifyResult(False, cex, "z3_smt_counterexample", 1, "z3")
    return verify_candidate_python(spec, cand_words)


# ---------------------------------------------------------------------------
# Deterministic Pure-Python Multi-Stage Verifier & Counterexample Finder
# ---------------------------------------------------------------------------

CALLEE_SENTINELS: Dict[int, int] = {
    2: 0x5A025A025A025A02,
    3: 0x5A035A035A035A03,
    4: 0x5A045A045A045A04,
    8: 0x5A085A085A085A08,
    9: 0x5A095A095A095A09,
    18: 0x5A125A125A125A12,
    19: 0x5A135A135A135A13,
    20: 0x5A145A145A145A14,
    21: 0x5A155A155A155A15,
    22: 0x5A165A165A165A16,
    23: 0x5A175A175A175A17,
    24: 0x5A185A185A185A18,
    25: 0x5A195A195A195A19,
    26: 0x5A1A5A1A5A1A5A1A,
    27: 0x5A1B5A1B5A1B5A1B,
}


def verify_candidate_python(
    spec: CegisTargetSpec,
    cand_words: Sequence[int],
    *,
    num_random: int = 1024,
    seed: int = 0xC3615A55BEEF1234,
) -> VerifyResult:
    """Deterministic multi-stage verifier: CT/ABI -> boundary probes -> differential fuzz -> sentinels."""
    if not (check_leaf_abi_frame(cand_words) and is_branchless(cand_words) and check_block_ct_ok(cand_words, spec.secret_regs)):
        return VerifyResult(False, None, "ct_or_abi_violation", 0, "python")

    checked = 0
    # Stage 1: Domain-aware algebraic & bit-boundary probes
    for vec in spec.boundary_probes():
        checked += 1
        ok_c, regs_c, _ = emulate_leaf(cand_words, vec, max_steps=64)
        exp = spec.oracle(vec)
        if not ok_c or regs_c[10] != exp:
            return VerifyResult(False, dict(vec), "boundary_counterexample", checked, "python")

    # Stage 2: Deterministic seeded differential check against BOTH mathematical oracle AND baseline words
    for vec in spec.random_probe_gen(num_random, seed):
        checked += 1
        ok_c, regs_c, _ = emulate_leaf(cand_words, vec, max_steps=64)
        exp = spec.oracle(vec)
        if not ok_c or regs_c[10] != exp:
            return VerifyResult(False, dict(vec), "differential_counterexample", checked, "python")
        ok_b, regs_b, _ = emulate_leaf(spec.baseline_words, vec, max_steps=64)
        if not ok_b or regs_b[10] != regs_c[10]:
            return VerifyResult(False, dict(vec), "baseline_mismatch", checked, "python")

    # Stage 3: Callee-saved register sentinel preservation check
    probe0 = dict(spec.initial_witnesses[0])
    probe_with_sentinels = {**CALLEE_SENTINELS, **probe0}
    ok_s, regs_s, _ = emulate_leaf(cand_words, probe_with_sentinels, max_steps=64)
    if not ok_s:
        return VerifyResult(False, probe0, "sentinel_exec_fail", checked, "python")
    for r, val in CALLEE_SENTINELS.items():
        if regs_s[r] != val:
            return VerifyResult(False, probe0, f"callee_saved_clobber_x{r}", checked, "python")

    return VerifyResult(True, None, "python_verified", checked, "python")


def verify_candidate(spec: CegisTargetSpec, cand_words: Sequence[int], backend: str) -> VerifyResult:
    if backend == "z3":
        return verify_candidate_z3(spec, cand_words)
    return verify_candidate_python(spec, cand_words)


# ---------------------------------------------------------------------------
# Target Specifications (7 Real Crypto / Field-Arithmetic / CT Targets)
# ---------------------------------------------------------------------------

def _p61_edge_vals() -> List[int]:
    return [
        0, 1, 2, 3, 7, 8, 63, 64, 65,
        (1 << 31) - 1, (1 << 31), (1 << 31) + 1,
        (1 << 32) - 1, (1 << 32), (1 << 32) + 1, (1 << 32) + 2,
        (1 << 60) - 1, (1 << 60),
        P61 - 3, P61 - 2, P61 - 1,
    ]


def build_crypto_target_specs(rustc_crypto_lean: pathlib.Path = RUSTC_CRYPTO_LEAN) -> List[CegisTargetSpec]:
    rustc_crypto = parse_rustc_words(rustc_crypto_lean)
    if "rv64_wc_mac_block_words" not in rustc_crypto:
        raise KeyError(f"Missing rv64_wc_mac_block_words in {rustc_crypto_lean}")
    rustc_wc_mac_words = rustc_crypto["rv64_wc_mac_block_words"]

    # 1. wc_mac_block_p61: (a0=k1, a1=k2, a2=msg), k1,k2,msg < P61 -> (k1*msg + k2) mod P61
    def wc_mac_boundaries() -> List[Dict[int, int]]:
        out: List[Dict[int, int]] = [
            {10: 0, 11: 0, 12: 0},
            {10: 1, 11: 0, 12: 1},
            {10: 1 << 32, 11: 0, 12: 1 << 32},                 # triggers mulhu (2^64 mod P61 = 8)
            {10: 1, 11: P61 - 1, 12: 1},                       # t = P61 -> must reduce to 0
            {10: (1 << 32) + 2, 11: P61 - 1, 12: (1 << 31) - 1},  # t = 2^61 = P61 + 1 -> must reduce to 1!
            {10: P61 - 1, 11: P61 - 1, 12: P61 - 1},
            {10: P61 - 1, 11: 0, 12: P61 - 1},
            {10: P61 - 1, 11: 1, 12: 1},
            {10: (1 << 31) + 1, 11: P61 - 1, 12: (1 << 31) - 1},
            {10: (1 << 60), 11: (1 << 60), 12: 2},
        ]
        edges = [0, 1, 2, (1 << 31) - 1, (1 << 32), P61 - 2, P61 - 1]
        for k1 in edges:
            for k2 in (0, 1, P61 - 2, P61 - 1):
                for m in (0, 1, (1 << 31) - 1, (1 << 32), P61 - 1):
                    out.append({10: k1, 11: k2, 12: m})
        return out

    def wc_mac_random(n: int, seed: int) -> List[Dict[int, int]]:
        out = []
        s = seed ^ 0x1111111111111111
        for _ in range(n):
            s = xorshift64(s)
            k1 = s % P61
            s = xorshift64(s)
            k2 = s % P61
            s = xorshift64(s)
            m = s % P61
            out.append({10: k1, 11: k2, 12: m})
        return out

    def wc_mac_z3_pre(z3m: Any, regs: Dict[int, Any]) -> List[Any]:
        p = z3m.BitVecVal(P61, 64)
        return [z3m.ULT(regs[10], p), z3m.ULT(regs[11], p), z3m.ULT(regs[12], p)]

    def wc_mac_z3_spec(z3m: Any, regs: Dict[int, Any]) -> Any:
        p128 = z3m.BitVecVal(P61, 128)
        prod = z3m.ZeroExt(64, regs[10]) * z3m.ZeroExt(64, regs[12]) + z3m.ZeroExt(64, regs[11])
        return z3m.Extract(63, 0, z3m.URem(prod, p128))

    # 2. p61_mul: (a0=a, a1=b), a,b < P61 -> (a * b) mod P61
    def p61_mul_boundaries() -> List[Dict[int, int]]:
        out: List[Dict[int, int]] = [
            {10: 0, 11: 0},
            {10: 1, 11: P61 - 1},
            {10: 1 << 32, 11: 1 << 32},          # requires mulhu
            {10: P61 - 1, 11: P61 - 1},          # s = 2^61 -> requires second fold
            {10: (1 << 31) + 1, 11: (1 << 31) - 1},
            {10: (1 << 32) + 2, 11: (1 << 31) - 1},
        ]
        vals = _p61_edge_vals()
        for a in vals:
            for b in (0, 1, 2, (1 << 31) - 1, 1 << 32, P61 - 2, P61 - 1):
                out.append({10: a, 11: b})
        return out

    def p61_mul_random(n: int, seed: int) -> List[Dict[int, int]]:
        out = []
        s = seed ^ 0x2222222222222222
        for _ in range(n):
            s = xorshift64(s)
            a = s % P61
            s = xorshift64(s)
            b = s % P61
            out.append({10: a, 11: b})
        return out

    def p61_mul_z3_pre(z3m: Any, regs: Dict[int, Any]) -> List[Any]:
        p = z3m.BitVecVal(P61, 64)
        return [z3m.ULT(regs[10], p), z3m.ULT(regs[11], p)]

    def p61_mul_z3_spec(z3m: Any, regs: Dict[int, Any]) -> Any:
        p128 = z3m.BitVecVal(P61, 128)
        prod = z3m.ZeroExt(64, regs[10]) * z3m.ZeroExt(64, regs[11])
        return z3m.Extract(63, 0, z3m.URem(prod, p128))

    # 3. p61_mod_reduce: (a0=x : u64) -> x mod P61
    def p61_mod_boundaries() -> List[Dict[int, int]]:
        vals = [
            0, 1, 2, 7, 8,
            P61 - 2, P61 - 1, P61, P61 + 1, P61 + 2,
            1 << 61, (1 << 61) + 1,
            2 * P61 - 1, 2 * P61, 2 * P61 + 1,
            (1 << 62) - 2, (1 << 62) - 1, 1 << 62,
            (1 << 63) - 1, 1 << 63,
            MASK64 - 9, MASK64 - 8, MASK64 - 7, MASK64 - 6, MASK64 - 1, MASK64,
        ]
        for k in range(8):
            base = k << 61
            for d in (0, 1, P61 - k - 1, P61 - k, P61 - k + 1, P61):
                if 0 <= d <= P61:
                    vals.append(u64(base + d))
        for b in range(64):
            vals.append(1 << b)
            vals.append(MASK64 ^ (1 << b))
        return [{10: v} for v in vals]

    def p61_mod_random(n: int, seed: int) -> List[Dict[int, int]]:
        out = []
        s = seed ^ 0x3333333333333333
        for _ in range(n):
            s = xorshift64(s)
            out.append({10: s})
        return out

    def p61_mod_z3_spec(z3m: Any, regs: Dict[int, Any]) -> Any:
        return z3m.URem(regs[10], z3m.BitVecVal(P61, 64))

    # 4. p61_add_mod: (a0=a, a1=b), a,b < P61 -> (a + b) mod P61
    def p61_add_boundaries() -> List[Dict[int, int]]:
        out: List[Dict[int, int]] = [
            {10: 0, 11: 0},
            {10: P61 - 1, 11: 1},         # sum = P61 -> 0
            {10: P61 - 1, 11: 2},         # sum = 2^61 -> 1
            {10: P61 - 1, 11: P61 - 1},   # sum = 2*P61 - 2 -> P61 - 2
            {10: 1 << 60, 11: (1 << 60) - 1},  # sum = P61 -> 0
            {10: 1 << 60, 11: 1 << 60},        # sum = 2^61 -> 1
        ]
        edges = [0, 1, 2, (1 << 60) - 1, 1 << 60, P61 - 2, P61 - 1]
        for a in edges:
            for b in edges:
                out.append({10: a, 11: b})
        return out

    def p61_add_random(n: int, seed: int) -> List[Dict[int, int]]:
        out = []
        s = seed ^ 0x4444444444444444
        for _ in range(n):
            s = xorshift64(s)
            a = s % P61
            s = xorshift64(s)
            b = s % P61
            out.append({10: a, 11: b})
        return out

    def p61_add_z3_spec(z3m: Any, regs: Dict[int, Any]) -> Any:
        p = z3m.BitVecVal(P61, 64)
        s = regs[10] + regs[11]
        return z3m.If(z3m.ULT(s, p), s, s - p)

    # 5. ct_select64: (a0=cond, a1=x, a2=y) -> x if cond != 0 else y
    def ct_sel_boundaries() -> List[Dict[int, int]]:
        out: List[Dict[int, int]] = [
            {10: 0, 11: 0xAAAAAAAAAAAAAAAA, 12: 0x5555555555555555},
            {10: 1, 11: 0xAAAAAAAAAAAAAAAA, 12: 0x5555555555555555},
            {10: 2, 11: 0xAAAAAAAAAAAAAAAA, 12: 0x5555555555555555},      # kills missing `sltu`!
            {10: 1 << 63, 11: 0x123456789ABCDEF0, 12: 0x0FEDCBA987654321},
            {10: MASK64, 11: 0, 12: MASK64},
            {10: 0, 11: MASK64, 12: 0},
        ]
        for c in (0, 1, 2, 3, 0x80000000, 1 << 63, MASK64):
            for x in (0, 1, 0x123456789ABCDEF0, MASK64):
                for y in (0, 1, 0xFEDCBA9876543210, MASK64):
                    out.append({10: c, 11: x, 12: y})
        return out

    def ct_sel_random(n: int, seed: int) -> List[Dict[int, int]]:
        out = []
        s = seed ^ 0x5555555555555555
        for i in range(n):
            s = xorshift64(s)
            c = 0 if (i % 4 == 0) else (1 if (i % 4 == 1) else s)
            s = xorshift64(s)
            x = s
            s = xorshift64(s)
            y = s
            out.append({10: c, 11: x, 12: y})
        return out

    def ct_sel_z3_spec(z3m: Any, regs: Dict[int, Any]) -> Any:
        return z3m.If(regs[10] != z3m.BitVecVal(0, 64), regs[11], regs[12])

    # 6. ct_eq64: (a0=x, a1=y) -> 1 if x == y else 0
    def ct_eq_boundaries() -> List[Dict[int, int]]:
        vals = [0, 1, 2, 3, 1 << 31, 1 << 32, P61, (1 << 63) - 1, 1 << 63, MASK64 - 1, MASK64]
        out: List[Dict[int, int]] = [{10: 1, 11: 1}, {10: 0, 11: 1}, {10: 1 << 63, 11: 1 << 63}]
        for x in vals:
            for y in vals:
                out.append({10: x, 11: y})
        return out

    def ct_eq_random(n: int, seed: int) -> List[Dict[int, int]]:
        out = []
        s = seed ^ 0x6666666666666666
        for i in range(n):
            s = xorshift64(s)
            x = s
            s = xorshift64(s)
            y = x if (i % 3 == 0) else (x ^ (1 << (i % 64)) if (i % 3 == 1) else s)
            out.append({10: x, 11: y})
        return out

    def ct_eq_z3_spec(z3m: Any, regs: Dict[int, Any]) -> Any:
        return z3m.If(regs[10] == regs[11], z3m.BitVecVal(1, 64), z3m.BitVecVal(0, 64))

    # 7. ct_is_zero64: (a0=x) -> 1 if x == 0 else 0
    def ct_zero_boundaries() -> List[Dict[int, int]]:
        vals = [0, 1, 2, 3, 0xFF, 1 << 31, 1 << 32, P61, (1 << 63) - 1, 1 << 63, MASK64 - 1, MASK64]
        for b in range(64):
            vals.append(1 << b)
            vals.append(MASK64 ^ (1 << b))
        return [{10: v} for v in vals]

    def ct_zero_random(n: int, seed: int) -> List[Dict[int, int]]:
        out = [{10: 0}]
        s = seed ^ 0x7777777777777777
        for _ in range(n - 1):
            s = xorshift64(s)
            out.append({10: s})
        return out

    def ct_zero_z3_spec(z3m: Any, regs: Dict[int, Any]) -> Any:
        return z3m.If(regs[10] == z3m.BitVecVal(0, 64), z3m.BitVecVal(1, 64), z3m.BitVecVal(0, 64))

    return [
        CegisTargetSpec(
            name="wc_mac_block_p61",
            baseline_label="rustc 1.100.0 rv64_wc_mac_block_words",
            baseline_words=rustc_wc_mac_words,
            arg_regs=(10, 11, 12),
            secret_regs=(10, 11, 12),
            initial_witnesses=[{10: 0, 11: 0, 12: 0}, {10: 1, 11: 2, 12: 3}],
            oracle=lambda r: (r[10] * r[12] + r[11]) % P61,
            boundary_probes=wc_mac_boundaries,
            random_probe_gen=wc_mac_random,
            z3_precond=wc_mac_z3_pre,
            z3_spec_expr=wc_mac_z3_spec,
        ),
        CegisTargetSpec(
            name="p61_mul",
            baseline_label="P61Rv64Mac.p61MulRoutine ++ [ret]",
            baseline_words=ref_p61_mul_words(),
            arg_regs=(10, 11),
            secret_regs=(10, 11),
            initial_witnesses=[{10: 0, 11: 0}, {10: 2, 11: 3}],
            oracle=lambda r: (r[10] * r[11]) % P61,
            boundary_probes=p61_mul_boundaries,
            random_probe_gen=p61_mul_random,
            z3_precond=p61_mul_z3_pre,
            z3_spec_expr=p61_mul_z3_spec,
        ),
        CegisTargetSpec(
            name="p61_mod_reduce",
            baseline_label="rustc 1.100.0 gmRed64 (mulhu 9)",
            baseline_words=ref_p61_mod_reduce_words(),
            arg_regs=(10,),
            secret_regs=(10,),
            initial_witnesses=[{10: 0}, {10: 1}],
            oracle=lambda r: r[10] % P61,
            boundary_probes=p61_mod_boundaries,
            random_probe_gen=p61_mod_random,
            z3_precond=lambda z3m, regs: [],
            z3_spec_expr=p61_mod_z3_spec,
        ),
        CegisTargetSpec(
            name="p61_add_mod",
            baseline_label="P61Rv64Mac standalone p61AddRoutine",
            baseline_words=ref_p61_add_mod_words(),
            arg_regs=(10, 11),
            secret_regs=(10, 11),
            initial_witnesses=[{10: 0, 11: 0}, {10: 1, 11: 2}],
            oracle=lambda r: (r[10] + r[11]) % P61,
            boundary_probes=p61_add_boundaries,
            random_probe_gen=p61_add_random,
            z3_precond=p61_mul_z3_pre,
            z3_spec_expr=p61_add_z3_spec,
        ),
        CegisTargetSpec(
            name="ct_select64",
            baseline_label="idiomatic RV64I (x & m) | (y & ~m)",
            baseline_words=ref_ct_select64_words(),
            arg_regs=(10, 11, 12),
            secret_regs=(10, 11, 12),
            initial_witnesses=[
                {10: 0, 11: 0x1111222233334444, 12: 0x5555666677778888},
                {10: 1, 11: 0x1111222233334444, 12: 0x5555666677778888},
            ],
            oracle=lambda r: r[11] if r[10] != 0 else r[12],
            boundary_probes=ct_sel_boundaries,
            random_probe_gen=ct_sel_random,
            z3_precond=lambda z3m, regs: [],
            z3_spec_expr=ct_sel_z3_spec,
        ),
        CegisTargetSpec(
            name="ct_eq64",
            baseline_label="branchy beq equality (NOT CT)",
            baseline_words=ref_ct_eq64_words(),
            arg_regs=(10, 11),
            secret_regs=(10, 11),
            initial_witnesses=[{10: 0, 11: 0}, {10: 1, 11: 0}],
            oracle=lambda r: 1 if r[10] == r[11] else 0,
            boundary_probes=ct_eq_boundaries,
            random_probe_gen=ct_eq_random,
            z3_precond=lambda z3m, regs: [],
            z3_spec_expr=ct_eq_z3_spec,
        ),
        CegisTargetSpec(
            name="ct_is_zero64",
            baseline_label="branchy beq zero-test (NOT CT)",
            baseline_words=ref_ct_is_zero64_words(),
            arg_regs=(10,),
            secret_regs=(10,),
            initial_witnesses=[{10: 0}, {10: 1}],
            oracle=lambda r: 1 if r[10] == 0 else 0,
            boundary_probes=ct_zero_boundaries,
            random_probe_gen=ct_zero_random,
            z3_precond=lambda z3m, regs: [],
            z3_spec_expr=ct_zero_z3_spec,
        ),
    ]


# ---------------------------------------------------------------------------
# Hand-written candidates in order of length, shorter than the baseline
# ---------------------------------------------------------------------------

def gen_cegis_candidates(spec: CegisTargetSpec) -> Iterable[List[int]]:
    """The fixed list of candidates for one kernel, shortest first. Not an enumeration of programs."""
    max_len = len(spec.baseline_words) - 1

    if spec.name == "ct_is_zero64":
        # Length 2 (1 ALU + ret): some unary operations on a0
        if 2 <= max_len:
            for imm in (1, 0, -1):
                yield [enc_xori(10, 10, imm), RET_WORD]
                yield [enc_addi(10, 10, imm), RET_WORD]
                yield [enc_slti(10, 10, imm), RET_WORD]
                yield [enc_sltiu(10, 10, imm), RET_WORD]
            for op in (enc_sltu, enc_slt, enc_sub, enc_xor):
                yield [op(10, 0, 10), RET_WORD]
                yield [op(10, 10, 0), RET_WORD]

    elif spec.name == "ct_eq64":
        # Length 2: single-instruction attempts (refuted by (1, 1))
        if 2 <= max_len:
            for imm in (1, 0):
                yield [enc_sltiu(10, 10, imm), RET_WORD]
                yield [enc_xori(10, 10, imm), RET_WORD]
            for op in (enc_xor, enc_sub, enc_sltu, enc_and):
                yield [op(10, 10, 11), RET_WORD]
        # Length 3: 2 ALU + ret combinations over {xor, sub, sltu, sltiu, slti, xori}
        if 3 <= max_len:
            for op1 in (enc_xor, enc_sub):
                for imm in (1, 0):
                    yield [op1(10, 10, 11), enc_slti(10, 10, imm), RET_WORD]
                    yield [op1(10, 10, 11), enc_xori(10, 10, imm), RET_WORD]
                    yield [op1(10, 10, 11), enc_sltiu(10, 10, imm), RET_WORD]

    elif spec.name == "ct_select64":
        # Length 5: direct mask-from-cond without `sltu` normalization (passes cond in {0,1}, caught by cond=2!)
        if 5 <= max_len:
            for mask_op in (enc_sub, enc_addi):
                mask_insn = enc_sub(10, 0, 10) if mask_op is enc_sub else enc_addi(10, 10, -1)
                for blend_op in (enc_xor, enc_sub):
                    yield [
                        mask_insn,
                        blend_op(11, 11, 12),
                        enc_and(10, 10, 11),
                        enc_xor(10, 10, 12),
                        RET_WORD,
                    ]
        # Length 6: normalized mask + XOR/add-blend
        if 6 <= max_len:
            for norm in (
                (enc_sltiu(10, 10, 1), enc_addi(10, 10, -1)),
                (enc_sltu(10, 0, 10), enc_sub(10, 0, 10)),
            ):
                for first_src, second_src in ((11, 12), (12, 11)):
                    yield [
                        norm[0],
                        norm[1],
                        enc_xor(11, first_src, second_src),
                        enc_and(10, 10, 11),
                        enc_xor(10, 10, second_src),
                        RET_WORD,
                    ]

    elif spec.name == "p61_add_mod":
        # Length 2: raw add (caught on sum >= P61)
        if 2 <= max_len:
            yield [enc_add(10, 10, 11), RET_WORD]
        # Length 5: naive single-fold without clearing bit 61
        if 5 <= max_len:
            yield [
                enc_add(10, 10, 11),
                enc_srli(11, 10, 61),
                enc_add(10, 10, 11),
                enc_srli(10, 10, 0),
                RET_WORD,
            ]
        # Length 6: fold without +1 carry bias (fails when a + b == P61!)
        if 6 <= max_len:
            for sh in (60, 61):
                yield [
                    enc_add(10, 10, 11),
                    enc_srli(11, 10, sh),
                    enc_add(10, 10, 11),
                    enc_slli(10, 10, 3),
                    enc_srli(10, 10, 3),
                    RET_WORD,
                ]
        # Length 7: biased carry-fold `(s + ((s + bias) >>> sh)) << 3 >>> 3`
        if 7 <= max_len:
            for bias in (0, 1, 2):
                for sh in (60, 61, 62):
                    yield [
                        enc_add(10, 10, 11),
                        enc_addi(11, 10, bias),
                        enc_srli(11, 11, sh),
                        enc_add(10, 10, 11),
                        enc_slli(10, 10, 3),
                        enc_srli(10, 10, 3),
                        RET_WORD,
                    ]

    elif spec.name == "p61_mod_reduce":
        # Length 3: mask low 61 bits only (caught on x = 2^61)
        if 3 <= max_len:
            yield [enc_slli(10, 10, 3), enc_srli(10, 10, 3), RET_WORD]
        # Length 5: single fold lo + hi without final P61 reduction (caught on x = P61)
        if 5 <= max_len:
            yield [
                enc_srli(11, 10, 61),
                enc_slli(10, 10, 3),
                enc_srli(10, 10, 3),
                enc_add(10, 10, 11),
                RET_WORD,
            ]
        # Length 8: shifted-by-3 fold omitting `+ 1` bias (caught on x = P61)
        if 8 <= max_len:
            yield [
                enc_srli(11, 10, 61),
                enc_slli(10, 10, 3),
                enc_slli(11, 11, 3),
                enc_add(12, 10, 11),
                enc_sltu(10, 12, 10),
                enc_srli(12, 12, 3),
                enc_add(10, 12, 10),
                RET_WORD,
            ]
        # Length 9: shifted-by-3 overflow-detecting carry fold (ZERO `mulhu`!)
        if 9 <= max_len:
            for bias in (0, 1, 2):
                for cmp_order in ((10, 12), (12, 10)):
                    for fix_op in (enc_sub, enc_add):
                        yield [
                            enc_srli(11, 10, 61),
                            enc_slli(10, 10, 3),
                            enc_addi(11, 11, bias),
                            enc_slli(11, 11, 3),
                            enc_add(12, 10, 11),
                            enc_sltu(10, cmp_order[0], cmp_order[1]),
                            enc_srli(12, 12, 3),
                            fix_op(10, 12, 10),
                            RET_WORD,
                        ]

    elif spec.name == "p61_mul":
        # Length 2: raw 64-bit mul (caught on (2^32, 2^32))
        yield [enc_mul(10, 10, 11), RET_WORD]
        # Length 7: fold of the shifted product that drops the end-around carry (caught on (P61-1, P61-1))
        yield [
            enc_slli(10, 10, 3),
            enc_mulhu(12, 10, 11),
            enc_mul(10, 10, 11),
            enc_slli(12, 12, 3),
            enc_add(10, 10, 12),
            enc_srli(10, 10, 3),
            RET_WORD,
        ]
        # Length 9: the same fold with the carry, taken from the overflow of the 64-bit addition
        yield opt_p61_mul_words()

    elif spec.name == "wc_mac_block_p61":
        # Length 3: raw 64-bit mul+add (caught on (2^32, 0, 2^32))
        yield [enc_mul(10, 10, 12), enc_add(10, 10, 11), RET_WORD]
        full = opt_wc_mac_block_words()
        # Length 13: without the `+ 1` in the quotient estimate (caught when k1 * msg + k2 folds to P61)
        yield full[:8] + full[9:]
        # Length 14: s = P % 2^61 + P / 2^61 + k2, then s + s / P61 with bits 61.. cleared
        yield full


# ---------------------------------------------------------------------------
# Selection with counterexamples
# ---------------------------------------------------------------------------

def candidate_matches_witnesses(
    words: Sequence[int],
    witnesses: Sequence[Dict[int, int]],
    expected_outs: Sequence[int],
) -> bool:
    for w, exp in zip(witnesses, expected_outs):
        ok, regs, _ = emulate_leaf(words, w, max_steps=64)
        if not ok or regs[10] != exp:
            return False
    return True


def cegis_synthesize_target(
    spec: CegisTargetSpec,
    *,
    backend: str = "auto",
    max_iterations: int = 32,
) -> CegisResult:
    """The first candidate for `spec` that survives; every counterexample is kept for the later ones."""
    t0 = time.perf_counter()
    eff_backend = resolve_backend(backend)
    baseline_ct_ok = check_block_ct_ok(spec.baseline_words, spec.secret_regs)

    # The candidates in order of length, without those that fail the constant-time or ABI check
    all_candidates: List[List[int]] = []
    rejected_ct_abi = 0
    for cand in gen_cegis_candidates(spec):
        if len(cand) >= len(spec.baseline_words):
            continue
        if not (check_leaf_abi_frame(cand) and is_branchless(cand) and check_block_ct_ok(cand, spec.secret_regs)):
            rejected_ct_abi += 1
            continue
        all_candidates.append(cand)

    witnesses: List[Dict[int, int]] = [dict(w) for w in spec.initial_witnesses]
    expected_outs: List[int] = [spec.oracle(w) for w in witnesses]
    trace: List[CegisIteration] = []
    candidates_enumerated = 0

    for it in range(1, max_iterations + 1):
        # Choose: the shortest candidate that is right on all witnesses
        chosen: Optional[List[int]] = None
        for cand in all_candidates:
            candidates_enumerated += 1
            if candidate_matches_witnesses(cand, witnesses, expected_outs):
                chosen = cand
                break

        if chosen is None:
            raise RuntimeError(
                f"No candidate is left for {spec.name} after {it} iterations "
                f"({len(witnesses)} witnesses)"
            )

        # Check: ask z3, or test
        vres = verify_candidate(spec, chosen, eff_backend)
        trace.append(
            CegisIteration(
                iteration=it,
                witness_count=len(witnesses),
                candidate_len=len(chosen),
                candidate_words=list(chosen),
                candidate_disasm=[disasm_rv64(w) for w in chosen],
                verified=vres.ok,
                counterexample=vres.counterexample,
                reason=vres.reason,
            )
        )

        if vres.ok:
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            return CegisResult(
                target=spec.name,
                baseline_label=spec.baseline_label,
                baseline_words=list(spec.baseline_words),
                opt_words=list(chosen),
                backend=vres.backend,
                iterations=it,
                witness_history=witnesses,
                cegis_trace=trace,
                candidates_enumerated=candidates_enumerated,
                rejected_ct_abi=rejected_ct_abi,
                verified_vectors=vres.checked_vectors,
                baseline_ct_ok=baseline_ct_ok,
                opt_ct_ok=check_block_ct_ok(chosen, spec.secret_regs),
                opt_abi_ok=check_leaf_abi_frame(chosen),
                opt_branchless=is_branchless(chosen),
                elapsed_ms=elapsed_ms,
            )

        # Remember the counterexample and go on
        if vres.counterexample is None:
            raise RuntimeError(f"Verifier rejected candidate without counterexample: {vres.reason}")
        if vres.counterexample in witnesses:
            raise RuntimeError(f"Repeated counterexample on {spec.name}: {vres.counterexample}")
        witnesses.append(dict(vres.counterexample))
        expected_outs.append(spec.oracle(vres.counterexample))

    raise RuntimeError(f"No candidate accepted for {spec.name} within {max_iterations} iterations")


def run_all_cegis_targets(
    rustc_crypto_lean: pathlib.Path = RUSTC_CRYPTO_LEAN,
    *,
    backend: str = "auto",
) -> Dict[str, CegisResult]:
    results: Dict[str, CegisResult] = {}
    for spec in build_crypto_target_specs(rustc_crypto_lean):
        results[spec.name] = cegis_synthesize_target(spec, backend=backend)
    return results


# ---------------------------------------------------------------------------
# Bare-Metal RV64IM QEMU `virt` Regression ROM Builder & Emulator
# ---------------------------------------------------------------------------

def load_imm64_exact(rd: int, val: int) -> List[int]:
    """Emit exact RV64I sequence loading any unsigned 64-bit constant `val` into `rd`
    (handling `0x7FFFF800..0x7FFFFFFF` where 32-bit `lui` rounding would sign-extend)."""
    val &= MASK64
    if val < 2048:
        return [enc_addi(rd, 0, val)]
    if val >= (1 << 64) - 2048:
        return [enc_addi(rd, 0, val - (1 << 64))]
    if val <= 0x7FFFF7FF or val >= 0xFFFFFFFF80000800:
        v32 = val & MASK32
        hi20 = ((v32 + 0x800) >> 12) & 0xFFFFF
        lo12 = sext(v32 - (hi20 << 12), 12)
        ins = [enc_lui(rd, hi20)]
        if lo12 != 0:
            ins.append(enc_addi(rd, rd, lo12))
        return ins
    # General 64-bit recursive decomposition in 11-bit unsigned chunks (always fits in non-negative ori imm12!)
    lo11 = val & 0x7FF
    ins = load_imm64_exact(rd, val >> 11)
    ins.append(enc_slli(rd, rd, 11))
    if lo11 != 0:
        ins.append(enc_ori(rd, rd, lo11))
    return ins


def build_crypto_qemu_selftest_words(results: Dict[str, CegisResult]) -> List[int]:
    """Assemble bare-metal RV64IM QEMU `virt` regression ROM comparing all 7
    crypto/field/CT kernels side by side against their baselines + verifying LP64 callee-saved
    sentinels (`sp, s0..s11`). Prints `CEGIS_OK\\n` on 100% pass, `CEGIS_FAIL\\n` on any mismatch."""
    order = [
        "wc_mac_block_p61",
        "p61_mul",
        "p61_mod_reduce",
        "p61_add_mod",
        "ct_select64",
        "ct_eq64",
        "ct_is_zero64",
    ]
    words: List[int] = [0]  # index 0 placeholder: jal x0, main
    sub_addr: Dict[Tuple[str, str], int] = {}
    for name in order:
        sub_addr[(name, "base")] = len(words) * 4
        words.extend(results[name].baseline_words)
        sub_addr[(name, "opt")] = len(words) * 4
        words.extend(results[name].opt_words)

    main_off = len(words) * 4
    words[0] = enc_jal(0, main_off)

    # Callee-saved sentinels (`sp, s0..s11`) checked after every kernel invocation
    sentinels = [
        (2, 0x5C02), (8, 0x5C08), (9, 0x5C09),
        (18, 0x5C12), (19, 0x5C13), (20, 0x5C14), (21, 0x5C15),
        (22, 0x5C16), (23, 0x5C17), (24, 0x5C18), (25, 0x5C19),
        (26, 0x5C1A), (27, 0x5C1B),
    ]
    for r, val in sentinels:
        words.extend(load_imm64_exact(r, val))

    # Store indices of `jal x0, fail_label` instructions (unlimited range within +/-1 MiB!)
    fail_jal_indices: List[int] = []

    def emit_fail_if_ne(reg_a: int, reg_b: int) -> None:
        # beq reg_a, reg_b, +8  (skip fail jump if equal)
        # jal x0, fail_label    (patched once fail_off is known)
        words.append(enc_beq(reg_a, reg_b, 8))
        fail_jal_indices.append(len(words))
        words.append(0)

    def emit_check_call(
        target: str,
        a0_val: int,
        a1_val: Optional[int] = None,
        a2_val: Optional[int] = None,
    ) -> None:
        # Call baseline, save return value in t4 (x29)
        words.extend(load_imm64_exact(10, a0_val))
        if a1_val is not None:
            words.extend(load_imm64_exact(11, a1_val))
        if a2_val is not None:
            words.extend(load_imm64_exact(12, a2_val))
        words.append(enc_jal(1, sub_addr[(target, "base")] - len(words) * 4))
        words.append(enc_addi(29, 10, 0))

        # Call the chosen program, compare a0 == t4
        words.extend(load_imm64_exact(10, a0_val))
        if a1_val is not None:
            words.extend(load_imm64_exact(11, a1_val))
        if a2_val is not None:
            words.extend(load_imm64_exact(12, a2_val))
        words.append(enc_jal(1, sub_addr[(target, "opt")] - len(words) * 4))
        emit_fail_if_ne(10, 29)

    # 1. wc_mac_block_p61 (including subtle t = 2^61 = P61 + 1 carry vector!)
    for k1, k2, m in (
        (0, 0, 0),
        (1, 2, 3),
        (1 << 32, 0, 1 << 32),
        (1, P61 - 1, 1),
        ((1 << 32) + 2, P61 - 1, (1 << 31) - 1),
        (P61 - 1, P61 - 1, P61 - 1),
    ):
        emit_check_call("wc_mac_block_p61", k1, k2, m)

    # 2. p61_mul
    for a, b in (
        (0, 0),
        (1, P61 - 1),
        (1 << 32, 1 << 32),
        ((1 << 31) + 1, (1 << 31) - 1),
        (P61 - 1, P61 - 1),
    ):
        emit_check_call("p61_mul", a, b)

    # 3. p61_mod_reduce
    for x in (0, 1, P61 - 1, P61, P61 + 1, 1 << 61, 1 << 63, MASK64 - 8, MASK64):
        emit_check_call("p61_mod_reduce", x)

    # 4. p61_add_mod
    for a, b in ((0, 0), (1, 2), (P61 - 1, 1), (P61 - 1, 2), (P61 - 1, P61 - 1)):
        emit_check_call("p61_add_mod", a, b)

    # 5. ct_select64
    for c, x, y in (
        (0, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555),
        (1, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555),
        (2, 0x123456789ABCDEF0, 0x0FEDCBA987654321),
        (1 << 63, MASK64, 0),
    ):
        emit_check_call("ct_select64", c, x, y)

    # 6. ct_eq64
    for x, y in ((0, 0), (0, 1), (1, 1), (1 << 63, 1 << 63), (MASK64, MASK64 - 1)):
        emit_check_call("ct_eq64", x, y)

    # 7. ct_is_zero64
    for x in (0, 1, 2, 1 << 63, MASK64):
        emit_check_call("ct_is_zero64", x)

    # Assert all 13 LP64 callee-saved sentinels survived untouched
    for r, val in sentinels:
        words.extend(load_imm64_exact(29, val))
        emit_fail_if_ne(r, 29)

    # Emit UART "CEGIS_OK\n" + WFI
    words.append(enc_lui(10, UART0_BASE >> 12))
    for ch in b"CEGIS_OK\n":
        words.append(enc_addi(11, 0, ch))
        words.append(enc_sb(10, 11, 0))
    words.append(WFI_WORD)

    # Fail handler: emit UART "CEGIS_FAIL\n" + WFI
    fail_off = len(words) * 4
    words.append(enc_lui(10, UART0_BASE >> 12))
    for ch in b"CEGIS_FAIL\n":
        words.append(enc_addi(11, 0, ch))
        words.append(enc_sb(10, 11, 0))
    words.append(WFI_WORD)

    for idx in fail_jal_indices:
        words[idx] = enc_jal(0, fail_off - idx * 4)

    return words


def emulate_crypto_qemu_harness(words: Sequence[int], max_steps: int = 50000) -> Tuple[bool, str, int]:
    """Bit-exact RV64IM bare-metal emulator for `boot_superopt_crypto_certs.bin` capturing UART0."""
    regs = [0] * 32
    pc = MROM_BASE
    n = len(words)
    uart = bytearray()
    steps = 0
    while steps < max_steps:
        if pc < MROM_BASE or (pc - MROM_BASE) % 4 != 0:
            return False, uart.decode("ascii", "replace"), steps
        idx = (pc - MROM_BASE) // 4
        if idx >= n:
            return False, uart.decode("ascii", "replace"), steps
        d = decode_rv64(words[idx])
        op = d[0]
        next_pc = u64(pc + 4)

        def wreg(rd: int, val: int) -> None:
            if rd != 0:
                regs[rd] = u64(val)

        if op == "wfi":
            return True, uart.decode("ascii", "replace"), steps + 1
        elif op == "lui":
            wreg(d[1], sext(d[2] << 12, 32))
        elif op == "auipc":
            wreg(d[1], pc + sext(d[2] << 12, 32))
        elif op == "addi":
            wreg(d[1], regs[d[2]] + d[3])
        elif op == "slti":
            wreg(d[1], 1 if s64(regs[d[2]]) < d[3] else 0)
        elif op == "sltiu":
            wreg(d[1], 1 if regs[d[2]] < u64(d[3]) else 0)
        elif op == "xori":
            wreg(d[1], regs[d[2]] ^ u64(d[3]))
        elif op == "ori":
            wreg(d[1], regs[d[2]] | u64(d[3]))
        elif op == "andi":
            wreg(d[1], regs[d[2]] & u64(d[3]))
        elif op == "slli":
            wreg(d[1], regs[d[2]] << d[3])
        elif op == "srli":
            wreg(d[1], regs[d[2]] >> d[3])
        elif op == "srai":
            wreg(d[1], s64(regs[d[2]]) >> d[3])
        elif op == "add":
            wreg(d[1], regs[d[2]] + regs[d[3]])
        elif op == "sub":
            wreg(d[1], regs[d[2]] - regs[d[3]])
        elif op == "sll":
            wreg(d[1], regs[d[2]] << (regs[d[3]] & 63))
        elif op == "slt":
            wreg(d[1], 1 if s64(regs[d[2]]) < s64(regs[d[3]]) else 0)
        elif op == "sltu":
            wreg(d[1], 1 if regs[d[2]] < regs[d[3]] else 0)
        elif op == "xor":
            wreg(d[1], regs[d[2]] ^ regs[d[3]])
        elif op == "srl":
            wreg(d[1], regs[d[2]] >> (regs[d[3]] & 63))
        elif op == "sra":
            wreg(d[1], s64(regs[d[2]]) >> (regs[d[3]] & 63))
        elif op == "or":
            wreg(d[1], regs[d[2]] | regs[d[3]])
        elif op == "and":
            wreg(d[1], regs[d[2]] & regs[d[3]])
        elif op == "mul":
            wreg(d[1], regs[d[2]] * regs[d[3]])
        elif op == "mulhu":
            wreg(d[1], (regs[d[2]] * regs[d[3]]) >> 64)
        elif op == "beq":
            if regs[d[1]] == regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "bne":
            if regs[d[1]] != regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "blt":
            if s64(regs[d[1]]) < s64(regs[d[2]]):
                next_pc = u64(pc + d[3])
        elif op == "bge":
            if s64(regs[d[1]]) >= s64(regs[d[2]]):
                next_pc = u64(pc + d[3])
        elif op == "bltu":
            if regs[d[1]] < regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "bgeu":
            if regs[d[1]] >= regs[d[2]]:
                next_pc = u64(pc + d[3])
        elif op == "jal":
            wreg(d[1], next_pc)
            next_pc = u64(pc + d[2])
        elif op == "jalr":
            tgt = u64(regs[d[2]] + d[3]) & (~1)
            wreg(d[1], next_pc)
            next_pc = tgt
        elif op == "sb":
            addr = u64(regs[d[1]] + d[3])
            if addr == UART0_BASE:
                uart.append(regs[d[2]] & 0xFF)
            else:
                return False, uart.decode("ascii", "replace"), steps
        else:
            return False, uart.decode("ascii", "replace"), steps
        pc = next_pc
        steps += 1
    return False, uart.decode("ascii", "replace"), steps


# ---------------------------------------------------------------------------
# Pure-Lean 4 Certificate Module Emitter (`os/PhysProofOS/SuperoptCryptoCerts.lean`)
# ---------------------------------------------------------------------------

def _fmt_word_list(words: Sequence[int]) -> str:
    lines = []
    for i, w in enumerate(words):
        comma = "," if i + 1 < len(words) else ""
        lines.append(f"  0x{w:08X}#32{comma}  -- +{4*i:02x}: {disasm_rv64(w)}")
    return "\n".join(lines)


def emit_lean_crypto_certificates(results: Dict[str, CegisResult]) -> str:
    """Emit standalone pure-Lean 4 kernel certificate module `PhysProofOS.SuperoptCryptoCerts`.

    Asserts that the chosen programs are the ones the proof templates are about, so
    zero untrusted solver logic ever enters the Lean 4 proof artifact.
    """
    expected = {
        "wc_mac_block_p61": [
            0x00351513, 0x02C536B3, 0x02C50533, 0x00355513, 0x00D50533, 0x00B50533, 0x03D55593,
            0x00A585B3, 0x00158593, 0x03D5D593, 0x00B50533, 0x00351513, 0x00355513, RET_WORD,
        ],
        "p61_mul": [
            0x00351513, 0x02B53633, 0x02B50533, 0x00361613, 0x00C50533, 0x00C53633, 0x00355513,
            0x00C50533, RET_WORD,
        ],
        "p61_mod_reduce": [
            enc_srli(11, 10, 61), enc_slli(10, 10, 3),
            enc_addi(11, 11, 1), enc_slli(11, 11, 3),
            enc_add(12, 10, 11), enc_sltu(10, 10, 12),
            enc_srli(12, 12, 3), enc_sub(10, 12, 10), RET_WORD,
        ],
        "p61_add_mod": [
            enc_add(10, 10, 11), enc_addi(11, 10, 1),
            enc_srli(11, 11, 61), enc_add(10, 10, 11),
            enc_slli(10, 10, 3), enc_srli(10, 10, 3), RET_WORD,
        ],
        "ct_select64": [
            enc_sltiu(10, 10, 1), enc_addi(10, 10, -1),
            enc_xor(11, 11, 12), enc_and(10, 10, 11),
            enc_xor(10, 10, 12), RET_WORD,
        ],
        "ct_eq64": [enc_xor(10, 10, 11), enc_sltiu(10, 10, 1), RET_WORD],
        "ct_is_zero64": [enc_sltiu(10, 10, 1), RET_WORD],
    }
    for k, exp_w in expected.items():
        if results[k].opt_words != exp_w:
            raise RuntimeError(
                f"The program chosen for {k} differs from the certified template:\n"
                f"  got: {[hex(x) for x in results[k].opt_words]}\n"
                f"  exp: {[hex(x) for x in exp_w]}"
            )

    # Read template from committed module body builder so output is 100% deterministic
    w_mac = results["wc_mac_block_p61"].opt_words
    w_mul = results["p61_mul"].opt_words
    w_mod = results["p61_mod_reduce"].opt_words
    w_add = results["p61_add_mod"].opt_words
    w_sel = results["ct_select64"].opt_words
    w_eq = results["ct_eq64"].opt_words
    w_zero = results["ct_is_zero64"].opt_words

    mut_mac_zero_p61 = mut_wc_mac_zero_if_p61_words()
    mut_mod_no_bias = list(w_mod)
    mut_mod_no_bias[2] = enc_addi(11, 11, 0)
    mut_sel_clobber_s0 = [enc_addi(8, 8, 1)] + list(w_sel)
    mut_eq_secret_branch = ref_ct_eq64_words()

    return _LEAN_CRYPTO_CERTS_TEMPLATE.format(
        w_mac=_fmt_word_list(w_mac),
        w_mul=_fmt_word_list(w_mul),
        w_mul_body=_fmt_word_list(w_mul[:-1]),
        w_mod=_fmt_word_list(w_mod),
        w_mod_ref=_fmt_word_list(ref_p61_mod_reduce_words()),
        w_add=_fmt_word_list(w_add),
        w_add_ref=_fmt_word_list(ref_p61_add_mod_words()),
        w_sel=_fmt_word_list(w_sel),
        w_sel_ref=_fmt_word_list(ref_ct_select64_words()),
        w_eq=_fmt_word_list(w_eq),
        w_eq_ref=_fmt_word_list(ref_ct_eq64_words()),
        w_zero=_fmt_word_list(w_zero),
        w_zero_ref=_fmt_word_list(ref_ct_is_zero64_words()),
        mut_mac_zero_p61=_fmt_word_list(mut_mac_zero_p61),
        mut_mod_no_bias=_fmt_word_list(mut_mod_no_bias),
        mut_sel_clobber_s0=_fmt_word_list(mut_sel_clobber_s0),
        mut_eq_secret_branch=_fmt_word_list(mut_eq_secret_branch),
    )


_LEAN_CRYPTO_CERTS_TEMPLATE = r'''import PhysProofISA.Rv64Isa
import PhysProofISA.Stage3Isa
import PhysProofISA.ItsCrypto
import PhysProofISA.ConstTime
import PhysProofOS.P61Rv64Mac
import PhysProofOS.RustcValidation
import PhysProofOS.RustcCryptoValidation
import PhysProofOS.SuperoptEquiv

/-!
# PhysProofOS.SuperoptCryptoCerts: certificates for short RV64IM crypto and field-arithmetic kernels

Generated by `os/scripts/rv64_cegis_superopt.py`, which picks each program from a fixed list of
hand-written candidates (filtered with counterexamples) and is not trusted. The programs are short, but
they are not proved to be the shortest. Every one is proved correct in this file for all inputs in its
stated range, with LP64 C-ABI callee-saved register preservation, memory invariance, `uartTx` invariance,
privileged CSR invariance (`privMode`, `pmpcfg0`, `satp`, `mtvec`), static `ConstTime.checkBlockCtOk`,
dynamic `collectCtTrace` noninterference, and direct links to `PhysProofISA.ItsCrypto`:

| Target Kernel | Baseline | Short version | Difference | Branches | CT & Frame |
| :--- | ---: | ---: | ---: | :---: | :---: |
| `wc_mac_block_p61` (vs live `rustc 1.100.0`) | 48 insns (192 B) | 14 insns (56 B) | -70.8% | 0 -> 0 | Verified |
| `p61_mul` (vs `P61Rv64Mac.p61MulRoutine` + `ret`) | 17 insns (68 B) | 9 insns (36 B) | -47.1% | 0 -> 0 | Verified (`p61_prime`) |
| `p61_mod_reduce` (vs `rustc` `gmRed64` `mulhu 9`) | 10 insns (40 B) | 9 insns (36 B) | -10.0% | 0 -> 0 | Verified (0 `mulhu`) |
| `p61_add_mod` (vs standalone `P61Rv64Mac` add) | 8 insns (32 B) | 7 insns (28 B) | -12.5% | 0 -> 0 | Verified (0 `P61` load) |
| `ct_select64` (vs `(x & m) \| (y & ~m)`) | 7 insns (28 B) | 6 insns (24 B) | -14.3% | 0 -> 0 | Verified (XOR-blend) |
| `ct_eq64` (vs branchy `beq` equality) | 5 insns (20 B) | 3 insns (12 B) | -40.0% | 1 -> 0 | Verified (CT upgrade) |
| `ct_is_zero64` (vs branchy `beq` zero-test) | 5 insns (20 B) | 2 insns (8 B) | -60.0% | 1 -> 0 | Verified (CT upgrade) |
| **Combined 7-Kernel Crypto Suite** | **100 insns (400 B)** | **50 insns (200 B)** | **-50.0%** | **2 -> 0** | **100% Kernel-Checked** |

Includes **4 kernel-rejected negative-control mutants** (subtle `t = 2^61` carry overflow on
`wc_mac_block_p61`, missing `+1` bias on `p61_mod_reduce`, callee-saved `s0` clobber on
`ct_select64`, and secret-dependent `beq` branch on `ct_eq64`).

Strictly pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` / `bv_decide` / `native_decide`**,
axioms `⊆ {{propext, Classical.choice, Quot.sound}}`.
-/

namespace PhysProofOS.SuperoptCryptoCerts

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofISA.ItsCrypto
open PhysProofISA.ConstTime
open PhysProofOS.P61Rv64Mac
open PhysProofOS.RustcValidation
open PhysProofOS.RustcCryptoValidation
open PhysProofOS.SuperoptEquiv

/-! ### Section 1: Compact Linear-Size RV64IM Symbolic Evaluator & Tight Frame Preservation -/

/-- Tight peripheral & privileged CSR invariance matching Phase 3 frame strengthening:
    definitional alias for `PhysProofOS.SuperoptEquiv.SysFramePreserved` (`uartTx`,
    `privMode`, `pmpcfg0`, `satp`, `mtvec` invariance). -/
abbrev UartAndPrivCsrPreserved := SysFramePreserved

private def regGetC (regs : BitVec 5 → BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else regs r

private def regSetC (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64) :
    BitVec 5 → BitVec 64 :=
  if rd == 0#5 then regs else fun k => if k == rd then v else regs k

private def stepAluC (w : BitVec 32) (regs : BitVec 5 → BitVec 64) : Option (BitVec 5 → BitVec 64) :=
  match decodeStage3 w with
  | .mul rd rs1 rs2 => some (regSetC regs rd (regGetC regs rs1 * regGetC regs rs2))
  | .mulhu rd rs1 rs2 => some (regSetC regs rd (BitVec.ofNat 64 (((regGetC regs rs1).toNat * (regGetC regs rs2).toNat) >>> 64)))
  | .base (.addi rd rs1 imm12) => some (regSetC regs rd (regGetC regs rs1 + imm12.signExtend 64))
  | .base (.sltiu rd rs1 imm12) => some (regSetC regs rd (if BitVec.ult (regGetC regs rs1) (imm12.signExtend 64) then 1#64 else 0#64))
  | .base (.xori rd rs1 imm12) => some (regSetC regs rd (regGetC regs rs1 ^^^ imm12.signExtend 64))
  | .base (.slli rd rs1 shamt) => some (regSetC regs rd (regGetC regs rs1 <<< shamt.toNat))
  | .base (.srli rd rs1 shamt) => some (regSetC regs rd (regGetC regs rs1 >>> shamt.toNat))
  | .base (.add rd rs1 rs2) => some (regSetC regs rd (regGetC regs rs1 + regGetC regs rs2))
  | .base (.sub rd rs1 rs2) => some (regSetC regs rd (regGetC regs rs1 - regGetC regs rs2))
  | .base (.sltu rd rs1 rs2) => some (regSetC regs rd (if BitVec.ult (regGetC regs rs1) (regGetC regs rs2) then 1#64 else 0#64))
  | .base (.xor rd rs1 rs2) => some (regSetC regs rd (regGetC regs rs1 ^^^ regGetC regs rs2))
  | .base (.or rd rs1 rs2) => some (regSetC regs rd (regGetC regs rs1 ||| regGetC regs rs2))
  | .base (.and rd rs1 rs2) => some (regSetC regs rd (regGetC regs rs1 &&& regGetC regs rs2))
  | _ => none

private def runAluC : List (BitVec 32) → (BitVec 5 → BitVec 64) → Option (BitVec 5 → BitVec 64)
  | [], regs => some regs
  | w :: ws, regs => match stepAluC w regs with | none => none | some regs' => runAluC ws regs'

private structure Reg8C where
  a0 : BitVec 64
  a1 : BitVec 64
  a2 : BitVec 64
  a3 : BitVec 64
  a4 : BitVec 64
  a5 : BitVec 64
  a6 : BitVec 64
  a7 : BitVec 64
  deriving DecidableEq

private def Reg8C.get (r : Reg8C) (idx : BitVec 5) : BitVec 64 :=
  if idx == 10#5 then r.a0
  else if idx == 11#5 then r.a1
  else if idx == 12#5 then r.a2
  else if idx == 13#5 then r.a3
  else if idx == 14#5 then r.a4
  else if idx == 15#5 then r.a5
  else if idx == 16#5 then r.a6
  else if idx == 17#5 then r.a7
  else 0#64

private def Reg8C.set (r : Reg8C) (idx : BitVec 5) (v : BitVec 64) : Reg8C :=
  if idx == 10#5 then {{ r with a0 := v }}
  else if idx == 11#5 then {{ r with a1 := v }}
  else if idx == 12#5 then {{ r with a2 := v }}
  else if idx == 13#5 then {{ r with a3 := v }}
  else if idx == 14#5 then {{ r with a4 := v }}
  else if idx == 15#5 then {{ r with a5 := v }}
  else if idx == 16#5 then {{ r with a6 := v }}
  else if idx == 17#5 then {{ r with a7 := v }}
  else r

private def isAregC (r : BitVec 5) : Bool :=
  r == 10#5 || r == 11#5 || r == 12#5 || r == 13#5 || r == 14#5 || r == 15#5 || r == 16#5 || r == 17#5

private def isAregOrZeroC (r : BitVec 5) : Bool := r == 0#5 || isAregC r

private def stepDecC (ins : Stage3Instr) (r : Reg8C) : Option Reg8C :=
  match ins with
  | .mul rd rs1 rs2 => if isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2 then some (r.set rd (r.get rs1 * r.get rs2)) else none
  | .mulhu rd rs1 rs2 => if isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2 then some (r.set rd (BitVec.ofNat 64 (((r.get rs1).toNat * (r.get rs2).toNat) >>> 64))) else none
  | .base (.addi rd rs1 imm12) => if isAregC rd && isAregOrZeroC rs1 then some (r.set rd (r.get rs1 + imm12.signExtend 64)) else none
  | .base (.sltiu rd rs1 imm12) => if isAregC rd && isAregOrZeroC rs1 then some (r.set rd (if BitVec.ult (r.get rs1) (imm12.signExtend 64) then 1#64 else 0#64)) else none
  | .base (.xori rd rs1 imm12) => if isAregC rd && isAregOrZeroC rs1 then some (r.set rd (r.get rs1 ^^^ imm12.signExtend 64)) else none
  | .base (.slli rd rs1 shamt) => if isAregC rd && isAregOrZeroC rs1 then some (r.set rd (r.get rs1 <<< shamt.toNat)) else none
  | .base (.srli rd rs1 shamt) => if isAregC rd && isAregOrZeroC rs1 then some (r.set rd (r.get rs1 >>> shamt.toNat)) else none
  | .base (.add rd rs1 rs2) => if isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2 then some (r.set rd (r.get rs1 + r.get rs2)) else none
  | .base (.sub rd rs1 rs2) => if isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2 then some (r.set rd (r.get rs1 - r.get rs2)) else none
  | .base (.sltu rd rs1 rs2) => if isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2 then some (r.set rd (if BitVec.ult (r.get rs1) (r.get rs2) then 1#64 else 0#64)) else none
  | .base (.xor rd rs1 rs2) => if isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2 then some (r.set rd (r.get rs1 ^^^ r.get rs2)) else none
  | .base (.or rd rs1 rs2) => if isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2 then some (r.set rd (r.get rs1 ||| r.get rs2)) else none
  | .base (.and rd rs1 rs2) => if isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2 then some (r.set rd (r.get rs1 &&& r.get rs2)) else none
  | _ => none

private def stepReg8C (w : BitVec 32) (r : Reg8C) : Option Reg8C :=
  stepDecC (decodeStage3 w) r

private def runReg8C : List (BitVec 32) → Reg8C → Option Reg8C
  | [], r => some r
  | w :: ws, r => match stepReg8C w r with | none => none | some r' => runReg8C ws r'

private theorem stepReg8C_of_decode {{w : BitVec 32}} {{ins : Stage3Instr}} {{r r' : Reg8C}}
    (hd : decodeStage3 w = ins) (hs : stepDecC ins r = some r') :
    stepReg8C w r = some r' := by
  unfold stepReg8C; rw [hd]; exact hs

private theorem runReg8C_cons {{w : BitVec 32}} {{ws : List (BitVec 32)}} {{r0 r1 r2 : Reg8C}}
    (h1 : stepReg8C w r0 = some r1) (h2 : runReg8C ws r1 = some r2) :
    runReg8C (w :: ws) r0 = some r2 := by
  simp only [runReg8C, h1]; exact h2

private def Reg8CAgrees (r : Reg8C) (regs : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, isAregC k = true → r.get k = regGetC regs k

private theorem reg8C_get_eq {{r : Reg8C}} {{regs : BitVec 5 → BitVec 64}} (h : Reg8CAgrees r regs)
    (k : BitVec 5) (hk : isAregOrZeroC k = true) : r.get k = regGetC regs k := by
  unfold isAregOrZeroC at hk
  simp only [Bool.or_eq_true] at hk
  rcases hk with h0 | ha
  · have hkz : k = 0#5 := beq_iff_eq.mp h0
    subst hkz; rfl
  · exact h k ha

private theorem reg8C_set_agrees {{r : Reg8C}} {{regs : BitVec 5 → BitVec 64}} (h : Reg8CAgrees r regs)
    (rd : BitVec 5) (hrd : isAregC rd = true) (v : BitVec 64) :
    Reg8CAgrees (r.set rd v) (regSetC regs rd v) := by
  intro k hk
  have hrd0 : (rd == 0#5) = false := by
    unfold isAregC at hrd; simp only [Bool.or_eq_true, beq_iff_eq] at hrd
    rcases hrd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  have hk0 : (k == 0#5) = false := by
    unfold isAregC at hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  have hgetSet : (r.set rd v).get k = if k == rd then v else r.get k := by
    unfold isAregC at hrd hk; simp only [Bool.or_eq_true, beq_iff_eq] at hrd hk
    rcases hrd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    rcases hk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rfl
  rw [hgetSet]; unfold regGetC regSetC
  simp only [hrd0, hk0, Bool.false_eq_true, ↓reduceIte]
  by_cases hkr : (k == rd) = true
  · simp [hkr]
  · simp only [hkr, Bool.false_eq_true, ↓reduceIte]
    have hprev := h k hk; unfold regGetC at hprev
    simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hprev; exact hprev

private theorem stepReg8C_refines (w : BitVec 32) (r r' : Reg8C) (regs : BitVec 5 → BitVec 64)
    (hAg : Reg8CAgrees r regs) (hStep : stepReg8C w r = some r') :
    ∃ regs', stepAluC w regs = some regs' ∧ Reg8CAgrees r' regs' ∧
      ∀ k, isAregC k = false → regGetC regs' k = regGetC regs k := by
  have hframe : ∀ rd v, isAregC rd = true → ∀ k, isAregC k = false →
      regGetC (regSetC regs rd v) k = regGetC regs k := by
    intro rd v hrd k hk
    unfold regGetC regSetC
    by_cases hk0 : (k == 0#5) = true
    · simp [hk0]
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      by_cases hrd0 : (rd == 0#5) = true
      · simp [hrd0]
      · simp only [hrd0, Bool.false_eq_true, ↓reduceIte]
        have hne : (k == rd) = false := by
          cases hkr : (k == rd)
          · rfl
          · have heq := beq_iff_eq.mp hkr; subst heq; rw [hrd] at hk; cases hk
        simp [hne]
  unfold stepReg8C stepDecC at hStep
  unfold stepAluC
  generalize decodeStage3 w = ins at hStep ⊢
  cases ins with
  | mul rd rs1 rs2 =>
    dsimp only at hStep ⊢
    by_cases hc : (isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
      rw [← reg8C_get_eq hAg rs1 hc.1.2, ← reg8C_get_eq hAg rs2 hc.2]
      exact ⟨_, rfl, reg8C_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
    · simp [hc] at hStep
  | mulhu rd rs1 rs2 =>
    dsimp only at hStep ⊢
    by_cases hc : (isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
      rw [← reg8C_get_eq hAg rs1 hc.1.2, ← reg8C_get_eq hAg rs2 hc.2]
      exact ⟨_, rfl, reg8C_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
    · simp [hc] at hStep
  | base b =>
    cases b with
    | addi rd rs1 _ | sltiu rd rs1 _ | xori rd rs1 _ | slli rd rs1 _ | srli rd rs1 _ =>
      dsimp only at hStep ⊢
      by_cases hc : (isAregC rd && isAregOrZeroC rs1) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8C_get_eq hAg rs1 hc.2]
        exact ⟨_, rfl, reg8C_set_agrees hAg rd hc.1 _, hframe rd _ hc.1⟩
      · simp [hc] at hStep
    | add rd rs1 rs2 | sub rd rs1 rs2 | sltu rd rs1 rs2 | xor rd rs1 rs2 | or rd rs1 rs2 | and rd rs1 rs2 =>
      dsimp only at hStep ⊢
      by_cases hc : (isAregC rd && isAregOrZeroC rs1 && isAregOrZeroC rs2) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8C_get_eq hAg rs1 hc.1.2, ← reg8C_get_eq hAg rs2 hc.2]
        exact ⟨_, rfl, reg8C_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
      · simp [hc] at hStep
    | _ => cases hStep
  | _ => cases hStep

private theorem runReg8C_refines (ws : List (BitVec 32)) :
    ∀ r r' regs, Reg8CAgrees r regs → runReg8C ws r = some r' →
      ∃ regs', runAluC ws regs = some regs' ∧ Reg8CAgrees r' regs' ∧
        ∀ k, isAregC k = false → regGetC regs' k = regGetC regs k := by
  induction ws with
  | nil =>
    intro r r' regs hAg hRun
    unfold runReg8C at hRun; cases hRun
    exact ⟨regs, rfl, hAg, fun _ _ => rfl⟩
  | cons w rest ih =>
    intro r r' regs hAg hRun
    unfold runReg8C at hRun
    cases hs : stepReg8C w r with
    | none => rw [hs] at hRun; cases hRun
    | some r1 =>
      rw [hs] at hRun
      rcases stepReg8C_refines w r r1 regs hAg hs with ⟨regs1, ha1, hAg1, hFr1⟩
      rcases ih r1 r' regs1 hAg1 hRun with ⟨regs2, ha2, hAg2, hFr2⟩
      refine ⟨regs2, ?_, hAg2, fun k hk => (hFr2 k hk).trans (hFr1 k hk)⟩
      unfold runAluC; rw [ha1]; exact ha2

private theorem ite_false_eq_trueC {{α : Type}} (a b : α) :
    (if (false = true) then a else b) = b := rfl

private theorem inDramRange_mromC (p : BitVec 64)
    (hLo : 0x80000000 ≤ p.toNat) (hHi : p.toNat + 4 ≤ 0x80001000) :
    inDramRange p 4 = true := by
  have hb : ∀ k < 4, inDram (p + BitVec.ofNat 64 k) = true := fun k hk => by
    unfold inDram DRAM_BASE RESET_PC DRAM_SIZE
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold inDramRange
  have h0 := hb 0 (by omega); simp only [BitVec.add_zero] at h0
  simp only [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), Bool.and_self]

private theorem stepStage3_fetch_okC (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true) :
    (st.halted || st.trapped) = false ∧
    bumpWalk {{ st with mcycle := st.mcycle + 1 }} = {{ st with mcycle := st.mcycle + 1 }} ∧
    translateStage3 {{ st with mcycle := st.mcycle + 1 }} st.pc 4 .exec = .ok st.pc ∧
    inDramRange st.pc 4 = true := by
  have hcond : (st.halted || st.trapped) = false := by simp [hH, hT]
  have hbump : bumpWalk {{ st with mcycle := st.mcycle + 1 }} = {{ st with mcycle := st.mcycle + 1 }} := by
    unfold bumpWalk; simp [hPriv]
  have hbyteRom : ∀ k : Nat, k < 4 → inMModeRom (st.pc + BitVec.ofNat 64 k) = true := fun k hk => by
    unfold inMModeRom; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hr0 : inMModeRom st.pc = true := by simpa using hbyteRom 0 (by omega)
  have hpmp4 : pmpAllow8Range {{ st with mcycle := st.mcycle + 1 }} PRIV_M st.pc 4 PMP_X = true := by
    unfold pmpAllow8Range
    have heq : ∀ a, pmpAllow8 {{ st with mcycle := st.mcycle + 1 }} PRIV_M a PMP_X = pmpAllow8 st PRIV_M a PMP_X := fun _ => rfl
    simp only [heq, hPmp _ hr0, hPmp _ (hbyteRom 1 (by omega)), hPmp _ (hbyteRom 2 (by omega)), hPmp _ (hbyteRom 3 (by omega)), Bool.and_self]
  have htrans : translateStage3 {{ st with mcycle := st.mcycle + 1 }} st.pc 4 .exec = .ok st.pc := by
    cases st with
    | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped =>
      simp only at hPriv hpmp4; subst hPriv
      change (if pmpAllow8Range _ PRIV_M pc 4 PMP_X then TransResult.ok pc else TransResult.accessFault) = _
      rw [hpmp4]; rfl
  exact ⟨hcond, hbump, htrans, inDramRange_mromC st.pc hLo hHi⟩

private theorem writeReg3_eq_regSetC_pc (st1 : Stage3State) (pc : BitVec 64) (rd : BitVec 5) (v : BitVec 64) :
    {{ writeReg3 st1 rd v with pc := pc + 4#64 }} =
      {{ st1 with pc := pc + 4#64, regs := regSetC st1.regs rd v }} := by
  unfold writeReg3 regSetC; by_cases h : rd == 0#5 <;> simp [h]

private def stepTargetC (w : BitVec 32) (pc : BitVec 64) (regs : BitVec 5 → BitVec 64) :
    Option (BitVec 64 × (BitVec 5 → BitVec 64)) :=
  match stepAluC w regs with
  | some regs' => some (pc + 4#64, regs')
  | none =>
    match decodeStage3 w with
    | .base (.jalr rd rs1 imm12) =>
      if rd == 0#5 then some ((regGetC regs rs1 + imm12.signExtend 64) &&& ~~~1#64, regs) else none
    | .base (.beq rs1 rs2 off) =>
      some (if regGetC regs rs1 == regGetC regs rs2 then pc + off.signExtend 64 else pc + 4#64, regs)
    | _ => none

private theorem stepTargetC_of_stepAluC {{w : BitVec 32}} {{pc : BitVec 64}} {{regs regs' : BitVec 5 → BitVec 64}}
    (hA : stepAluC w regs = some regs') :
    stepTargetC w pc regs = some (pc + 4#64, regs') := by
  unfold stepTargetC; rw [hA]

private theorem stepStage3_of_stepTargetC_aux (st st1 : Stage3State) (w : BitVec 32)
    (pc' : BitVec 64) (regs' : BitVec 5 → BitVec 64)
    (hcond : (st.halted || st.trapped) = false)
    (hbump : bumpWalk {{ st with mcycle := st.mcycle + 1 }} = st1)
    (htrans : translateStage3 st1 st.pc 4 .exec = .ok st.pc)
    (hdram : inDramRange st.pc 4 = true)
    (hW : readU32 st1.mem st.pc = w) (hT : stepTargetC w st.pc st1.regs = some (pc', regs')) :
    stepStage3 st = {{ st1 with pc := pc', regs := regs' }} := by
  unfold stepTargetC stepAluC at hT
  cases hdec : decodeStage3 w with
  | mul rd _ _ =>
    rw [hdec] at hT; cases hT
    unfold stepStage3; rw [hcond, ite_false_eq_trueC, hbump]; dsimp only; rw [htrans]; dsimp only
    rw [hdram, Bool.not_true, ite_false_eq_trueC, hW, hdec]; exact writeReg3_eq_regSetC_pc st1 st.pc rd _
  | mulhu rd _ _ =>
    rw [hdec] at hT; cases hT
    unfold stepStage3; rw [hcond, ite_false_eq_trueC, hbump]; dsimp only; rw [htrans]; dsimp only
    rw [hdram, Bool.not_true, ite_false_eq_trueC, hW, hdec]; exact writeReg3_eq_regSetC_pc st1 st.pc rd _
  | base b =>
    rw [hdec] at hT
    cases b with
    | addi rd _ _ | sltiu rd _ _ | xori rd _ _ | slli rd _ _ | srli rd _ _
    | add rd _ _ | sub rd _ _ | sltu rd _ _ | xor rd _ _ | or rd _ _ | and rd _ _ =>
      cases hT
      unfold stepStage3; rw [hcond, ite_false_eq_trueC, hbump]; dsimp only; rw [htrans]; dsimp only
      rw [hdram, Bool.not_true, ite_false_eq_trueC, hW, hdec]; exact writeReg3_eq_regSetC_pc st1 st.pc rd _
    | jalr rd rs1 imm12 =>
      dsimp only at hT
      by_cases hrd0 : (rd == 0#5) = true
      · simp only [hrd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hT
        rcases hT with ⟨rfl, rfl⟩
        unfold stepStage3; rw [hcond, ite_false_eq_trueC, hbump]; dsimp only; rw [htrans]; dsimp only
        rw [hdram, Bool.not_true, ite_false_eq_trueC, hW, hdec]
        unfold writeReg3; simp only [hrd0, ↓reduceIte]; rfl
      · simp [hrd0] at hT
    | beq rs1 rs2 off =>
      cases hT
      unfold stepStage3; rw [hcond, ite_false_eq_trueC, hbump]; dsimp only; rw [htrans]; dsimp only
      rw [hdram, Bool.not_true, ite_false_eq_trueC, hW, hdec]; rfl
    | _ => cases hT
  | _ => rw [hdec] at hT; cases hT

private theorem stepStage3_of_stepAluC_pmp (st : Stage3State) (w : BitVec 32) (regs' : BitVec 5 → BitVec 64)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w) (hA : stepAluC w st.regs = some regs') :
    stepStage3 st = {{ st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := regs' }} := by
  rcases stepStage3_fetch_okC st hPriv hH hT hLo hHi hPmp with ⟨hcond, hbump, htrans, hdram⟩
  exact stepStage3_of_stepTargetC_aux st {{ st with mcycle := st.mcycle + 1 }} w (st.pc + 4#64) regs' hcond hbump htrans hdram hW (stepTargetC_of_stepAluC hA)

private theorem runStage3_aluC (words : List (BitVec 32)) (st : Stage3State) (regs' : BitVec 5 → BitVec 64)
    (hReady : MModeRomExecReady st words) (hAlu : runAluC words st.regs = some regs') :
    runStage3 words.length st =
      {{ st with mcycle := st.mcycle + words.length, pc := st.pc + BitVec.ofNat 64 (4 * words.length), regs := regs' }} := by
  induction words generalizing st with
  | nil => simp only [runAluC, Option.some.injEq] at hAlu; subst hAlu; simp [runStage3]
  | cons w ws ih =>
    rcases hReady with ⟨hP, hH, hT, hLo, hHi, hPmp, hCode⟩
    simp only [List.length_cons] at hHi ⊢
    unfold runAluC at hAlu
    cases hs : stepAluC w st.regs with
    | none => rw [hs] at hAlu; cases hAlu
    | some r1 =>
      rw [hs] at hAlu
      have hw0 : readU32 st.mem st.pc = w := by simpa using hCode 0 w rfl
      have hst1 := stepStage3_of_stepAluC_pmp st w r1 hP hH hT hLo (by omega) hPmp hw0 hs
      have hpc1 : (st.pc + 4#64).toNat = st.pc.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hReady1 : MModeRomExecReady (stepStage3 st) ws := by
        rw [hst1]
        refine ⟨hP, hH, hT, by dsimp only; omega, by dsimp only; omega, hPmp, ?_⟩
        intro i wi hwi; dsimp only
        have haddr : st.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
          rw [BitVec.add_assoc]; congr 1; change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * i) = _
          rw [← BitVec.ofNat_add]; congr 1; omega
        rw [haddr]; exact hCode (i + 1) wi hwi
      have hrec := ih (stepStage3 st) hReady1 (by rw [hst1]; exact hAlu)
      unfold runStage3; rw [hrec, hst1]; dsimp only
      have hcyc : st.mcycle + 1 + ws.length = st.mcycle + (ws.length + 1) := by omega
      have hpcF : st.pc + 4#64 + BitVec.ofNat 64 (4 * ws.length) = st.pc + BitVec.ofNat 64 (4 * (ws.length + 1)) := by
        rw [BitVec.add_assoc]; congr 1; change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * ws.length) = _
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [hcyc, hpcF]

private theorem dec_retC : decodeStage3 0x00008067#32 = .base (.jalr 0#5 1#5 0#12) := by decide

private theorem stepStage3_retC {{m : BitVec 64 → BitVec 8}} {{p : BitVec 64}}
    {{r : BitVec 5 → BitVec 64}} {{c : Nat}}
    (hLo : 0x80000000 ≤ p.toNat) (hHi : p.toNat + 4 ≤ 0x80001000)
    (hW : readU32 m p = 0x00008067#32) :
    stepStage3 {{ mem := m, pc := p, regs := r, mcycle := c }} =
      {{ mem := m, regs := r, mcycle := c + 1, pc := (readReg3 {{ mem := m, pc := p, regs := r, mcycle := c }} 1#5 + 0#64) &&& (~~~1#64) }} := by
  let st : Stage3State := {{ mem := m, pc := p, regs := r, mcycle := c }}
  rcases stepStage3_fetch_okC st rfl rfl rfl hLo hHi (pmpAllowsMModeRom_of_pmpOff st rfl) with ⟨hcond, hbump, htrans, hdram⟩
  have hT : stepTargetC 0x00008067#32 p r = some ((regGetC r 1#5 + 0#64) &&& ~~~1#64, r) := by
    unfold stepTargetC stepAluC; rw [dec_retC]; rfl
  exact stepStage3_of_stepTargetC_aux st {{ st with mcycle := c + 1 }} 0x00008067#32 _ r hcond hbump htrans hdram hW hT

private theorem execRv64Func_body_retC (body : List (BitVec 32)) (extraFuel : Nat)
    (regs regs' : BitVec 5 → BitVec 64)
    (hLen : 4 * (body.length + 1) ≤ 0x0E00)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hAlu : runAluC body regs = some regs')
    (hRaKeep : regGetC regs' 1#5 = regGetC regs 1#5) :
    let init := mkRv64CallState (body ++ [0x00008067#32]) regs
    let st' := execRv64Func (body.length + 1 + extraFuel) init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    st'.regs = regs' ∧ st'.mem = init.mem ∧ UartAndPrivCsrPreserved init st' := by
  have hLoaded := codeLoadedAt_initStage3Mem (body ++ [0x00008067#32]) [] [] (by simp; omega)
  have hRunBody : ∀ (ws : List (BitVec 32)) (st : Stage3State) (rOut : BitVec 5 → BitVec 64) (rem : Nat),
      st.privMode = PRIV_M → st.halted = false → st.trapped = false → st.pmpcfg0 = 0#64 →
      0x80000000 ≤ st.pc.toNat → st.pc.toNat + 4 * ws.length < 0x80000F00 →
      codeLoadedAt st.mem st.pc ws →
      runAluC ws st.regs = some rOut →
      execRv64Func (ws.length + rem) st =
        execRv64Func rem {{ st with mcycle := st.mcycle + ws.length, pc := st.pc + BitVec.ofNat 64 (4 * ws.length), regs := rOut }} := by
    intro ws
    induction ws with
    | nil => intro st rOut rem _ _ _ _ _ _ _ hA; unfold runAluC at hA; cases hA; simp
    | cons w rest ih =>
      intro st rOut rem hP hH hT hPmp hLo hHi hCode hA
      unfold runAluC at hA
      cases hs : stepAluC w st.regs with
      | none => rw [hs] at hA; cases hA
      | some r1 =>
        rw [hs] at hA
        have hNotRet : (st.pc == RustcValidation.RET_ADDR) = false := by
          apply beq_false_of_ne; intro heq
          have := congrArg BitVec.toNat heq; simp only [RustcValidation.RET_ADDR, BitVec.toNat_ofNat] at this; omega
        have hStep := stepStage3_of_stepAluC_pmp st w r1 hP hH hT hLo (by simp at hHi; omega)
          (pmpAllowsMModeRom_of_pmpOff st hPmp) (by simpa using hCode 0 w rfl) hs
        have hCodeRest : codeLoadedAt st.mem (st.pc + 4#64) rest := by
          intro i wi hwi
          have haddr : st.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [haddr]; exact hCode (i + 1) wi hwi
        have hStepLen : (w :: rest).length + rem = (rest.length + rem) + 1 := by simp; omega
        rw [hStepLen]; conv => lhs; unfold execRv64Func
        simp only [hNotRet, Bool.false_eq_true, ↓reduceIte, hStep]
        have hPc1 : (st.pc + 4#64).toNat = st.pc.toNat + 4 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hpcEq : st.pc + 4#64 + BitVec.ofNat 64 (4 * rest.length) = st.pc + BitVec.ofNat 64 (4 * (w :: rest).length) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
        have hcycEq : st.mcycle + 1 + rest.length = st.mcycle + (w :: rest).length := by simp only [List.length_cons]; omega
        rw [ih {{ st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := r1 }} rOut rem hP hH hT hPmp (by dsimp only; omega) (by dsimp only; simp at hHi; omega) hCodeRest hA]
        change execRv64Func rem {{ st with mcycle := st.mcycle + 1 + rest.length, pc := st.pc + 4#64 + BitVec.ofNat 64 (4 * rest.length), regs := rOut }} = _
        rw [hpcEq, hcycEq]
  have hCodeBody : codeLoadedAt (initStage3Mem (body ++ [0x00008067#32]) [] []) MROM_BASE body := by
    intro i w hw
    have hi : i < body.length := by
      cases h : body[i]? with
      | none => rw [h] at hw; cases hw
      | some _ => exact Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at h; cases h)
    exact hLoaded i w (by rw [List.getElem?_append_left hi]; exact hw)
  have hFuelEq : body.length + 1 + extraFuel = body.length + (1 + extraFuel) := by omega
  dsimp only
  rw [hFuelEq, hRunBody body (mkRv64CallState (body ++ [0x00008067#32]) regs) regs' (1 + extraFuel)
    rfl rfl rfl rfl (by simp [mkRv64CallState, MROM_BASE]) (by simp only [mkRv64CallState, MROM_BASE, BitVec.toNat_ofNat]; omega) hCodeBody hAlu]
  let stMid : Stage3State :=
    {{ mem := initStage3Mem (body ++ [0x00008067#32]) [] [],
       pc := MROM_BASE + BitVec.ofNat 64 (4 * body.length),
       regs := regs',
       mcycle := 0 + body.length }}
  have hNotRetMid : (stMid.pc == RustcValidation.RET_ADDR) = false := by
    apply beq_false_of_ne; intro heq
    have := congrArg BitVec.toNat heq; simp only [stMid, MROM_BASE, RustcValidation.RET_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have hRetWord : readU32 stMid.mem stMid.pc = 0x00008067#32 := hLoaded body.length 0x00008067#32 (by simp)
  have hRetStep : stepStage3 stMid =
      {{ mem := initStage3Mem (body ++ [0x00008067#32]) [] [],
         regs := regs', mcycle := 0 + body.length + 1,
         pc := (readReg3 stMid 1#5 + 0#64) &&& (~~~1#64) }} :=
    stepStage3_retC (by simp [MROM_BASE]; omega) (by simp [MROM_BASE]; omega) hRetWord
  have hRaMid : readReg3 stMid 1#5 = RustcValidation.RET_ADDR := by
    change regGetC regs' 1#5 = RustcValidation.RET_ADDR; rw [hRaKeep]; exact hRa
  have hMaskRet : (RustcValidation.RET_ADDR + 0#64) &&& (~~~1#64) = RustcValidation.RET_ADDR := by decide
  have hStep1 : 1 + extraFuel = extraFuel + 1 := by omega
  change let st' := execRv64Func (1 + extraFuel) stMid
         st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
         st'.regs = regs' ∧ st'.mem = (mkRv64CallState (body ++ [0x00008067#32]) regs).mem ∧
         UartAndPrivCsrPreserved (mkRv64CallState (body ++ [0x00008067#32]) regs) st'
  dsimp only
  rw [hStep1]; unfold execRv64Func
  simp only [hNotRetMid, Bool.false_eq_true, ↓reduceIte, hRetStep, hRaMid, hMaskRet]
  rw [execRv64Func_at_ret extraFuel _ rfl]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem execCryptoFunc_eq_execRv64FuncC (n : Nat) (st : Stage3State) :
    execCryptoFunc n st = execRv64Func n st := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    unfold execCryptoFunc execRv64Func
    have hEqRet : RustcCryptoValidation.RET_ADDR = RustcValidation.RET_ADDR := rfl
    rw [hEqRet]; split
    · rfl
    · exact ih (stepStage3 st)

private theorem calleeSaved_not_aregC (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    isAregC r = false := by
  revert r hr; decide

private theorem calleeSaved_not_argRange (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    r < 10#5 ∨ 17#5 < r := by
  revert r hr; decide

private theorem reg8C_agrees_init (regs : BitVec 5 → BitVec 64) :
    Reg8CAgrees ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩ regs := by
  intro k hk; unfold isAregC at hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rfl

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem p61_bv_eq_const : ((-1#12).signExtend 64 >>> 3) = P61_BV := by decide
private theorem p61_bv_toNatC : P61_BV.toNat = P61 := by decide
private theorem p61_lt_2p64C : P61 < 2 ^ 64 := by decide

private theorem bv64_and_P61_toNatC (x : BitVec 64) : (x &&& P61_BV).toNat = x.toNat % 2 ^ 61 := by
  rw [BitVec.toNat_and, p61_bv_toNatC]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show P61 = 2 ^ 61 - 1 from rfl, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < 61 <;> simp [hi]

private theorem bv64_or_shift3_toNatC (hi lo3 : BitVec 64)
    (hhi : hi.toNat < 2 ^ 58) (hlo : lo3.toNat < 8) :
    ((hi <<< 3) ||| lo3).toNat = hi.toNat * 8 + lo3.toNat := by
  have hlt64 : hi.toNat * 2 ^ 3 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hhi (by decide)) (by decide)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]
  show (hi.toNat * 8) ||| lo3.toNat = hi.toNat * 8 + lo3.toNat
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rw [show (8 : Nat) = 4 * 2 from rfl, ← Nat.mul_assoc, Nat.mul_mod_left, Nat.mul_add_mod_self_right]
    simp
  | succ i1 =>
    cases i1 with
    | zero =>
      simp only [Nat.testBit_succ, Nat.testBit_zero]
      have h8 : hi.toNat * 8 = 2 * (hi.toNat * 4) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
      rw [h8, Nat.mul_div_cancel_left _ (by decide), Nat.mul_add_div (by decide)]
      have h4 : hi.toNat * 4 = (hi.toNat * 2) * 2 := by rw [Nat.mul_assoc]
      rw [h4, Nat.mul_mod_left, Nat.mul_add_mod_self_right]; simp
    | succ i2 =>
      cases i2 with
      | zero =>
        simp only [Nat.testBit_succ, Nat.testBit_zero, Nat.div_div_eq_div_mul]
        have h8 : hi.toNat * 8 = 4 * (hi.toNat * 2) := by rw [Nat.mul_comm 4, Nat.mul_assoc]
        rw [h8, show (2 : Nat) * 2 = 4 from rfl, Nat.mul_div_cancel_left _ (by decide), Nat.mul_add_div (by decide)]
        rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right]; simp
      | succ k =>
        have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
        have hrb : lo3.toNat.testBit (k + 3) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (by rw [hpow]; exact Nat.le_mul_of_pos_right 8 (Nat.pow_pos (by decide))))
        rw [hrb, Bool.or_false]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.div_div_eq_div_mul]
        have hdiv1 : hi.toNat * 8 / 8 = hi.toNat := Nat.mul_div_cancel _ (by decide)
        have hdiv2 : (hi.toNat * 8 + lo3.toNat) / 8 = hi.toNat := by
          rw [Nat.mul_comm hi.toNat 8, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo, Nat.add_zero]
        rw [hdiv1, hdiv2]

/-! ### Target 1: `wc_mac_block_p61`: live `rustc 1.100.0` `48 → 14` insns (fused MAC modulo `2^61 - 1` on `8 * k1`) -/

def opt_wc_mac_block_words : List (BitVec 32) := [
{w_mac}
]

def opt_wc_mac_block_body : List (BitVec 32) := opt_wc_mac_block_words.take 13

private theorem opt_wc_mac_block_words_eq :
    opt_wc_mac_block_words = opt_wc_mac_block_body ++ [0x00008067#32] := rfl

private theorem dec_mac00 : decodeStage3 0x00351513#32 = .base (.slli 10#5 10#5 3#6) := by decide
private theorem dec_mac01 : decodeStage3 0x02C536B3#32 = .mulhu 13#5 10#5 12#5 := by decide
private theorem dec_mac02 : decodeStage3 0x02C50533#32 = .mul 10#5 10#5 12#5 := by decide
private theorem dec_mac03 : decodeStage3 0x00355513#32 = .base (.srli 10#5 10#5 3#6) := by decide
private theorem dec_mac04 : decodeStage3 0x00D50533#32 = .base (.add 10#5 10#5 13#5) := by decide
private theorem dec_mac05 : decodeStage3 0x00B50533#32 = .base (.add 10#5 10#5 11#5) := by decide
private theorem dec_mac06 : decodeStage3 0x03D55593#32 = .base (.srli 11#5 10#5 61#6) := by decide
private theorem dec_mac07 : decodeStage3 0x00A585B3#32 = .base (.add 11#5 11#5 10#5) := by decide
private theorem dec_mac08 : decodeStage3 0x00158593#32 = .base (.addi 11#5 11#5 1#12) := by decide
private theorem dec_mac09 : decodeStage3 0x03D5D593#32 = .base (.srli 11#5 11#5 61#6) := by decide

/-- Dataflow of `opt_wc_mac_block_words`. With `P = k1 * msg`, the high word of `(8 * k1) * msg` is
    `P / 2^61` and the low word is `8 * (P % 2^61)`, so `s = P % 2^61 + P / 2^61 + k2` needs no mask
    constant. The quotient `q = s / P61` is then computed from the top bits of `s + s / 2^61 + 1`. -/
private def shl3WcMac61Bv (k1 k2 msg : BitVec 64) : BitVec 64 :=
  let hi  := BitVec.ofNat 64 (((k1 <<< 3).toNat * msg.toNat) >>> 64)
  let lo  := (k1 <<< 3) * msg
  let s   := (lo >>> 3) + hi + k2
  let q   := ((s >>> 61) + s + (1#12).signExtend 64) >>> 61
  ((s + q) <<< 3) >>> 3

/-- Product decomposition shared by `shl3WcMac61Bv_exact` and `shl3P61MulBv_exact`: for `a, b < P61`
    the two halves of the 128-bit product `(8 * a) * b` are `a * b / 2^61` and `8 * (a * b % 2^61)`. -/
private theorem p61_shl3_prodC (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    (BitVec.ofNat 64 (((a <<< 3).toNat * b.toNat) >>> 64)).toNat = a.toNat * b.toNat / 2 ^ 61 ∧
    ((a <<< 3) * b).toNat = 8 * (a.toNat * b.toNat % 2 ^ 61) ∧
    a.toNat * b.toNat ≤ (2 ^ 61 - 2) * (2 ^ 61 - 2) := by
  have hPle : a.toNat * b.toNat ≤ (2 ^ 61 - 2) * (2 ^ 61 - 2) :=
    Nat.mul_le_mul (by simp only [P61] at *; omega) (by simp only [P61] at *; omega)
  have ha8 : (a <<< 3).toNat = 8 * a.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp only [P61] at *; omega
  have hprod : (a <<< 3).toNat * b.toNat = 8 * (a.toNat * b.toNat) := by rw [ha8, Nat.mul_assoc]
  refine ⟨?_, ?_, hPle⟩
  · rw [hprod, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.toNat_mul, hprod]; omega

/-- For all `k1, k2, msg < P61`, `shl3WcMac61Bv` equals `PhysProofISA.ItsCrypto.wcMac61`. -/
theorem shl3WcMac61Bv_exact (k1 k2 msg : BitVec 64)
    (hk1 : k1.toNat < P61) (hk2 : k2.toNat < P61) (hmsg : msg.toNat < P61) :
    shl3WcMac61Bv k1 k2 msg =
      BitVec.ofNat 64 (PhysProofISA.ItsCrypto.wcMac61 ⟨k1.toNat, hk1⟩ ⟨k2.toNat, hk2⟩ ⟨msg.toNat, hmsg⟩).val := by
  change _ = BitVec.ofNat 64 (((k1.toNat * msg.toNat) % P61 + k2.toNat) % P61)
  apply BitVec.eq_of_toNat_eq
  obtain ⟨hhi, hlo, hPle⟩ := p61_shl3_prodC k1 msg hk1 hmsg
  simp only [shl3WcMac61Bv]
  generalize k1.toNat * msg.toNat = P at *
  generalize BitVec.ofNat 64 (((k1 <<< 3).toNat * msg.toNat) >>> 64) = hi at *
  generalize (k1 <<< 3) * msg = lo at *
  have hl3 : (lo >>> 3).toNat = P % 2 ^ 61 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hlo]; omega
  generalize lo >>> 3 = l3 at *
  have hone : ((1#12).signExtend 64).toNat = 1 := by decide
  generalize (1#12).signExtend 64 = one at *
  have hs : (l3 + hi + k2).toNat = P % 2 ^ 61 + P / 2 ^ 61 + k2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hl3, hhi]; simp only [P61] at *; omega
  generalize l3 + hi + k2 = s at *
  have hsle : s.toNat < 3 * 2 ^ 61 := by simp only [P61] at *; omega
  have hq : ((s >>> 61) + s + one).toNat = s.toNat / 2 ^ 61 + s.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hone]; omega
  generalize (s >>> 61) + s + one = q3 at *
  have hr : (s + q3 >>> 61).toNat = s.toNat + (s.toNat / 2 ^ 61 + s.toNat + 1) / 2 ^ 61 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hq]; omega
  generalize s + q3 >>> 61 = r at *
  have hcong : (P + k2.toNat) % P61 = s.toNat % P61 := by rw [hs]; simp only [P61] at *; clear hr hq; omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, hr, Nat.mod_add_mod, hcong]
  generalize s.toNat = n at *
  simp only [P61] at *
  clear hs hcong hhi hl3 hlo hr hq
  -- `q` is the quotient of `n` by `2^61 - 1`, so `n + q` is the remainder plus `q * 2^61`.
  have key : ∀ q m : Nat, q < 4 → m < 2 ^ 61 - 1 → n = m + (2 ^ 61 - 1) * q → (n / 2 ^ 61 + n + 1) / 2 ^ 61 = q →
      ((n + (n / 2 ^ 61 + n + 1) / 2 ^ 61) * 2 ^ 3 % 2 ^ 64) / 2 ^ 3 = (n % (2 ^ 61 - 1)) % 2 ^ 64 := by
    intro q m hq hm hn hdiv
    have hmod : n % (2 ^ 61 - 1) = m := by rw [hn, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hm
    have hsum : n + q = m + 2 ^ 61 * q := by omega
    rw [hdiv, hmod, hsum, Nat.mul_comm, show (2 : Nat) ^ 64 = 2 ^ 3 * 2 ^ 61 from rfl, Nat.mul_mod_mul_left,
      Nat.mul_div_cancel_left _ (by decide), Nat.add_mul_mod_self_left]
    omega
  obtain ⟨d, hd⟩ : ∃ d, n / 2 ^ 61 = d := ⟨_, rfl⟩
  have hd1 : d * 2 ^ 61 ≤ n := hd ▸ Nat.div_mul_le_self n _
  have hd2 : n < d * 2 ^ 61 + 2 ^ 61 := by omega
  rw [hd] at key ⊢
  clear hd
  obtain ⟨q, hq⟩ : ∃ q, (d + n + 1) / 2 ^ 61 = q := ⟨_, rfl⟩
  have hq1 : q * 2 ^ 61 ≤ d + n + 1 := hq ▸ Nat.div_mul_le_self _ _
  have hq2 : d + n + 1 < q * 2 ^ 61 + 2 ^ 61 := by omega
  exact key q (n - (2 ^ 61 - 1) * q) (by omega) (by omega) (by omega) hq

private theorem runReg8C_opt_wc_mac_block (r0 : Reg8C) :
    ∃ r', runReg8C opt_wc_mac_block_body r0 = some r' ∧ r'.a0 = shl3WcMac61Bv r0.a0 r0.a1 r0.a2 := by
  let a0 := r0.a0; let a1 := r0.a1; let a2 := r0.a2; let a3 := r0.a3
  let a4 := r0.a4; let a5 := r0.a5; let a6 := r0.a6; let a7 := r0.a7
  let k8   : BitVec 64 := a0 <<< 3
  let hi   : BitVec 64 := BitVec.ofNat 64 ((k8.toNat * a2.toNat) >>> 64)
  let lo   : BitVec 64 := k8 * a2
  let l3   : BitVec 64 := lo >>> 3
  let s0   : BitVec 64 := l3 + hi
  let sv   : BitVec 64 := s0 + a1
  let q0   : BitVec 64 := sv >>> 61
  let q1   : BitVec 64 := q0 + sv
  let q2   : BitVec 64 := q1 + (1#12).signExtend 64
  let qv   : BitVec 64 := q2 >>> 61
  let rv   : BitVec 64 := sv + qv
  let r8   : BitVec 64 := rv <<< 3
  let st0  : Reg8C := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let st1  : Reg8C := ⟨k8, a1, a2, a3, a4, a5, a6, a7⟩
  let st2  : Reg8C := ⟨k8, a1, a2, hi, a4, a5, a6, a7⟩
  let st3  : Reg8C := ⟨lo, a1, a2, hi, a4, a5, a6, a7⟩
  let st4  : Reg8C := ⟨l3, a1, a2, hi, a4, a5, a6, a7⟩
  let st5  : Reg8C := ⟨s0, a1, a2, hi, a4, a5, a6, a7⟩
  let st6  : Reg8C := ⟨sv, a1, a2, hi, a4, a5, a6, a7⟩
  let st7  : Reg8C := ⟨sv, q0, a2, hi, a4, a5, a6, a7⟩
  let st8  : Reg8C := ⟨sv, q1, a2, hi, a4, a5, a6, a7⟩
  let st9  : Reg8C := ⟨sv, q2, a2, hi, a4, a5, a6, a7⟩
  let st10 : Reg8C := ⟨sv, qv, a2, hi, a4, a5, a6, a7⟩
  let st11 : Reg8C := ⟨rv, qv, a2, hi, a4, a5, a6, a7⟩
  let st12 : Reg8C := ⟨r8, qv, a2, hi, a4, a5, a6, a7⟩
  let st13 : Reg8C := ⟨r8 >>> 3, qv, a2, hi, a4, a5, a6, a7⟩
  refine ⟨st13, ?_, rfl⟩
  exact runReg8C_cons (stepReg8C_of_decode dec_mac00 (rfl : stepDecC _ st0 = some st1)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac01 (rfl : stepDecC _ st1 = some st2)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac02 (rfl : stepDecC _ st2 = some st3)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac03 (rfl : stepDecC _ st3 = some st4)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac04 (rfl : stepDecC _ st4 = some st5)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac05 (rfl : stepDecC _ st5 = some st6)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac06 (rfl : stepDecC _ st6 = some st7)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac07 (rfl : stepDecC _ st7 = some st8)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac08 (rfl : stepDecC _ st8 = some st9)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac09 (rfl : stepDecC _ st9 = some st10)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac05 (rfl : stepDecC _ st10 = some st11)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac00 (rfl : stepDecC _ st11 = some st12)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac03 (rfl : stepDecC _ st12 = some st13)) rfl

theorem opt_wc_mac_block_valid_frame (regs : BitVec 5 → BitVec 64) (k1 k2 msg : Fin P61)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hA0 : regs 10#5 = BitVec.ofNat 64 k1.val)
    (hA1 : regs 11#5 = BitVec.ofNat 64 k2.val)
    (hA2 : regs 12#5 = BitVec.ofNat 64 msg.val) :
    let init := mkRv64CallState opt_wc_mac_block_words regs
    let st' := execRv64Func 18 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    UartAndPrivCsrPreserved init st' := by
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  rcases runReg8C_opt_wc_mac_block r0 with ⟨r', hRun, hA0'⟩
  rcases runReg8C_refines opt_wc_mac_block_body r0 r' regs (reg8C_agrees_init regs) hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execRv64Func_body_retC opt_wc_mac_block_body 4 regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel : opt_wc_mac_block_body.length + 1 + 4 = 18 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [opt_wc_mac_block_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2.1, ?_, hEx.2.2.2.2.2⟩
  · change regGetC (execRv64Func 18 _).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]; change r'.a0 = _
    rw [hA0']; change shl3WcMac61Bv (regs 10#5) (regs 11#5) (regs 12#5) = _
    rw [hA0, hA1, hA2]
    have hk1N : (BitVec.ofNat 64 k1.val).toNat = k1.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans k1.isLt p61_lt_2p64C)]
    have hk2N : (BitVec.ofNat 64 k2.val).toNat = k2.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans k2.isLt p61_lt_2p64C)]
    have hmN  : (BitVec.ofNat 64 msg.val).toNat = msg.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans msg.isLt p61_lt_2p64C)]
    have hk1lt : (BitVec.ofNat 64 k1.val).toNat < P61 := by rw [hk1N]; exact k1.isLt
    have hk2lt : (BitVec.ofNat 64 k2.val).toNat < P61 := by rw [hk2N]; exact k2.isLt
    have hmlt  : (BitVec.ofNat 64 msg.val).toNat < P61 := by rw [hmN]; exact msg.isLt
    rw [shl3WcMac61Bv_exact _ _ _ hk1lt hk2lt hmlt]
    have f1 : (⟨(BitVec.ofNat 64 k1.val).toNat, hk1lt⟩ : Fin P61) = k1 := Fin.ext hk1N
    have f2 : (⟨(BitVec.ofNat 64 k2.val).toNat, hk2lt⟩ : Fin P61) = k2 := Fin.ext hk2N
    have f3 : (⟨(BitVec.ofNat 64 msg.val).toNat, hmlt⟩ : Fin P61) = msg := Fin.ext hmN
    rw [f1, f2, f3]
  · intro r hr
    change regGetC (execRv64Func 18 _).regs r = regGetC regs r
    rw [hEx.2.2.2.1]; exact hFr r (calleeSaved_not_aregC r hr)

/-- **Universal Equivalence 1 (`opt_wc_mac_block_abi_equiv`):**
    The 14-insn `opt_wc_mac_block_words` is C-ABI frame-preserving equivalent to live
    `rustc 1.100.0` `rv64_wc_mac_block_words` (48 insns, **-70.8%**) for ALL `k1, k2, msg : Fin P61`. -/
theorem opt_wc_mac_block_abi_equiv :
    LeafFuncEquiv rv64_wc_mac_block_words opt_wc_mac_block_words 48 18 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧
        (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61 ∧ (regs 12#5).toNat < P61) := by
  intro regs ⟨hRa, hk1, hk2, hmsg⟩
  let fk1 : Fin P61 := ⟨(regs 10#5).toNat, hk1⟩
  let fk2 : Fin P61 := ⟨(regs 11#5).toNat, hk2⟩
  let fmsg : Fin P61 := ⟨(regs 12#5).toNat, hmsg⟩
  have hA0 : regs 10#5 = BitVec.ofNat 64 fk1.val := bv64_eq_ofNat_toNat (regs 10#5)
  have hA1 : regs 11#5 = BitVec.ofNat 64 fk2.val := bv64_eq_ofNat_toNat (regs 11#5)
  have hA2 : regs 12#5 = BitVec.ofNat 64 fmsg.val := bv64_eq_ofNat_toNat (regs 12#5)
  have hA := rustc_wc_mac_block_valid_frame regs (regs 10#5) (regs 11#5) (regs 12#5) hRa rfl rfl rfl
  have hB := opt_wc_mac_block_valid_frame regs fk1 fk2 fmsg hRa hA0 hA1 hA2
  have hEqA : execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words regs) =
      execRv64Func 48 (mkRv64CallState rv64_wc_mac_block_words regs) :=
    execCryptoFunc_eq_execRv64FuncC 48 _
  dsimp only at hA hB ⊢
  rw [← hEqA]
  have hTagA : readReg3 (execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words regs)) 10#5 =
      BitVec.ofNat 64 (wcMac61 fk1 fk2 fmsg).val := by
    have h1 := hA.2.2.2.1
    have g1 : (⟨(regs 10#5).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = fk1 := Fin.ext (Nat.mod_eq_of_lt hk1)
    have g2 : (⟨(regs 11#5).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = fk2 := Fin.ext (Nat.mod_eq_of_lt hk2)
    have g3 : (⟨(regs 12#5).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = fmsg := Fin.ext (Nat.mod_eq_of_lt hmsg)
    rwa [g1, g2, g3] at h1
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hTagA.trans hB.2.2.2.1.symm,
         fun r hr => ⟨hA.2.2.2.2.2 r (calleeSaved_not_argRange r hr), hB.2.2.2.2.2.1 r hr⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

private theorem checkBlockCt_appendC {{ws1 ws2 : List (BitVec 32)}} {{m0 m1 m2 : TaintMask}}
    (hAlu : ws1.all isStraightLineCtAlu = true)
    (h1 : checkBlockCt ws1 m0 = some m1) (h2 : checkBlockCt ws2 m1 = some m2) :
    checkBlockCt (ws1 ++ ws2) m0 = some m2 := by
  induction ws1 generalizing m0 with
  | nil => cases h1; exact h2
  | cons w rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAlu
    have hsw : isStraightLineCtStep w = true := by simp [isStraightLineCtStep, hAlu.1]
    cases rest with
    | nil =>
      cases ws2 with
      | nil => cases h2; exact h1
      | cons w2 ws2' =>
        simp only [List.cons_append, List.nil_append, checkBlockCt, hsw, ↓reduceIte]
        unfold checkBlockCt at h1
        rw [h1]; exact h2
    | cons r1 rs =>
      simp only [List.cons_append, checkBlockCt, hsw, ↓reduceIte] at h1 ⊢
      cases hw : checkInstrCt m0 w with
      | none => simp [hw] at h1
      | some m' =>
        simp only [hw] at h1
        exact ih hAlu.2 h1

private theorem opt_wc_mac_block_body_alu :
    opt_wc_mac_block_body.all isStraightLineCtAlu = true := by
  have h1 : (opt_wc_mac_block_body.take 7).all isStraightLineCtAlu = true := by decide
  have h2 : (opt_wc_mac_block_body.drop 7).all isStraightLineCtAlu = true := by decide
  have hsp : opt_wc_mac_block_body = opt_wc_mac_block_body.take 7 ++ opt_wc_mac_block_body.drop 7 := rfl
  rw [hsp, List.all_append, h1, h2]; rfl

private theorem opt_wc_mac_block_words_ct :
    checkBlockCt (opt_wc_mac_block_body ++ [0x00008067#32]) (taintMaskOf [10#5, 11#5, 12#5]) =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5]) := by
  have hAlu1 : (opt_wc_mac_block_body.take 7).all isStraightLineCtAlu = true := by decide
  have h1 : checkBlockCt (opt_wc_mac_block_body.take 7) (taintMaskOf [10#5, 11#5, 12#5]) =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5]) := by decide
  have h2 : checkBlockCt (opt_wc_mac_block_body.drop 7 ++ [0x00008067#32])
      (taintMaskOf [10#5, 11#5, 12#5, 13#5]) =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5]) := by decide
  have hsp : opt_wc_mac_block_body ++ [0x00008067#32] =
      opt_wc_mac_block_body.take 7 ++ (opt_wc_mac_block_body.drop 7 ++ [0x00008067#32]) := rfl
  rw [hsp]; exact checkBlockCt_appendC hAlu1 h1 h2

private theorem opt_wc_mac_block_ct_ok :
    checkBlockCtOk opt_wc_mac_block_words (taintMaskOf [10#5, 11#5, 12#5]) = true := by
  unfold checkBlockCtOk
  rw [opt_wc_mac_block_words_eq, opt_wc_mac_block_words_ct]; rfl

theorem opt_wc_mac_block_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_wc_mac_block_words opt_wc_mac_block_words 48 18 10#5
      (taintMaskOf [10#5, 11#5, 12#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧
        (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61 ∧ (regs 12#5).toNat < P61) ∧
    opt_wc_mac_block_words.length = 14 ∧
    rv64_wc_mac_block_words.length = 48 ∧
    opt_wc_mac_block_words.length < rv64_wc_mac_block_words.length := by
  refine ⟨⟨opt_wc_mac_block_abi_equiv, opt_wc_mac_block_ct_ok, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_wc_mac_block_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound opt_wc_mac_block_body 0x00008067#32 0#5 1#5 0#12
    (taintMaskOf [10#5, 11#5, 12#5]) (taintMaskOf [10#5, 11#5, 12#5, 13#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    opt_wc_mac_block_body_alu (by decide) opt_wc_mac_block_words_ct).1

/-! ### Target 2: `p61_mul`: `17 → 9` insns with `ret` (`16 → 8` ALU, canonical by `p61_prime`) -/

def ref_p61_mul_words : List (BitVec 32) :=
  p61MulRoutine ++ [0x00008067#32]

def opt_p61_mul_words : List (BitVec 32) := [
{w_mul}
]

def opt_p61_mul_body : List (BitVec 32) := [
{w_mul_body}
]

private theorem opt_p61_mul_words_eq :
    opt_p61_mul_words = opt_p61_mul_body ++ [0x00008067#32] := rfl

private theorem dec_mul01 : decodeStage3 0x02B53633#32 = .mulhu 12#5 10#5 11#5 := by decide
private theorem dec_mul02 : decodeStage3 0x02B50533#32 = .mul 10#5 10#5 11#5 := by decide
private theorem dec_mul03 : decodeStage3 0x00361613#32 = .base (.slli 12#5 12#5 3#6) := by decide
private theorem dec_mul04 : decodeStage3 0x00C50533#32 = .base (.add 10#5 10#5 12#5) := by decide
private theorem dec_mul05 : decodeStage3 0x00C53633#32 = .base (.sltu 12#5 10#5 12#5) := by decide

/-- The arithmetic of `P61Rv64Mac.p61MulRoutine` without its final conditional subtraction. -/
private def p61MulNoSubBv (a b : BitVec 64) : BitVec 64 :=
  let lo := a * b
  let hi := BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)
  let r0 := lo &&& P61_BV
  let r1 := (hi <<< 3) ||| (lo >>> 61)
  let s  := r0 + r1
  (s &&& P61_BV) + (s >>> 61)

/-- Mersenne-61 product decomposition used by `p61MulNoSubBv_exact`. -/
private theorem p61_prod_decompC (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    let P  : Nat := a.toNat * b.toNat
    let lo : BitVec 64 := a * b
    let hi : BitVec 64 := BitVec.ofNat 64 (P >>> 64)
    let r0 : BitVec 64 := lo &&& P61_BV
    let r1 : BitVec 64 := (hi <<< 3) ||| (lo >>> 61)
    P = r1.toNat * 2 ^ 61 + r0.toNat ∧ r0.toNat ≤ 2 ^ 61 - 1 ∧ r1.toNat ≤ 2 ^ 61 - 4 := by
  let P  : Nat := a.toNat * b.toNat
  let lo : BitVec 64 := a * b
  let hi : BitVec 64 := BitVec.ofNat 64 (P >>> 64)
  let r0 : BitVec 64 := lo &&& P61_BV
  let lo3 : BitVec 64 := lo >>> 61
  let r1 : BitVec 64 := (hi <<< 3) ||| lo3
  have hP_le : P ≤ (P61 - 1) * (P61 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hsq : (P61 - 1) * (P61 - 1) = (2 ^ 61 - 4) * 2 ^ 61 + 4 := by decide
  have hP_lt122 : P < 2 ^ 122 := by
    have hconst : (P61 - 1) * (P61 - 1) < 2 ^ 122 := by decide
    omega
  have hlo_toNat : lo.toNat = P % 2 ^ 64 := BitVec.toNat_mul a b
  have hhi_lt58 : P / 2 ^ 64 < 2 ^ 58 := by
    have : 2 ^ 122 = 2 ^ 58 * 2 ^ 64 := by decide
    omega
  have hhi_toNat : hi.toNat = P / 2 ^ 64 := by
    show (BitVec.ofNat 64 (P >>> 64)).toNat = P / 2 ^ 64
    rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by omega)
  have hlo3_toNat : lo3.toNat = lo.toNat / 2 ^ 61 := by
    show (lo >>> 61).toNat = lo.toNat / 2 ^ 61
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlo3_lt8 : lo3.toNat < 8 := by have := lo.isLt; omega
  have hr0_toNat : r0.toNat = lo.toNat % 2 ^ 61 := bv64_and_P61_toNatC lo
  have hr1_toNat : r1.toNat = hi.toNat * 8 + lo3.toNat :=
    bv64_or_shift3_toNatC hi lo3 (by omega) hlo3_lt8
  have hP_decomp : P = r1.toNat * 2 ^ 61 + r0.toNat := by
    have hdiv64 : P = (P / 2 ^ 64) * 2 ^ 64 + P % 2 ^ 64 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod P (2 ^ 64)).symm
    have hdiv61 : lo.toNat = (lo.toNat / 2 ^ 61) * 2 ^ 61 + lo.toNat % 2 ^ 61 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod lo.toNat (2 ^ 61)).symm
    have h64 : (2 : Nat) ^ 64 = 8 * 2 ^ 61 := by decide
    rw [hr1_toNat, hr0_toNat, hhi_toNat, hlo3_toNat, Nat.add_mul, Nat.mul_assoc, ← h64,
        Nat.add_assoc, ← hdiv61, hlo_toNat, ← hdiv64]
  have hr0_le : r0.toNat ≤ 2 ^ 61 - 1 := by have : lo.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide); omega
  have hr1_le : r1.toNat ≤ 2 ^ 61 - 4 := by omega
  exact ⟨hP_decomp, hr0_le, hr1_le⟩

/-- Because `P61 = 2^61 - 1` is prime (`PhysProofISA.ItsCrypto.p61_prime`), for all canonical field
    elements `a, b < P61` the double-folded sum `t = (s & P61) + (s >>> 61)` is never `P61`: `t = P61`
    would force `P61 ∣ a * b`, hence `a = 0 ∨ b = 0`, contradicting `t ≠ 0`. So the conditional
    subtraction at the end of `P61Rv64Mac.p61MulRoutine` is redundant. The lemma is used for the
    reference routine (`p61MulBv_exactC`) and for `opt_p61_mul_words` (`shl3P61MulBv_exact`). -/
theorem p61MulNoSubBv_exact (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    p61MulNoSubBv a b = BitVec.ofNat 64 (PhysProofISA.ItsCrypto.fpMul P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).val := by
  unfold p61MulNoSubBv
  let P : Nat := a.toNat * b.toNat
  let lo : BitVec 64 := a * b
  let hi : BitVec 64 := BitVec.ofNat 64 (P >>> 64)
  let r0 : BitVec 64 := lo &&& P61_BV
  let r1 : BitVec 64 := (hi <<< 3) ||| (lo >>> 61)
  let s : BitVec 64 := r0 + r1
  let t : BitVec 64 := (s &&& P61_BV) + (s >>> 61)
  change t = BitVec.ofNat 64 (P % P61)
  have hpd := p61_prod_decompC a b ha hb
  have hP_decomp : P = r1.toNat * 2 ^ 61 + r0.toNat := hpd.1
  have hr0_le : r0.toNat ≤ 2 ^ 61 - 1 := hpd.2.1
  have hr1_le : r1.toNat ≤ 2 ^ 61 - 4 := hpd.2.2
  have hs_toNat : s.toNat = r0.toNat + r1.toNat := by
    show (r0 + r1).toNat = _
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hr0_le hr1_le) (by decide))]
  have hs_le : s.toNat ≤ 2 ^ 62 - 3 := by
    rw [hs_toNat]; exact Nat.le_trans (Nat.add_le_add hr0_le hr1_le) (by decide)
  have hmod_lt : s.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
  have hdiv_le : s.toNat / 2 ^ 61 ≤ 1 :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt hs_le (by decide)))
  have ht_toNat : t.toNat = s.toNat % 2 ^ 61 + s.toNat / 2 ^ 61 := by
    show ((s &&& P61_BV) + (s >>> 61)).toNat = _
    rw [BitVec.toNat_add, bv64_and_P61_toNatC, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_sub_one_of_lt hmod_lt) hdiv_le) (by decide))
  have ht_le_P61 : t.toNat ≤ P61 := by
    by_cases hlt : s.toNat < 2 ^ 61
    · rw [ht_toNat, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.add_zero]
      exact Nat.le_sub_one_of_lt hlt
    · have hge : 2 ^ 61 ≤ s.toNat := Nat.le_of_not_lt hlt
      have hdiv1 : s.toNat / 2 ^ 61 = 1 :=
        Nat.le_antisymm hdiv_le ((Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.one_mul]; exact hge))
      have hsub_lt : s.toNat - 2 ^ 61 < 2 ^ 61 :=
        Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_le_of_lt hs_le (by decide))
      have hmod1 : s.toNat % 2 ^ 61 = s.toNat - 2 ^ 61 := by
        have h1 : s.toNat = (s.toNat - 2 ^ 61) + 2 ^ 61 := (Nat.sub_add_cancel hge).symm
        conv => lhs; rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      have hsub_le : s.toNat - 2 ^ 61 ≤ 2 ^ 61 - 3 :=
        Nat.sub_le_of_le_add (Nat.le_trans hs_le (by decide))
      rw [ht_toNat, hdiv1, hmod1]
      exact Nat.le_trans (Nat.add_le_add_right hsub_le 1) (by decide)
  have hP_eq : P = t.toNat + P61 * (r1.toNat + s.toNat / 2 ^ 61) := by
    have h261 : 2 ^ 61 = P61 + 1 := rfl
    have hs_decomp : s.toNat = (s.toNat / 2 ^ 61) * 2 ^ 61 + s.toNat % 2 ^ 61 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod s.toNat (2 ^ 61)).symm
    have h1 : r1.toNat * 2 ^ 61 = r1.toNat * P61 + r1.toNat := by rw [h261, Nat.mul_add, Nat.mul_one]
    have h2 : (s.toNat / 2 ^ 61) * 2 ^ 61 = (s.toNat / 2 ^ 61) * P61 + s.toNat / 2 ^ 61 := by
      rw [h261, Nat.mul_add, Nat.mul_one]
    calc P = r1.toNat * 2 ^ 61 + r0.toNat := hP_decomp
      _ = r1.toNat * P61 + (r0.toNat + r1.toNat) := by rw [h1, Nat.add_assoc, Nat.add_comm r1.toNat r0.toNat]
      _ = r1.toNat * P61 + s.toNat := by rw [hs_toNat]
      _ = r1.toNat * P61 + ((s.toNat / 2 ^ 61) * P61 + s.toNat / 2 ^ 61 + s.toNat % 2 ^ 61) := by
            conv => lhs; rw [hs_decomp, h2]
      _ = (s.toNat % 2 ^ 61 + s.toNat / 2 ^ 61) + (r1.toNat * P61 + (s.toNat / 2 ^ 61) * P61) := by
            rw [Nat.add_assoc ((s.toNat / 2 ^ 61) * P61), ← Nat.add_assoc (r1.toNat * P61),
                Nat.add_comm (r1.toNat * P61 + (s.toNat / 2 ^ 61) * P61), Nat.add_comm (s.toNat / 2 ^ 61) (s.toNat % 2 ^ 61)]
      _ = t.toNat + P61 * (r1.toNat + s.toNat / 2 ^ 61) := by
            rw [← ht_toNat, ← Nat.add_mul, Nat.mul_comm _ P61]
  have hP_mod : P % P61 = t.toNat % P61 := by
    rw [hP_eq, Nat.add_mul_mod_self_left]
  -- Primality eliminates the `t.toNat = P61` corner case!
  have ht_ne_P61 : t.toNat ≠ P61 := by
    intro hEq
    have hZero : (a.toNat * b.toNat) % P61 = 0 := by
      change P % P61 = 0; rw [hP_mod, hEq, Nat.mod_self]
    have hPpos : 0 < P := by
      rw [hP_eq, hEq]; exact Nat.lt_of_lt_of_le (by decide : 0 < P61) (Nat.le_add_right _ _)
    rcases (PhysProofISA.ItsCrypto.mul_mod_prime_eq_zero_iff PhysProofISA.ItsCrypto.p61_prime a.toNat b.toNat).mp hZero with ha0 | hb0
    · rw [Nat.mod_eq_of_lt ha] at ha0
      have hP0 : P = 0 := by show a.toNat * b.toNat = 0; rw [ha0, Nat.zero_mul]
      exact Nat.ne_of_gt hPpos hP0
    · rw [Nat.mod_eq_of_lt hb] at hb0
      have hP0 : P = 0 := by show a.toNat * b.toNat = 0; rw [hb0, Nat.mul_zero]
      exact Nat.ne_of_gt hPpos hP0
  have ht_lt : t.toNat < P61 := Nat.lt_of_le_of_ne ht_le_P61 ht_ne_P61
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, hP_mod, Nat.mod_eq_of_lt ht_lt, Nat.mod_eq_of_lt (Nat.lt_trans ht_lt p61_lt_2p64C)]

/-- Dataflow of `opt_p61_mul_words`. The product of `8 * a` and `b` has high word `a * b / 2^61`, and
    in the sum of the low word and `8 * hi` the carry out of bit 63 is the end-around carry of the
    addition modulo `2^61 - 1`. -/
private def shl3P61MulBv (a b : BitVec 64) : BitVec 64 :=
  let hi := BitVec.ofNat 64 (((a <<< 3).toNat * b.toNat) >>> 64)
  let lo := (a <<< 3) * b
  let h3 := hi <<< 3
  let s  := lo + h3
  let c  : BitVec 64 := if BitVec.ult s h3 then 1#64 else 0#64
  (s >>> 3) + c

private theorem shl3P61MulBv_toNat (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    (shl3P61MulBv a b).toNat =
      (let s := a.toNat * b.toNat % 2 ^ 61 + a.toNat * b.toNat / 2 ^ 61; s % 2 ^ 61 + s / 2 ^ 61) := by
  obtain ⟨hhi, hlo, hPle⟩ := p61_shl3_prodC a b ha hb
  simp only [shl3P61MulBv]
  generalize a.toNat * b.toNat = P at *
  generalize BitVec.ofNat 64 (((a <<< 3).toNat * b.toNat) >>> 64) = hi at *
  generalize (a <<< 3) * b = lo at *
  have hh3 : (hi <<< 3).toNat = 8 * (P / 2 ^ 61) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hhi]; omega
  generalize hi <<< 3 = h3 at *
  have hs : (lo + h3).toNat = (8 * (P % 2 ^ 61) + 8 * (P / 2 ^ 61)) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hlo, hh3]
  generalize lo + h3 = s at *
  have hc : (if BitVec.ult s h3 then 1#64 else 0#64 : BitVec 64).toNat = if s.toNat < h3.toNat then 1 else 0 := by
    simp only [BitVec.ult, decide_eq_true_eq]; split <;> rfl
  have hu : P % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
  have hv : P / 2 ^ 61 < 2 ^ 61 := by omega
  have h8 : ∀ t : Nat, 8 * t % 2 ^ 64 = 8 * (t % 2 ^ 61) := fun t => Nat.mul_mod_mul_left 8 t (2 ^ 61)
  rw [BitVec.toNat_add, hc, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs, hh3, ← Nat.mul_add, h8]
  clear hhi hlo hPle hh3 hs hc h8
  generalize P % 2 ^ 61 = u at *
  generalize P / 2 ^ 61 = v at *
  rcases Nat.lt_or_ge (u + v) (2 ^ 61) with h | h
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : u + v - 2 ^ 61 < 2 ^ 61), ite_eq_left (by omega)]; omega

private theorem p61MulNoSubBv_toNat (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    (p61MulNoSubBv a b).toNat =
      (let s := a.toNat * b.toNat % 2 ^ 61 + a.toNat * b.toNat / 2 ^ 61; s % 2 ^ 61 + s / 2 ^ 61) := by
  have hpd := p61_prod_decompC a b ha hb
  dsimp only at hpd
  simp only [p61MulNoSubBv]
  generalize a.toNat * b.toNat = P at *
  generalize (a * b) &&& P61_BV = r0 at *
  generalize (BitVec.ofNat 64 (P >>> 64)) <<< 3 ||| (a * b) >>> 61 = r1 at *
  have hs : (r0 + r1).toNat = r0.toNat + r1.toNat := by rw [BitVec.toNat_add]; omega
  have h0 : r0.toNat = P % 2 ^ 61 := by omega
  have h1 : r1.toNat = P / 2 ^ 61 := by omega
  rw [BitVec.toNat_add, bv64_and_P61_toNatC, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs, h0, h1]
  omega

/-- For all `a, b < P61`, `shl3P61MulBv` is the canonical product in the field with `2^61 - 1`
    elements. It equals the double fold of `p61MulNoSubBv`, so primality of `P61` again rules out the
    non-canonical result `P61`. -/
theorem shl3P61MulBv_exact (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    shl3P61MulBv a b = BitVec.ofNat 64 (PhysProofISA.ItsCrypto.fpMul P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).val := by
  rw [← p61MulNoSubBv_exact a b ha hb]
  exact BitVec.eq_of_toNat_eq ((shl3P61MulBv_toNat a b ha hb).trans (p61MulNoSubBv_toNat a b ha hb).symm)

private theorem runReg8C_opt_p61_mul (r0 : Reg8C) :
    ∃ r', runReg8C opt_p61_mul_body r0 = some r' ∧ r'.a0 = shl3P61MulBv r0.a0 r0.a1 := by
  let a0 := r0.a0; let a1 := r0.a1; let a2 := r0.a2; let a3 := r0.a3
  let a4 := r0.a4; let a5 := r0.a5; let a6 := r0.a6; let a7 := r0.a7
  let a8   : BitVec 64 := a0 <<< 3
  let hi   : BitVec 64 := BitVec.ofNat 64 ((a8.toNat * a1.toNat) >>> 64)
  let lo   : BitVec 64 := a8 * a1
  let h3   : BitVec 64 := hi <<< 3
  let sv   : BitVec 64 := lo + h3
  let cv   : BitVec 64 := if BitVec.ult sv h3 then 1#64 else 0#64
  let s3   : BitVec 64 := sv >>> 3
  let st0  : Reg8C := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let st1  : Reg8C := ⟨a8, a1, a2, a3, a4, a5, a6, a7⟩
  let st2  : Reg8C := ⟨a8, a1, hi, a3, a4, a5, a6, a7⟩
  let st3  : Reg8C := ⟨lo, a1, hi, a3, a4, a5, a6, a7⟩
  let st4  : Reg8C := ⟨lo, a1, h3, a3, a4, a5, a6, a7⟩
  let st5  : Reg8C := ⟨sv, a1, h3, a3, a4, a5, a6, a7⟩
  let st6  : Reg8C := ⟨sv, a1, cv, a3, a4, a5, a6, a7⟩
  let st7  : Reg8C := ⟨s3, a1, cv, a3, a4, a5, a6, a7⟩
  let st8  : Reg8C := ⟨s3 + cv, a1, cv, a3, a4, a5, a6, a7⟩
  refine ⟨st8, ?_, rfl⟩
  exact runReg8C_cons (stepReg8C_of_decode dec_mac00 (rfl : stepDecC _ st0 = some st1)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mul01 (rfl : stepDecC _ st1 = some st2)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mul02 (rfl : stepDecC _ st2 = some st3)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mul03 (rfl : stepDecC _ st3 = some st4)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mul04 (rfl : stepDecC _ st4 = some st5)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mul05 (rfl : stepDecC _ st5 = some st6)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac03 (rfl : stepDecC _ st6 = some st7)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mul04 (rfl : stepDecC _ st7 = some st8)) rfl

theorem opt_p61_mul_body_valid_frame (st : Stage3State) (a b : BitVec 64)
    (ha : a.toNat < P61) (hb : b.toNat < P61)
    (hReady : MModeRomExecReady st opt_p61_mul_body)
    (hA0 : readReg3 st 10#5 = a) (hA1 : readReg3 st 11#5 = b) :
    let st' := runStage3 opt_p61_mul_body.length st
    st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = BitVec.ofNat 64 (PhysProofISA.ItsCrypto.fpMul P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).val ∧
    st'.mem = st.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 st r) ∧
    UartAndPrivCsrPreserved st st' := by
  let r0 : Reg8C := ⟨st.regs 10#5, st.regs 11#5, st.regs 12#5, st.regs 13#5, st.regs 14#5, st.regs 15#5, st.regs 16#5, st.regs 17#5⟩
  rcases runReg8C_opt_p61_mul r0 with ⟨r', hRun, hA0'⟩
  rcases runReg8C_refines opt_p61_mul_body r0 r' st.regs (reg8C_agrees_init st.regs) hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := runStage3_aluC opt_p61_mul_body st regs' hReady hAlu
  rcases hReady with ⟨hP, hH, hT, _, _, _, _⟩
  dsimp only; rw [hEx]
  refine ⟨hT, hH, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · change regGetC regs' 10#5 = _; rw [← hAg' 10#5 (by decide)]; change r'.a0 = _
    rw [hA0']; change shl3P61MulBv (readReg3 st 10#5) (readReg3 st 11#5) = _
    rw [hA0, hA1]; exact shl3P61MulBv_exact a b ha hb
  · intro r hr; change regGetC regs' r = regGetC st.regs r; exact hFr r (calleeSaved_not_aregC r hr)

private theorem calleeSaved_not_p61_scratchC (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 10#5 ∧ r ≠ 28#5 := by
  revert r hr; decide

private theorem regGetC_regSetC_eq (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64)
    (hrd : rd ≠ 0#5) : regGetC (regSetC regs rd v) rd = v := by
  unfold regGetC regSetC; simp [beq_false_of_ne hrd]

private theorem regGetC_regSetC_ne (regs : BitVec 5 → BitVec 64) (rd r : BitVec 5) (v : BitVec 64)
    (hne : r ≠ rd) : regGetC (regSetC regs rd v) r = regGetC regs r := by
  unfold regGetC regSetC
  by_cases h0 : rd == 0#5
  · simp [h0]
  · simp [h0, beq_false_of_ne hne]

private theorem runAluC_cons_of_step {{w : BitVec 32}} {{ws : List (BitVec 32)}}
    {{regs regs1 regs2 : BitVec 5 → BitVec 64}}
    (h1 : stepAluC w regs = some regs1) (h2 : runAluC ws regs1 = some regs2) :
    runAluC (w :: ws) regs = some regs2 := by
  simp only [runAluC, h1]; exact h2

private theorem runAluC_p61MulRoutine (regs : BitVec 5 → BitVec 64) :
    ∃ regs', runAluC p61MulRoutine regs = some regs' ∧
      regGetC regs' 10#5 = p61MulBv (regGetC regs 10#5) (regGetC regs 11#5) ∧
      ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 28#5 →
        regGetC regs' r = regGetC regs r := by
  have d0  : decodeStage3 (encAddi  REG_T3 REG_X0 (-1#12)) = .base (.addi REG_T3 REG_X0 (-1#12)) := by decide
  have d1  : decodeStage3 (encSrli  REG_T3 REG_T3 3#6)     = .base (.srli REG_T3 REG_T3 3#6)     := by decide
  have d2  : decodeStage3 (encMul   REG_T0 REG_A0 REG_A1)  = .mul REG_T0 REG_A0 REG_A1           := by decide
  have d3  : decodeStage3 (encMulhu REG_T1 REG_A0 REG_A1)  = .mulhu REG_T1 REG_A0 REG_A1         := by decide
  have d4  : decodeStage3 (encAnd   REG_T2 REG_T0 REG_T3)  = .base (.and REG_T2 REG_T0 REG_T3)   := by decide
  have d5  : decodeStage3 (encSrli  REG_T0 REG_T0 61#6)    = .base (.srli REG_T0 REG_T0 61#6)    := by decide
  have d6  : decodeStage3 (encSlli  REG_T1 REG_T1 3#6)     = .base (.slli REG_T1 REG_T1 3#6)     := by decide
  have d7  : decodeStage3 (encOr    REG_T1 REG_T1 REG_T0)  = .base (.or REG_T1 REG_T1 REG_T0)    := by decide
  have d8  : decodeStage3 (encAdd   REG_T0 REG_T2 REG_T1)  = .base (.add REG_T0 REG_T2 REG_T1)   := by decide
  have d9  : decodeStage3 (encAnd   REG_T1 REG_T0 REG_T3)  = .base (.and REG_T1 REG_T0 REG_T3)   := by decide
  have d10 : decodeStage3 (encAdd   REG_A0 REG_T1 REG_T0)  = .base (.add REG_A0 REG_T1 REG_T0)   := by decide
  have d11 : decodeStage3 (encSltu  REG_T0 REG_A0 REG_T3)  = .base (.sltu REG_T0 REG_A0 REG_T3)  := by decide
  have d12 : decodeStage3 (encAddi  REG_T0 REG_T0 (-1#12)) = .base (.addi REG_T0 REG_T0 (-1#12)) := by decide
  have d13 : decodeStage3 (encAnd   REG_T0 REG_T0 REG_T3)  = .base (.and REG_T0 REG_T0 REG_T3)   := by decide
  have d14 : decodeStage3 (encSub   REG_A0 REG_A0 REG_T0)  = .base (.sub REG_A0 REG_A0 REG_T0)   := by decide
  let a    : BitVec 64 := regGetC regs REG_A0
  let b    : BitVec 64 := regGetC regs REG_A1
  let all1 : BitVec 64 := (-1#12).signExtend 64
  let p61  : BitVec 64 := all1 >>> 3
  let lo   : BitVec 64 := a * b
  let hi   : BitVec 64 := BitVec.ofNat 64 ((a.toNat * b.toNat) >>> 64)
  let r0   : BitVec 64 := lo &&& p61
  let lo3  : BitVec 64 := lo >>> 61
  let hi3  : BitVec 64 := hi <<< 3
  let r1   : BitVec 64 := hi3 ||| lo3
  let s    : BitVec 64 := r0 + r1
  let s0   : BitVec 64 := s &&& p61
  let s1   : BitVec 64 := s >>> 61
  let t    : BitVec 64 := s0 + s1
  let lt   : BitVec 64 := if BitVec.ult t p61 then 1#64 else 0#64
  let m0   : BitVec 64 := lt + all1
  let m    : BitVec 64 := m0 &&& p61
  let res  : BitVec 64 := t - m
  let st1  := regSetC regs REG_T3 all1
  let st2  := regSetC st1  REG_T3 p61
  let st3  := regSetC st2  REG_T0 lo
  let st4  := regSetC st3  REG_T1 hi
  let st5  := regSetC st4  REG_T2 r0
  let st6  := regSetC st5  REG_T0 lo3
  let st7  := regSetC st6  REG_T1 hi3
  let st8  := regSetC st7  REG_T1 r1
  let st9  := regSetC st8  REG_T0 s
  let st10 := regSetC st9  REG_T1 s0
  let st11 := regSetC st10 REG_T0 s1
  let st12 := regSetC st11 REG_A0 t
  let st13 := regSetC st12 REG_T0 lt
  let st14 := regSetC st13 REG_T0 m0
  let st15 := regSetC st14 REG_T0 m
  let st16 := regSetC st15 REG_A0 res
  have ht3_1  : regGetC st1  REG_T3 = all1 := regGetC_regSetC_eq _ _ _ (by decide)
  have ht3_2  : regGetC st2  REG_T3 = p61  := regGetC_regSetC_eq _ _ _ (by decide)
  have ha0_2  : regGetC st2  REG_A0 = a    := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), regGetC_regSetC_ne _ _ _ _ (by decide)]
  have ha1_2  : regGetC st2  REG_A1 = b    := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), regGetC_regSetC_ne _ _ _ _ (by decide)]
  have ht0_3  : regGetC st3  REG_T0 = lo   := regGetC_regSetC_eq _ _ _ (by decide)
  have ha0_3  : regGetC st3  REG_A0 = a    := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ha0_2]
  have ha1_3  : regGetC st3  REG_A1 = b    := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ha1_2]
  have ht3_3  : regGetC st3  REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_2]
  have ht1_4  : regGetC st4  REG_T1 = hi   := regGetC_regSetC_eq _ _ _ (by decide)
  have ht0_4  : regGetC st4  REG_T0 = lo   := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht0_3]
  have ht3_4  : regGetC st4  REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_3]
  have ht2_5  : regGetC st5  REG_T2 = r0   := regGetC_regSetC_eq _ _ _ (by decide)
  have ht0_5  : regGetC st5  REG_T0 = lo   := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht0_4]
  have ht1_5  : regGetC st5  REG_T1 = hi   := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht1_4]
  have ht3_5  : regGetC st5  REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_4]
  have ht0_6  : regGetC st6  REG_T0 = lo3  := regGetC_regSetC_eq _ _ _ (by decide)
  have ht1_6  : regGetC st6  REG_T1 = hi   := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht1_5]
  have ht2_6  : regGetC st6  REG_T2 = r0   := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht2_5]
  have ht3_6  : regGetC st6  REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_5]
  have ht1_7  : regGetC st7  REG_T1 = hi3  := regGetC_regSetC_eq _ _ _ (by decide)
  have ht0_7  : regGetC st7  REG_T0 = lo3  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht0_6]
  have ht2_7  : regGetC st7  REG_T2 = r0   := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht2_6]
  have ht3_7  : regGetC st7  REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_6]
  have ht1_8  : regGetC st8  REG_T1 = r1   := regGetC_regSetC_eq _ _ _ (by decide)
  have ht2_8  : regGetC st8  REG_T2 = r0   := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht2_7]
  have ht3_8  : regGetC st8  REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_7]
  have ht0_9  : regGetC st9  REG_T0 = s    := regGetC_regSetC_eq _ _ _ (by decide)
  have ht3_9  : regGetC st9  REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_8]
  have ht1_10 : regGetC st10 REG_T1 = s0   := regGetC_regSetC_eq _ _ _ (by decide)
  have ht0_10 : regGetC st10 REG_T0 = s    := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht0_9]
  have ht3_10 : regGetC st10 REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_9]
  have ht0_11 : regGetC st11 REG_T0 = s1   := regGetC_regSetC_eq _ _ _ (by decide)
  have ht1_11 : regGetC st11 REG_T1 = s0   := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht1_10]
  have ht3_11 : regGetC st11 REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_10]
  have ha0_12 : regGetC st12 REG_A0 = t    := regGetC_regSetC_eq _ _ _ (by decide)
  have ht3_12 : regGetC st12 REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_11]
  have ht0_13 : regGetC st13 REG_T0 = lt   := regGetC_regSetC_eq _ _ _ (by decide)
  have ha0_13 : regGetC st13 REG_A0 = t    := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ha0_12]
  have ht3_13 : regGetC st13 REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_12]
  have ht0_14 : regGetC st14 REG_T0 = m0   := regGetC_regSetC_eq _ _ _ (by decide)
  have ha0_14 : regGetC st14 REG_A0 = t    := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ha0_13]
  have ht3_14 : regGetC st14 REG_T3 = p61  := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ht3_13]
  have ht0_15 : regGetC st15 REG_T0 = m    := regGetC_regSetC_eq _ _ _ (by decide)
  have ha0_15 : regGetC st15 REG_A0 = t    := by rw [regGetC_regSetC_ne _ _ _ _ (by decide), ha0_14]
  have ha0_16 : regGetC st16 REG_A0 = res  := regGetC_regSetC_eq _ _ _ (by decide)
  have hs0  : stepAluC (encAddi  REG_T3 REG_X0 (-1#12)) regs = some st1 := by simp only [stepAluC, d0, show regGetC regs REG_X0 = 0#64 from rfl, BitVec.zero_add]; rfl
  have hs1  : stepAluC (encSrli  REG_T3 REG_T3 3#6)     st1  = some st2 := by simp only [stepAluC, d1, ht3_1]; rfl
  have hs2  : stepAluC (encMul   REG_T0 REG_A0 REG_A1)  st2  = some st3 := by simp only [stepAluC, d2, ha0_2, ha1_2]; rfl
  have hs3  : stepAluC (encMulhu REG_T1 REG_A0 REG_A1)  st3  = some st4 := by simp only [stepAluC, d3, ha0_3, ha1_3]; rfl
  have hs4  : stepAluC (encAnd   REG_T2 REG_T0 REG_T3)  st4  = some st5 := by simp only [stepAluC, d4, ht0_4, ht3_4]; rfl
  have hs5  : stepAluC (encSrli  REG_T0 REG_T0 61#6)    st5  = some st6 := by simp only [stepAluC, d5, ht0_5]; rfl
  have hs6  : stepAluC (encSlli  REG_T1 REG_T1 3#6)     st6  = some st7 := by simp only [stepAluC, d6, ht1_6]; rfl
  have hs7  : stepAluC (encOr    REG_T1 REG_T1 REG_T0)  st7  = some st8 := by simp only [stepAluC, d7, ht1_7, ht0_7]; rfl
  have hs8  : stepAluC (encAdd   REG_T0 REG_T2 REG_T1)  st8  = some st9 := by simp only [stepAluC, d8, ht2_8, ht1_8]; rfl
  have hs9  : stepAluC (encAnd   REG_T1 REG_T0 REG_T3)  st9  = some st10 := by simp only [stepAluC, d9, ht0_9, ht3_9]; rfl
  have hs10 : stepAluC (encSrli  REG_T0 REG_T0 61#6)    st10 = some st11 := by simp only [stepAluC, d5, ht0_10]; rfl
  have hs11 : stepAluC (encAdd   REG_A0 REG_T1 REG_T0)  st11 = some st12 := by simp only [stepAluC, d10, ht1_11, ht0_11]; rfl
  have hs12 : stepAluC (encSltu  REG_T0 REG_A0 REG_T3)  st12 = some st13 := by simp only [stepAluC, d11, ha0_12, ht3_12]; rfl
  have hs13 : stepAluC (encAddi  REG_T0 REG_T0 (-1#12)) st13 = some st14 := by simp only [stepAluC, d12, ht0_13]; rfl
  have hs14 : stepAluC (encAnd   REG_T0 REG_T0 REG_T3)  st14 = some st15 := by simp only [stepAluC, d13, ht0_14, ht3_14]; rfl
  have hs15 : stepAluC (encSub   REG_A0 REG_A0 REG_T0)  st15 = some st16 := by simp only [stepAluC, d14, ha0_15, ht0_15]; rfl
  refine ⟨st16, ?_, ha0_16, ?_⟩
  · unfold p61MulRoutine
    exact runAluC_cons_of_step hs0 <| runAluC_cons_of_step hs1 <| runAluC_cons_of_step hs2 <|
      runAluC_cons_of_step hs3 <| runAluC_cons_of_step hs4 <| runAluC_cons_of_step hs5 <|
      runAluC_cons_of_step hs6 <| runAluC_cons_of_step hs7 <| runAluC_cons_of_step hs8 <|
      runAluC_cons_of_step hs9 <| runAluC_cons_of_step hs10 <| runAluC_cons_of_step hs11 <|
      runAluC_cons_of_step hs12 <| runAluC_cons_of_step hs13 <| runAluC_cons_of_step hs14 <|
      runAluC_cons_of_step hs15 rfl
  · intro r h5 h6 h7 h10 h28
    have ht0 : r ≠ REG_T0 := h5; have ht1 : r ≠ REG_T1 := h6; have ht2 : r ≠ REG_T2 := h7
    have ha0 : r ≠ REG_A0 := h10; have ht3 : r ≠ REG_T3 := h28
    rw [regGetC_regSetC_ne _ _ _ _ ha0, regGetC_regSetC_ne _ _ _ _ ht0, regGetC_regSetC_ne _ _ _ _ ht0,
        regGetC_regSetC_ne _ _ _ _ ht0, regGetC_regSetC_ne _ _ _ _ ha0, regGetC_regSetC_ne _ _ _ _ ht0,
        regGetC_regSetC_ne _ _ _ _ ht1, regGetC_regSetC_ne _ _ _ _ ht0, regGetC_regSetC_ne _ _ _ _ ht1,
        regGetC_regSetC_ne _ _ _ _ ht1, regGetC_regSetC_ne _ _ _ _ ht0, regGetC_regSetC_ne _ _ _ _ ht2,
        regGetC_regSetC_ne _ _ _ _ ht1, regGetC_regSetC_ne _ _ _ _ ht0, regGetC_regSetC_ne _ _ _ _ ht3,
        regGetC_regSetC_ne _ _ _ _ ht3]

theorem opt_p61_mul_valid_frame (regs : BitVec 5 → BitVec 64) (a b : Fin P61)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hA0 : regs 10#5 = BitVec.ofNat 64 a.val) (hA1 : regs 11#5 = BitVec.ofNat 64 b.val) :
    let init := mkRv64CallState opt_p61_mul_words regs
    let st' := execRv64Func 16 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = BitVec.ofNat 64 (fpMul P61 a b).val ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    UartAndPrivCsrPreserved init st' := by
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  rcases runReg8C_opt_p61_mul r0 with ⟨r', hRun, hA0'⟩
  rcases runReg8C_refines opt_p61_mul_body r0 r' regs (reg8C_agrees_init regs) hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execRv64Func_body_retC opt_p61_mul_body 7 regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel : opt_p61_mul_body.length + 1 + 7 = 16 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢; rw [opt_p61_mul_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2.1, ?_, hEx.2.2.2.2.2⟩
  · change regGetC (execRv64Func 16 _).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]; change r'.a0 = _
    rw [hA0']; change shl3P61MulBv (regs 10#5) (regs 11#5) = _; rw [hA0, hA1]
    have haN : (BitVec.ofNat 64 a.val).toNat = a.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt p61_lt_2p64C)]
    have hbN : (BitVec.ofNat 64 b.val).toNat = b.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt p61_lt_2p64C)]
    have halt : (BitVec.ofNat 64 a.val).toNat < P61 := by rw [haN]; exact a.isLt
    have hblt : (BitVec.ofNat 64 b.val).toNat < P61 := by rw [hbN]; exact b.isLt
    rw [shl3P61MulBv_exact _ _ halt hblt]
    have fa : (⟨(BitVec.ofNat 64 a.val).toNat, halt⟩ : Fin P61) = a := Fin.ext haN
    have fb : (⟨(BitVec.ofNat 64 b.val).toNat, hblt⟩ : Fin P61) = b := Fin.ext hbN
    rw [fa, fb]
  · intro r hr; change regGetC (execRv64Func 16 _).regs r = regGetC regs r
    rw [hEx.2.2.2.1]; exact hFr r (calleeSaved_not_aregC r hr)

/-- **Universal Straight-Line Equivalence 2a (`opt_p61_mul_body_equiv_p61MulRoutine`):**
    Directly certifies `runStage3` equivalence between Phase 1 `P61Rv64Mac.p61MulRoutine` (16 insns)
    and `opt_p61_mul_body` (8 insns, **-50.0%**, justified by `ItsCrypto.p61_prime`),
    including tight `uartTx` and privileged CSR invariance (`UartAndPrivCsrPreserved`). -/
theorem opt_p61_mul_body_equiv_p61MulRoutine (stA stB : Stage3State)
    (ha : (readReg3 stA 10#5).toNat < P61) (hb : (readReg3 stA 11#5).toNat < P61)
    (hRA : MModeRomExecReady stA p61MulRoutine) (hRB : MModeRomExecReady stB opt_p61_mul_body)
    (hRegs : ∀ r, readReg3 stA r = readReg3 stB r) :
    let endA := runStage3 p61MulRoutine.length stA
    let endB := runStage3 opt_p61_mul_body.length stB
    endA.trapped = false ∧ endB.trapped = false ∧
    endA.halted = false ∧ endB.halted = false ∧
    readReg3 endA 10#5 = readReg3 endB 10#5 ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true →
      readReg3 endA r = readReg3 stA r ∧ readReg3 endB r = readReg3 stB r) ∧
    endA.mem = stA.mem ∧ endB.mem = stB.mem ∧
    UartAndPrivCsrPreserved stB endB ∧
    opt_p61_mul_body.length = 8 ∧ p61MulRoutine.length = 16 := by
  have hA := p61MulRoutine_exec_exact stA (readReg3 stA 10#5) (readReg3 stA 11#5) ha hb hRA rfl rfl
  have hB := opt_p61_mul_body_valid_frame stB (readReg3 stA 10#5) (readReg3 stA 11#5) ha hb hRB
    (hRegs 10#5).symm (hRegs 11#5).symm
  dsimp only at hA hB ⊢
  exact ⟨hA.2.2.2.2.1, hB.1, hA.2.2.2.1, hB.2.1,
         hA.2.2.2.2.2.2.1.trans hB.2.2.1.symm,
         fun r hr =>
           have hns := calleeSaved_not_p61_scratchC r hr
           ⟨hA.2.2.2.2.2.2.2.2 r hns.1 hns.2.1 hns.2.2.1 hns.2.2.2.1 hns.2.2.2.2, hB.2.2.2.2.1 r hr⟩,
         hA.2.2.2.2.2.1, hB.2.2.2.1, hB.2.2.2.2.2, rfl, rfl⟩

private theorem p61MulBv_exactC (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    p61MulBv a b = BitVec.ofNat 64 (PhysProofISA.ItsCrypto.fpMul P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).val := by
  have hEq : p61MulBv a b = p61CondSub (p61MulNoSubBv a b) := by
    unfold p61MulBv p61CondSub p61MulNoSubBv; dsimp only
    rw [p61_bv_eq_const]
  rw [hEq, p61MulNoSubBv_exact a b ha hb]
  have hv := (PhysProofISA.ItsCrypto.fpMul P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).isLt
  have hlt : (BitVec.ofNat 64 (PhysProofISA.ItsCrypto.fpMul P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).val).toNat < 2 * P61 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv p61_lt_2p64C)]
    have : 0 < P61 := by decide
    omega
  rw [p61CondSub_exact _ hlt]
  congr 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv p61_lt_2p64C), Nat.mod_eq_of_lt hv]

/-- **Universal Leaf Equivalence 2b (`opt_p61_mul_abi_equiv`):**
    The 9-insn `opt_p61_mul_words` is C-ABI frame-preserving equivalent to
    `ref_p61_mul_words = p61MulRoutine ++ [ret]` (`17 → 9` insns, **-47.1%**) for ALL `a, b < P61`. -/
theorem opt_p61_mul_abi_equiv :
    LeafFuncEquiv ref_p61_mul_words opt_p61_mul_words 20 16 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61) := by
  intro regs ⟨hRa, ha, hb⟩
  rcases runAluC_p61MulRoutine regs with ⟨regsA, hAluA, hA0A, hFrA⟩
  have hA := execRv64Func_body_retC p61MulRoutine 3 regs regsA (by decide) hRa hAluA
    (hFrA 1#5 (by decide) (by decide) (by decide) (by decide) (by decide))
  have hFuelA : p61MulRoutine.length + 1 + 3 = 20 := rfl
  rw [hFuelA] at hA
  let fa : Fin P61 := ⟨(regs 10#5).toNat, ha⟩
  let fb : Fin P61 := ⟨(regs 11#5).toNat, hb⟩
  have hB := opt_p61_mul_valid_frame regs fa fb hRa (bv64_eq_ofNat_toNat (regs 10#5)) (bv64_eq_ofNat_toNat (regs 11#5))
  dsimp only at hA hB ⊢
  unfold ref_p61_mul_words
  have hValA : readReg3 (execRv64Func 20 (mkRv64CallState (p61MulRoutine ++ [0x00008067#32]) regs)) 10#5 =
      BitVec.ofNat 64 (fpMul P61 fa fb).val := by
    change regGetC (execRv64Func 20 _).regs 10#5 = _
    rw [hA.2.2.2.1, hA0A]; change p61MulBv (regs 10#5) (regs 11#5) = _
    exact p61MulBv_exactC (regs 10#5) (regs 11#5) ha hb
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hValA.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hns := calleeSaved_not_p61_scratchC r hr
           ⟨by change regGetC (execRv64Func 20 (mkRv64CallState (p61MulRoutine ++ [0x00008067#32]) regs)).regs r = regGetC regs r
               rw [hA.2.2.2.1]; exact hFrA r hns.1 hns.2.1 hns.2.2.1 hns.2.2.2.1 hns.2.2.2.2,
            hB.2.2.2.2.2.1 r hr⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_p61_mul_abi_ct_equiv :
    LeafFuncAbiCtEquiv ref_p61_mul_words opt_p61_mul_words 20 16 10#5
      (taintMaskOf [10#5, 11#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61) ∧
    opt_p61_mul_words.length = 9 ∧
    ref_p61_mul_words.length = 17 ∧
    opt_p61_mul_words.length < ref_p61_mul_words.length := by
  refine ⟨⟨opt_p61_mul_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_p61_mul_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound opt_p61_mul_body 0x00008067#32 0#5 1#5 0#12
    (taintMaskOf [10#5, 11#5]) (taintMaskOf [10#5, 11#5, 12#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2 (by decide) (by decide) (by decide)).1

/-! ### Target 3: `p61_mod_reduce` — Pure-RV64I Shifted Carry-Fold `10 → 9` insns (`-10.0%`, ZERO `mulhu`!) -/

def ref_p61_mod_reduce_words : List (BitVec 32) := [
{w_mod_ref}
]

def opt_p61_mod_reduce_words : List (BitVec 32) := [
{w_mod}
]

private def ref_p61_mod_reduce_body : List (BitVec 32) := ref_p61_mod_reduce_words.take 9
private def opt_p61_mod_reduce_body : List (BitVec 32) := opt_p61_mod_reduce_words.take 8

private theorem ref_p61_mod_reduce_words_eq :
    ref_p61_mod_reduce_words = ref_p61_mod_reduce_body ++ [0x00008067#32] := rfl
private theorem opt_p61_mod_reduce_words_eq :
    opt_p61_mod_reduce_words = opt_p61_mod_reduce_body ++ [0x00008067#32] := rfl

private theorem dec_gm0 : decodeStage3 0x00900693#32 = .base (.addi 13#5 0#5 9#12) := by decide
private theorem dec_gm1 : decodeStage3 0x02D53733#32 = .mulhu 14#5 10#5 13#5 := by decide
private theorem dec_gm2 : decodeStage3 0x40E50833#32 = .base (.sub 16#5 10#5 14#5) := by decide
private theorem dec_gm3 : decodeStage3 0x00185813#32 = .base (.srli 16#5 16#5 1#6) := by decide
private theorem dec_gm4 : decodeStage3 0x00E80733#32 = .base (.add 14#5 16#5 14#5) := by decide
private theorem dec_gm5 : decodeStage3 0x03C75713#32 = .base (.srli 14#5 14#5 60#6) := by decide
private theorem dec_gm6 : decodeStage3 0x00E50533#32 = .base (.add 10#5 10#5 14#5) := by decide
private theorem dec_gm7 : decodeStage3 0x03D71713#32 = .base (.slli 14#5 14#5 61#6) := by decide
private theorem dec_gm8 : decodeStage3 0x40E50533#32 = .base (.sub 10#5 10#5 14#5) := by decide

private theorem dec_mod0 : decodeStage3 0x03D55593#32 = .base (.srli 11#5 10#5 61#6) := by decide
private theorem dec_mod1 : decodeStage3 0x00351513#32 = .base (.slli 10#5 10#5 3#6) := by decide
private theorem dec_mod2 : decodeStage3 0x00158593#32 = .base (.addi 11#5 11#5 1#12) := by decide
private theorem dec_mod3 : decodeStage3 0x00359593#32 = .base (.slli 11#5 11#5 3#6) := by decide
private theorem dec_mod4 : decodeStage3 0x00B50633#32 = .base (.add 12#5 10#5 11#5) := by decide
private theorem dec_mod5 : decodeStage3 0x00C53533#32 = .base (.sltu 10#5 10#5 12#5) := by decide
private theorem dec_mod6 : decodeStage3 0x00365613#32 = .base (.srli 12#5 12#5 3#6) := by decide
private theorem dec_mod7 : decodeStage3 0x40A60533#32 = .base (.sub 10#5 12#5 10#5) := by decide

private def gmRed64C (x : BitVec 64) : BitVec 64 :=
  let t1 := BitVec.ofNat 64 ((x.toNat * 9) >>> 64)
  let t2 := ((x - t1) >>> 1) + t1
  let q  := t2 >>> 60
  (x + q) - (q <<< 61)

private def shiftedModP61Bv (x : BitVec 64) : BitVec 64 :=
  let a0 := x <<< 3
  let a1 := ((x >>> 61) + (1#12).signExtend 64) <<< 3
  let a2 := a0 + a1
  let noOv := if BitVec.ult a0 a2 then 1#64 else 0#64
  (a2 >>> 3) - noOv

private theorem gmRed64C_exact (x : BitVec 64) :
    gmRed64C x = BitVec.ofNat 64 (x.toNat % P61) := by
  unfold gmRed64C
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have ht1_lt9 : (x.toNat * 9) / 2 ^ 64 < 9 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hx (by decide))
  have ht1 : (BitVec.ofNat 64 ((x.toNat * 9) >>> 64)).toNat = (x.toNat * 9) / 2 ^ 64 := by
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_trans ht1_lt9 (by decide))
  have ht1_le_x : (x.toNat * 9) / 2 ^ 64 ≤ x.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_comm x.toNat (2 ^ 64) ▸ Nat.mul_le_mul_left x.toNat (by decide : 9 ≤ 2 ^ 64))
  have hsub : (x - BitVec.ofNat 64 ((x.toNat * 9) >>> 64)).toNat = x.toNat - (x.toNat * 9) / 2 ^ 64 := by
    rw [BitVec.toNat_sub, ht1]
    have h1 : 2 ^ 64 - (x.toNat * 9) / 2 ^ 64 + x.toNat = (x.toNat - (x.toNat * 9) / 2 ^ 64) + 2 ^ 64 := by
      rw [← Nat.sub_add_comm (Nat.le_of_lt (Nat.lt_trans ht1_lt9 (by decide))), Nat.add_sub_assoc ht1_le_x, Nat.add_comm]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx)]
  have ht2_sum : (x.toNat - (x.toNat * 9) / 2 ^ 64) / 2 + (x.toNat * 9) / 2 ^ 64 =
      (x.toNat + (x.toNat * 9) / 2 ^ 64) / 2 := by
    have hxt : x.toNat + (x.toNat * 9) / 2 ^ 64 =
        (x.toNat - (x.toNat * 9) / 2 ^ 64) + 2 * ((x.toNat * 9) / 2 ^ 64) := by
      rw [Nat.two_mul, ← Nat.add_assoc, Nat.sub_add_cancel ht1_le_x]
    rw [hxt, Nat.add_mul_div_left _ _ (by decide)]
  have ht2_lt64 : (x.toNat + (x.toNat * 9) / 2 ^ 64) / 2 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.lt_trans (Nat.add_lt_add hx ht1_lt9) (by decide : 2 ^ 64 + 9 < 2 * 2 ^ 64))
  have ht2 : (((x - BitVec.ofNat 64 ((x.toNat * 9) >>> 64)) >>> 1) + BitVec.ofNat 64 ((x.toNat * 9) >>> 64)).toNat =
      (x.toNat + (x.toNat * 9) / 2 ^ 64) / 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsub, ht1,
        show (2 : Nat) ^ 1 = 2 from rfl, ht2_sum, Nat.mod_eq_of_lt ht2_lt64]
  let qv := ((((x - BitVec.ofNat 64 ((x.toNat * 9) >>> 64)) >>> 1) + BitVec.ofNat 64 ((x.toNat * 9) >>> 64)) >>> 60)
  let q : Nat := x.toNat / P61
  let r : Nat := x.toNat % P61
  have hx_eq : x.toNat = q * P61 + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x.toNat P61).symm
  have hr_lt : r < P61 := Nat.mod_lt _ (by decide)
  have hq_le8 : q ≤ 8 :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_trans hx (by decide : 2 ^ 64 < P61 * 9)))
  have hq_le_t1 : q ≤ (x.toNat * 9) / 2 ^ 64 := by
    have h1 : q * 2 ^ 64 ≤ q * (P61 * 9) := Nat.mul_le_mul_left q (by decide)
    have h2 : q * (P61 * 9) ≤ x.toNat * 9 := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right 9 (hx_eq ▸ Nat.le_add_right _ _)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_trans h1 h2)
  have ht1_le_q1 : (x.toNat * 9) / 2 ^ 64 ≤ q + 1 := by
    by_cases hq8 : q = 8
    · exact Nat.le_trans (Nat.le_of_lt_succ ht1_lt9) (by rw [hq8]; decide)
    · have hq7 : q + 1 ≤ 8 := Nat.lt_of_le_of_ne hq_le8 hq8
      have hx_lt_q1 : x.toNat < (q + 1) * P61 := by
        rw [hx_eq, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hr_lt _
      have h9 : x.toNat * 9 < (q + 1) * (P61 * 9) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hx_lt_q1 (by decide)
      have hbd : (q + 1) * (P61 * 9) ≤ (q + 2) * 2 ^ 64 := by
        have hP9 : P61 * 9 ≤ 2 ^ 64 + 2 ^ 61 := by decide
        have hA : (q + 1) * (P61 * 9) ≤ (q + 1) * (2 ^ 64 + 2 ^ 61) := Nat.mul_le_mul_left _ hP9
        have hB : (q + 1) * 2 ^ 61 ≤ 2 ^ 64 := Nat.mul_le_mul_right _ hq7
        rw [Nat.mul_add] at hA
        have hC : (q + 1) * 2 ^ 64 + (q + 1) * 2 ^ 61 ≤ (q + 1) * 2 ^ 64 + 2 ^ 64 :=
          Nat.add_le_add_left hB _
        rw [show (q + 2) * 2 ^ 64 = (q + 1) * 2 ^ 64 + 2 ^ 64 by rw [show q + 2 = (q + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]]
        exact Nat.le_trans hA hC
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.mul_comm (q + 2) (2 ^ 64) ▸ Nat.lt_of_lt_of_le h9 hbd))
  have hqv : qv.toNat = q := by
    dsimp only [qv]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ht2, Nat.div_div_eq_div_mul,
        show 2 * 2 ^ 60 = 2 ^ 61 from rfl]
    have hq261 : q * 2 ^ 61 = q * P61 + q := by
      rw [show (2 : Nat) ^ 61 = P61 + 1 from rfl, Nat.mul_add, Nat.mul_one]
    have hLo : q * 2 ^ 61 ≤ x.toNat + (x.toNat * 9) / 2 ^ 64 := by
      calc q * 2 ^ 61 = q * P61 + q := hq261
        _ ≤ (q * P61 + r) + (x.toNat * 9) / 2 ^ 64 := Nat.add_le_add (Nat.le_add_right _ _) hq_le_t1
        _ = x.toNat + (x.toNat * 9) / 2 ^ 64 := by rw [← hx_eq]
    have hHi : x.toNat + (x.toNat * 9) / 2 ^ 64 < (q + 1) * 2 ^ 61 := by
      have h1 : r + (x.toNat * 9) / 2 ^ 64 < P61 + (q + 1) :=
        Nat.add_lt_add_of_lt_of_le hr_lt ht1_le_q1
      have h2 : q * P61 + (r + (x.toNat * 9) / 2 ^ 64) < q * P61 + (P61 + (q + 1)) :=
        Nat.add_lt_add_left h1 _
      have h3 : q * P61 + (P61 + (q + 1)) = (q + 1) * 2 ^ 61 := by
        rw [Nat.add_mul, Nat.one_mul, hq261, show (2 : Nat) ^ 61 = P61 + 1 from rfl,
            ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm (q * P61) P61 q]
      calc x.toNat + (x.toNat * 9) / 2 ^ 64
          = q * P61 + (r + (x.toNat * 9) / 2 ^ 64) := by rw [← Nat.add_assoc, ← hx_eq]
        _ < q * P61 + (P61 + (q + 1)) := h2
        _ = (q + 1) * 2 ^ 61 := h3
    exact Nat.le_antisymm
      (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.mul_comm (q + 1) (2 ^ 61) ▸ hHi)))
      ((Nat.le_div_iff_mul_le (by decide)).mpr hLo)
  have hAddOfNat : ∀ m n : Nat, BitVec.ofNat 64 (m + n) = BitVec.ofNat 64 m + BitVec.ofNat 64 n := fun m n => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod]
  have hqv_eq : qv = BitVec.ofNat 64 q :=
    BitVec.eq_of_toNat_eq (by rw [hqv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq_le8 (by decide))])
  have hx_bv : x = BitVec.ofNat 64 (q * P61) + BitVec.ofNat 64 r := by
    rw [← hAddOfNat, ← hx_eq]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx])
  have hsh_bv : qv <<< 61 = BitVec.ofNat 64 (q * P61) + BitVec.ofNat 64 q := by
    rw [← hAddOfNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hqv, BitVec.toNat_ofNat,
        show (2 : Nat) ^ 61 = P61 + 1 from rfl, Nat.mul_add, Nat.mul_one]
  change (x + qv) - (qv <<< 61) = BitVec.ofNat 64 r
  rw [hx_bv, hsh_bv, hqv_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 r),
      ← BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 r),
      BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

/-- The carry fold on `8 * x`, without `mulhu`, is `x mod P61` for all `2^64` values of `x`. -/
theorem shiftedModP61Bv_exact (x : BitVec 64) :
    shiftedModP61Bv x = BitVec.ofNat 64 (x.toNat % P61) := by
  unfold shiftedModP61Bv; dsimp only
  have h1 : (1#12).signExtend 64 = 1#64 := by decide
  rw [h1]
  let lo : Nat := x.toNat % 2 ^ 61
  let hi : Nat := x.toNat / 2 ^ 61
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hdecomp : x.toNat = hi * 2 ^ 61 + lo := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod x.toNat (2 ^ 61)).symm
  have hlo_lt : lo < 2 ^ 61 := Nat.mod_lt _ (by decide)
  have hhi_lt : hi < 8 := Nat.div_lt_of_lt_mul (by show x.toNat < 2 ^ 61 * 8; exact hx)
  have ha0 : (x <<< 3).toNat = 8 * lo := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hmul : x.toNat * 8 = hi * 2 ^ 64 + 8 * lo := by
      rw [hdecomp, Nat.add_mul, Nat.mul_assoc, show (2 : Nat) ^ 61 * 8 = 2 ^ 64 from rfl, Nat.mul_comm lo 8]
    have h8lo_lt : 8 * lo < 2 ^ 64 := Nat.mul_lt_mul_of_pos_left hlo_lt (by decide)
    rw [show (2 : Nat) ^ 3 = 8 from rfl, hmul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h8lo_lt]
  have ha1 : (((x >>> 61) + 1#64) <<< 3).toNat = 8 * (hi + 1) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hhi1_lt64 : hi + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ hhi_lt) (by decide)
    have h8hi1_lt64 : (hi + 1) * 8 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hhi_lt) (by decide)) (by decide)
    rw [show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt hhi1_lt64,
        show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt h8hi1_lt64, Nat.mul_comm]
  have hsum : (x <<< 3 + (((x >>> 61) + 1#64) <<< 3)).toNat = (8 * (lo + hi + 1)) % 2 ^ 64 := by
    rw [BitVec.toNat_add, ha0, ha1, ← Nat.mul_add, Nat.add_assoc]
  have hmodP : x.toNat % P61 = (lo + hi) % P61 := by
    have h261 : (2 : Nat) ^ 61 = P61 + 1 := rfl
    have heq : x.toNat = (lo + hi) + hi * P61 := by
      rw [hdecomp, h261, Nat.mul_add, Nat.mul_one, Nat.add_right_comm, Nat.add_comm (hi * P61), Nat.add_right_comm]
    rw [heq, Nat.add_mul_mod_self_right]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, hmodP, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) p61_lt_2p64C)]
  by_cases hlt : lo + hi < P61
  · have hnoOv : 8 * (lo + hi + 1) < 2 ^ 64 :=
      Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hlt) (by decide)
    have ha2 : (x <<< 3 + (((x >>> 61) + 1#64) <<< 3)).toNat = 8 * (lo + hi + 1) := by
      rw [hsum, Nat.mod_eq_of_lt hnoOv]
    have hlt_a0_a2 : 8 * lo < 8 * (lo + hi + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt (Nat.le_add_right lo hi) (Nat.lt_succ_self _)) (by decide)
    have hult : BitVec.ult (x <<< 3) (x <<< 3 + (((x >>> 61) + 1#64) <<< 3)) = true := by
      unfold BitVec.ult; rw [ha0, ha2]; exact decide_eq_true hlt_a0_a2
    rw [hult]; simp only [↓reduceIte]
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha2, Nat.mod_eq_of_lt hlt,
        show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_div_cancel_left _ (by decide), show (1#64).toNat = 1 from rfl]
    have hsub1 : (2 ^ 64 - 1 + (lo + hi + 1)) = (lo + hi) + 2 ^ 64 := by
      rw [Nat.add_comm (lo + hi) 1, ← Nat.add_assoc, show 2 ^ 64 - 1 + 1 = 2 ^ 64 from rfl, Nat.add_comm]
    rw [hsub1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hlt p61_lt_2p64C)]
  · have hge : P61 ≤ lo + hi := Nat.le_of_not_lt hlt
    have hdiff_lt_8 : lo + hi - P61 < 8 := by
      have hsum_lt : lo + hi < 8 + P61 := by
        have hlo_le : lo ≤ P61 := Nat.le_of_lt_succ hlo_lt
        rw [Nat.add_comm 8 P61]; exact Nat.add_lt_add_of_le_of_lt hlo_le hhi_lt
      exact Nat.sub_lt_left_of_lt_add hge hsum_lt
    have hdiff_lt_P : lo + hi - P61 < P61 := Nat.lt_trans hdiff_lt_8 (by decide)
    have hadd_eq : lo + hi = (lo + hi - P61) + P61 := (Nat.sub_add_cancel hge).symm
    have hsucc_eq : lo + hi + 1 = (lo + hi - P61) + 2 ^ 61 := by
      conv => lhs; rw [hadd_eq, Nat.add_assoc]
      rw [show P61 + 1 = 2 ^ 61 from rfl]
    have hwrap : (8 * (lo + hi + 1)) % 2 ^ 64 = 8 * (lo + hi - P61) := by
      rw [hsucc_eq, Nat.mul_add, show 8 * (2 : Nat) ^ 61 = 2 ^ 64 from rfl, Nat.add_mod_right,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hdiff_lt_8 (by decide)) (by decide))]
    have ha2 : (x <<< 3 + (((x >>> 61) + 1#64) <<< 3)).toNat = 8 * (lo + hi - P61) := by
      rw [hsum, hwrap]
    have hle_diff_lo : lo + hi - P61 ≤ lo := by
      have hhi_le_P : hi ≤ P61 := Nat.le_of_lt (Nat.lt_trans hhi_lt (by decide))
      exact Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left hhi_le_P lo)
    have hult : BitVec.ult (x <<< 3) (x <<< 3 + (((x >>> 61) + 1#64) <<< 3)) = false := by
      unfold BitVec.ult; rw [ha0, ha2]
      exact decide_eq_false (Nat.not_lt.mpr (Nat.mul_le_mul_left 8 hle_diff_lo))
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha2,
        show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_div_cancel_left _ (by decide)]
    conv => rhs; rw [hadd_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_lt_P]

private theorem runReg8C_ref_p61_mod (r0 : Reg8C) :
    ∃ r', runReg8C ref_p61_mod_reduce_body r0 = some r' ∧ r'.a0 = gmRed64C r0.a0 := by
  let a0 := r0.a0; let a1 := r0.a1; let a2 := r0.a2; let a3 := r0.a3
  let a4 := r0.a4; let a5 := r0.a5; let a6 := r0.a6; let a7 := r0.a7
  let t1 := BitVec.ofNat 64 ((a0.toNat * 9) >>> 64)
  let d0 := a0 - t1; let d0s := d0 >>> 1; let u0 := d0s + t1; let q := u0 >>> 60
  let s0 : Reg8C := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let s1 : Reg8C := ⟨a0, a1, a2, 9#64, a4, a5, a6, a7⟩
  let s2 : Reg8C := ⟨a0, a1, a2, 9#64, t1, a5, a6, a7⟩
  let s3 : Reg8C := ⟨a0, a1, a2, 9#64, t1, a5, d0, a7⟩
  let s4 : Reg8C := ⟨a0, a1, a2, 9#64, t1, a5, d0s, a7⟩
  let s5 : Reg8C := ⟨a0, a1, a2, 9#64, u0, a5, d0s, a7⟩
  let s6 : Reg8C := ⟨a0, a1, a2, 9#64, q, a5, d0s, a7⟩
  let s7 : Reg8C := ⟨a0 + q, a1, a2, 9#64, q, a5, d0s, a7⟩
  let s8 : Reg8C := ⟨a0 + q, a1, a2, 9#64, q <<< 61, a5, d0s, a7⟩
  let s9 : Reg8C := ⟨gmRed64C a0, a1, a2, 9#64, q <<< 61, a5, d0s, a7⟩
  have h9 : 0#64 + (9#12).signExtend 64 = 9#64 := by decide
  have h0 : stepReg8C 0x00900693#32 s0 = some s1 :=
    stepReg8C_of_decode dec_gm0 (by change some ⟨a0, a1, a2, 0#64 + (9#12).signExtend 64, a4, a5, a6, a7⟩ = some s1; rw [h9])
  refine ⟨s9, ?_, rfl⟩
  exact runReg8C_cons h0 <|
    runReg8C_cons (stepReg8C_of_decode dec_gm1 (rfl : stepDecC _ s1 = some s2)) <|
    runReg8C_cons (stepReg8C_of_decode dec_gm2 (rfl : stepDecC _ s2 = some s3)) <|
    runReg8C_cons (stepReg8C_of_decode dec_gm3 (rfl : stepDecC _ s3 = some s4)) <|
    runReg8C_cons (stepReg8C_of_decode dec_gm4 (rfl : stepDecC _ s4 = some s5)) <|
    runReg8C_cons (stepReg8C_of_decode dec_gm5 (rfl : stepDecC _ s5 = some s6)) <|
    runReg8C_cons (stepReg8C_of_decode dec_gm6 (rfl : stepDecC _ s6 = some s7)) <|
    runReg8C_cons (stepReg8C_of_decode dec_gm7 (rfl : stepDecC _ s7 = some s8)) <|
    runReg8C_cons (stepReg8C_of_decode dec_gm8 (rfl : stepDecC _ s8 = some s9)) rfl

private theorem runReg8C_opt_p61_mod (r0 : Reg8C) :
    ∃ r', runReg8C opt_p61_mod_reduce_body r0 = some r' ∧ r'.a0 = shiftedModP61Bv r0.a0 := by
  let a0 := r0.a0; let a1 := r0.a1; let a2 := r0.a2; let a3 := r0.a3
  let a4 := r0.a4; let a5 := r0.a5; let a6 := r0.a6; let a7 := r0.a7
  let hi := a0 >>> 61; let lo8 := a0 <<< 3
  let hi1 := hi + (1#12).signExtend 64; let hi8 := hi1 <<< 3
  let sm := lo8 + hi8
  let noOv := if BitVec.ult lo8 sm then 1#64 else 0#64
  let sm3 := sm >>> 3
  let s0 : Reg8C := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let s1 : Reg8C := ⟨a0, hi, a2, a3, a4, a5, a6, a7⟩
  let s2 : Reg8C := ⟨lo8, hi, a2, a3, a4, a5, a6, a7⟩
  let s3 : Reg8C := ⟨lo8, hi1, a2, a3, a4, a5, a6, a7⟩
  let s4 : Reg8C := ⟨lo8, hi8, a2, a3, a4, a5, a6, a7⟩
  let s5 : Reg8C := ⟨lo8, hi8, sm, a3, a4, a5, a6, a7⟩
  let s6 : Reg8C := ⟨noOv, hi8, sm, a3, a4, a5, a6, a7⟩
  let s7 : Reg8C := ⟨noOv, hi8, sm3, a3, a4, a5, a6, a7⟩
  let s8 : Reg8C := ⟨sm3 - noOv, hi8, sm3, a3, a4, a5, a6, a7⟩
  refine ⟨s8, ?_, rfl⟩
  exact runReg8C_cons (stepReg8C_of_decode dec_mod0 (rfl : stepDecC _ s0 = some s1)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mod1 (rfl : stepDecC _ s1 = some s2)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mod2 (rfl : stepDecC _ s2 = some s3)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mod3 (rfl : stepDecC _ s3 = some s4)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mod4 (rfl : stepDecC _ s4 = some s5)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mod5 (rfl : stepDecC _ s5 = some s6)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mod6 (rfl : stepDecC _ s6 = some s7)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mod7 (rfl : stepDecC _ s7 = some s8)) rfl

theorem opt_p61_mod_reduce_valid_frame (regs : BitVec 5 → BitVec 64) (x : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = x) :
    let init := mkRv64CallState opt_p61_mod_reduce_words regs
    let st' := execRv64Func 10 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = BitVec.ofNat 64 (x.toNat % P61) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    UartAndPrivCsrPreserved init st' := by
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  rcases runReg8C_opt_p61_mod r0 with ⟨r', hRun, hA0'⟩
  rcases runReg8C_refines opt_p61_mod_reduce_body r0 r' regs (reg8C_agrees_init regs) hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execRv64Func_body_retC opt_p61_mod_reduce_body 1 regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel : opt_p61_mod_reduce_body.length + 1 + 1 = 10 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢; rw [opt_p61_mod_reduce_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2.1, ?_, hEx.2.2.2.2.2⟩
  · change regGetC (execRv64Func 10 _).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]; change r'.a0 = _
    rw [hA0']; change shiftedModP61Bv (regs 10#5) = _; rw [hA0]; exact shiftedModP61Bv_exact x
  · intro r hr; change regGetC (execRv64Func 10 _).regs r = regGetC regs r
    rw [hEx.2.2.2.1]; exact hFr r (calleeSaved_not_aregC r hr)

theorem opt_p61_mod_reduce_abi_equiv :
    LeafFuncEquiv ref_p61_mod_reduce_words opt_p61_mod_reduce_words 12 10 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  rcases runReg8C_ref_p61_mod r0 with ⟨rA, hRunA, hA0A⟩
  rcases runReg8C_refines ref_p61_mod_reduce_body r0 rA regs (reg8C_agrees_init regs) hRunA with ⟨regsA, hAluA, hAgA, hFrA⟩
  have hA := execRv64Func_body_retC ref_p61_mod_reduce_body 2 regs regsA (by decide) hRa hAluA (hFrA 1#5 (by decide))
  have hFuelA : ref_p61_mod_reduce_body.length + 1 + 2 = 12 := rfl
  rw [hFuelA] at hA
  have hB := opt_p61_mod_reduce_valid_frame regs (regs 10#5) hRa rfl
  dsimp only at hA hB ⊢; rw [ref_p61_mod_reduce_words_eq]
  have hValA : readReg3 (execRv64Func 12 (mkRv64CallState (ref_p61_mod_reduce_body ++ [0x00008067#32]) regs)) 10#5 =
      BitVec.ofNat 64 ((regs 10#5).toNat % P61) := by
    change regGetC (execRv64Func 12 _).regs 10#5 = _
    rw [hA.2.2.2.1, ← hAgA 10#5 (by decide)]; change rA.a0 = _; rw [hA0A]; exact gmRed64C_exact (regs 10#5)
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hValA.trans hB.2.2.2.1.symm,
         fun r hr =>
           ⟨by change regGetC (execRv64Func 12 _).regs r = regGetC regs r
               rw [hA.2.2.2.1]; exact hFrA r (calleeSaved_not_aregC r hr),
            hB.2.2.2.2.2.1 r hr⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_p61_mod_reduce_abi_ct_equiv :
    LeafFuncAbiCtEquiv ref_p61_mod_reduce_words opt_p61_mod_reduce_words 12 10 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_p61_mod_reduce_words.length = 9 ∧
    ref_p61_mod_reduce_words.length = 10 ∧
    opt_p61_mod_reduce_words.length < ref_p61_mod_reduce_words.length := by
  refine ⟨⟨opt_p61_mod_reduce_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_p61_mod_reduce_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound opt_p61_mod_reduce_body 0x00008067#32 0#5 1#5 0#12
    (taintMaskOf [10#5]) (taintMaskOf [10#5, 11#5, 12#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2 (by decide) (by decide) (by decide)).1

/-! ### Target 4: `p61_add_mod` — Zero-Constant-Load Modular Addition `8 → 7` insns (`-12.5%`) -/

def ref_p61_add_mod_words : List (BitVec 32) := [
{w_add_ref}
]

def opt_p61_add_mod_words : List (BitVec 32) := [
{w_add}
]

private def ref_p61_add_mod_body : List (BitVec 32) := ref_p61_add_mod_words.take 7
private def opt_p61_add_mod_body : List (BitVec 32) := opt_p61_add_mod_words.take 6

private theorem ref_p61_add_mod_words_eq :
    ref_p61_add_mod_words = ref_p61_add_mod_body ++ [0x00008067#32] := rfl
private theorem opt_p61_add_mod_words_eq :
    opt_p61_add_mod_words = opt_p61_add_mod_body ++ [0x00008067#32] := rfl

private theorem dec_add_r0 : decodeStage3 0xFFF00613#32 = .base (.addi 12#5 0#5 (-1#12)) := by decide
private theorem dec_add_r1 : decodeStage3 0x00365613#32 = .base (.srli 12#5 12#5 3#6) := by decide
private theorem dec_add_r3 : decodeStage3 0x00C535B3#32 = .base (.sltu 11#5 10#5 12#5) := by decide
private theorem dec_add_r4 : decodeStage3 0xFFF58593#32 = .base (.addi 11#5 11#5 (-1#12)) := by decide
private theorem dec_add_r5 : decodeStage3 0x00C5F5B3#32 = .base (.and 11#5 11#5 12#5) := by decide
private theorem dec_add_r6 : decodeStage3 0x40B50533#32 = .base (.sub 10#5 10#5 11#5) := by decide

private theorem dec_add_o1 : decodeStage3 0x00150593#32 = .base (.addi 11#5 10#5 1#12) := by decide
private theorem dec_add_o2 : decodeStage3 0x03D5D593#32 = .base (.srli 11#5 11#5 61#6) := by decide
private theorem dec_add_o5 : decodeStage3 0x00355513#32 = .base (.srli 10#5 10#5 3#6) := by decide

private def p61AddShiftBv (a b : BitVec 64) : BitVec 64 :=
  let s := a + b
  let q := (s + (1#12).signExtend 64) >>> 61
  ((s + q) <<< 3) >>> 3

theorem p61AddShiftBv_exact (a b : BitVec 64) (ha : a.toNat < P61) (hb : b.toNat < P61) :
    p61AddShiftBv a b = BitVec.ofNat 64 (PhysProofISA.ItsCrypto.fpAdd P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).val := by
  unfold p61AddShiftBv
  have h1 : (1#12).signExtend 64 = 1#64 := by decide
  rw [h1]
  have hab_lt_2P : a.toNat + b.toNat < 2 * P61 := by
    rw [Nat.two_mul]; exact Nat.add_lt_add ha hb
  have hab_lt64 : a.toNat + b.toNat < 2 ^ 64 := Nat.lt_trans hab_lt_2P (by decide)
  have hab1_lt64 : a.toNat + b.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ hab_lt_2P) (by decide)
  have hs : (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hab_lt64]
  have hs1 : (a + b + 1#64).toNat = a.toNat + b.toNat + 1 := by
    rw [BitVec.toNat_add, hs, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt hab1_lt64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [BitVec.toNat_ofNat, show (PhysProofISA.ItsCrypto.fpAdd P61 ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩).val = (a.toNat + b.toNat) % P61 from rfl]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) p61_lt_2p64C)]
  have hq : ((a + b + 1#64) >>> 61).toNat = (a.toNat + b.toNat + 1) / 2 ^ 61 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs1]
  rw [BitVec.toNat_add, hs, hq, show (2 : Nat) ^ 3 = 8 from rfl]
  by_cases hlt : a.toNat + b.toNat < P61
  · have hq0 : (a.toNat + b.toNat + 1) / 2 ^ 61 = 0 := Nat.div_eq_of_lt (Nat.succ_lt_succ hlt)
    have hmul8 : (a.toNat + b.toNat) * 8 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hlt (by decide)) (by decide)
    rw [hq0, Nat.add_zero, Nat.mod_eq_of_lt hab_lt64, Nat.mod_eq_of_lt hmul8,
        Nat.mul_div_cancel _ (by decide), Nat.mod_eq_of_lt hlt]
  · have hge : P61 ≤ a.toNat + b.toNat := Nat.le_of_not_lt hlt
    have hdiff_lt : a.toNat + b.toNat - P61 < P61 :=
      Nat.sub_lt_left_of_lt_add hge (by rw [← Nat.two_mul]; exact hab_lt_2P)
    have hadd_eq : a.toNat + b.toNat = (a.toNat + b.toNat - P61) + P61 := (Nat.sub_add_cancel hge).symm
    have h261 : (2 : Nat) ^ 61 = P61 + 1 := rfl
    have hsucc_eq : a.toNat + b.toNat + 1 = 2 ^ 61 + (a.toNat + b.toNat - P61) := by
      conv => lhs; rw [hadd_eq, Nat.add_assoc, ← h261, Nat.add_comm]
    have hq1 : (a.toNat + b.toNat + 1) / 2 ^ 61 = 1 := by
      rw [hsucc_eq, Nat.add_div_left _ (by decide), Nat.div_eq_of_lt (Nat.lt_trans hdiff_lt (by decide)), Nat.add_zero]
    rw [hq1, Nat.mod_eq_of_lt hab1_lt64, hsucc_eq, Nat.add_mul]
    rw [show (2 : Nat) ^ 61 * 8 = 2 ^ 64 from rfl, Nat.add_comm (2 ^ 64), Nat.add_mod_right]
    have hmul8 : (a.toNat + b.toNat - P61) * 8 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hdiff_lt (by decide)) (by decide)
    rw [Nat.mod_eq_of_lt hmul8, Nat.mul_div_cancel _ (by decide)]
    conv => rhs; rw [hadd_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_lt]

private theorem runReg8C_ref_p61_add (r0 : Reg8C) :
    ∃ r', runReg8C ref_p61_add_mod_body r0 = some r' ∧ r'.a0 = p61CondSub (r0.a0 + r0.a1) := by
  let a0 := r0.a0; let a1 := r0.a1; let a2 := r0.a2; let a3 := r0.a3
  let a4 := r0.a4; let a5 := r0.a5; let a6 := r0.a6; let a7 := r0.a7
  let all1 : BitVec 64 := 0#64 + (-1#12).signExtend 64
  let sv := a0 + a1
  let lt := if BitVec.ult sv P61_BV then 1#64 else 0#64
  let m0 := lt + (-1#12).signExtend 64
  let mv := m0 &&& P61_BV
  let s0 : Reg8C := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let s1 : Reg8C := ⟨a0, a1, all1, a3, a4, a5, a6, a7⟩
  let s2 : Reg8C := ⟨a0, a1, P61_BV, a3, a4, a5, a6, a7⟩
  let s3 : Reg8C := ⟨sv, a1, P61_BV, a3, a4, a5, a6, a7⟩
  let s4 : Reg8C := ⟨sv, lt, P61_BV, a3, a4, a5, a6, a7⟩
  let s5 : Reg8C := ⟨sv, m0, P61_BV, a3, a4, a5, a6, a7⟩
  let s6 : Reg8C := ⟨sv, mv, P61_BV, a3, a4, a5, a6, a7⟩
  let s7 : Reg8C := ⟨sv - mv, mv, P61_BV, a3, a4, a5, a6, a7⟩
  have hp61 : all1 >>> 3 = P61_BV := by
    have h0 : all1 = (-1#12).signExtend 64 := BitVec.zero_add _
    rw [h0]; exact p61_bv_eq_const
  have h1 : stepReg8C 0x00365613#32 s1 = some s2 :=
    stepReg8C_of_decode dec_add_r1 (by change some ⟨a0, a1, all1 >>> 3, a3, a4, a5, a6, a7⟩ = some s2; rw [hp61])
  refine ⟨s7, ?_, rfl⟩
  exact runReg8C_cons (stepReg8C_of_decode dec_add_r0 (rfl : stepDecC _ s0 = some s1)) <|
    runReg8C_cons h1 <|
    runReg8C_cons (stepReg8C_of_decode dec_mac05 (rfl : stepDecC _ s2 = some s3)) <|
    runReg8C_cons (stepReg8C_of_decode dec_add_r3 (rfl : stepDecC _ s3 = some s4)) <|
    runReg8C_cons (stepReg8C_of_decode dec_add_r4 (rfl : stepDecC _ s4 = some s5)) <|
    runReg8C_cons (stepReg8C_of_decode dec_add_r5 (rfl : stepDecC _ s5 = some s6)) <|
    runReg8C_cons (stepReg8C_of_decode dec_add_r6 (rfl : stepDecC _ s6 = some s7)) rfl

private theorem runReg8C_opt_p61_add (r0 : Reg8C) :
    ∃ r', runReg8C opt_p61_add_mod_body r0 = some r' ∧ r'.a0 = p61AddShiftBv r0.a0 r0.a1 := by
  let a0 := r0.a0; let a1 := r0.a1; let a2 := r0.a2; let a3 := r0.a3
  let a4 := r0.a4; let a5 := r0.a5; let a6 := r0.a6; let a7 := r0.a7
  let sv := a0 + a1; let t1 := sv + (1#12).signExtend 64; let q := t1 >>> 61
  let sq := sv + q; let sh := sq <<< 3; let res := sh >>> 3
  let s0 : Reg8C := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let s1 : Reg8C := ⟨sv, a1, a2, a3, a4, a5, a6, a7⟩
  let s2 : Reg8C := ⟨sv, t1, a2, a3, a4, a5, a6, a7⟩
  let s3 : Reg8C := ⟨sv, q, a2, a3, a4, a5, a6, a7⟩
  let s4 : Reg8C := ⟨sq, q, a2, a3, a4, a5, a6, a7⟩
  let s5 : Reg8C := ⟨sh, q, a2, a3, a4, a5, a6, a7⟩
  let s6 : Reg8C := ⟨res, q, a2, a3, a4, a5, a6, a7⟩
  refine ⟨s6, ?_, rfl⟩
  exact runReg8C_cons (stepReg8C_of_decode dec_mac05 (rfl : stepDecC _ s0 = some s1)) <|
    runReg8C_cons (stepReg8C_of_decode dec_add_o1 (rfl : stepDecC _ s1 = some s2)) <|
    runReg8C_cons (stepReg8C_of_decode dec_add_o2 (rfl : stepDecC _ s2 = some s3)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mac05 (rfl : stepDecC _ s3 = some s4)) <|
    runReg8C_cons (stepReg8C_of_decode dec_mod1 (rfl : stepDecC _ s4 = some s5)) <|
    runReg8C_cons (stepReg8C_of_decode dec_add_o5 (rfl : stepDecC _ s5 = some s6)) rfl

theorem opt_p61_add_mod_valid_frame (regs : BitVec 5 → BitVec 64) (a b : Fin P61)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hA0 : regs 10#5 = BitVec.ofNat 64 a.val) (hA1 : regs 11#5 = BitVec.ofNat 64 b.val) :
    let init := mkRv64CallState opt_p61_add_mod_words regs
    let st' := execRv64Func 8 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = BitVec.ofNat 64 (fpAdd P61 a b).val ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    UartAndPrivCsrPreserved init st' := by
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  rcases runReg8C_opt_p61_add r0 with ⟨r', hRun, hA0'⟩
  rcases runReg8C_refines opt_p61_add_mod_body r0 r' regs (reg8C_agrees_init regs) hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execRv64Func_body_retC opt_p61_add_mod_body 1 regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel : opt_p61_add_mod_body.length + 1 + 1 = 8 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢; rw [opt_p61_add_mod_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2.1, ?_, hEx.2.2.2.2.2⟩
  · change regGetC (execRv64Func 8 _).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]; change r'.a0 = _
    rw [hA0']; change p61AddShiftBv (regs 10#5) (regs 11#5) = _; rw [hA0, hA1]
    have haN : (BitVec.ofNat 64 a.val).toNat = a.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt p61_lt_2p64C)]
    have hbN : (BitVec.ofNat 64 b.val).toNat = b.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt p61_lt_2p64C)]
    have halt : (BitVec.ofNat 64 a.val).toNat < P61 := by rw [haN]; exact a.isLt
    have hblt : (BitVec.ofNat 64 b.val).toNat < P61 := by rw [hbN]; exact b.isLt
    rw [p61AddShiftBv_exact _ _ halt hblt]
    have fa : (⟨(BitVec.ofNat 64 a.val).toNat, halt⟩ : Fin P61) = a := Fin.ext haN
    have fb : (⟨(BitVec.ofNat 64 b.val).toNat, hblt⟩ : Fin P61) = b := Fin.ext hbN
    rw [fa, fb]
  · intro r hr; change regGetC (execRv64Func 8 _).regs r = regGetC regs r
    rw [hEx.2.2.2.1]; exact hFr r (calleeSaved_not_aregC r hr)

theorem opt_p61_add_mod_abi_equiv :
    LeafFuncEquiv ref_p61_add_mod_words opt_p61_add_mod_words 10 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61) := by
  intro regs ⟨hRa, ha, hb⟩
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  rcases runReg8C_ref_p61_add r0 with ⟨rA, hRunA, hA0A⟩
  rcases runReg8C_refines ref_p61_add_mod_body r0 rA regs (reg8C_agrees_init regs) hRunA with ⟨regsA, hAluA, hAgA, hFrA⟩
  have hA := execRv64Func_body_retC ref_p61_add_mod_body 2 regs regsA (by decide) hRa hAluA (hFrA 1#5 (by decide))
  have hFuelA : ref_p61_add_mod_body.length + 1 + 2 = 10 := rfl
  rw [hFuelA] at hA
  let fa : Fin P61 := ⟨(regs 10#5).toNat, ha⟩
  let fb : Fin P61 := ⟨(regs 11#5).toNat, hb⟩
  have hB := opt_p61_add_mod_valid_frame regs fa fb hRa (bv64_eq_ofNat_toNat (regs 10#5)) (bv64_eq_ofNat_toNat (regs 11#5))
  dsimp only at hA hB ⊢; rw [ref_p61_add_mod_words_eq]
  have hValA : readReg3 (execRv64Func 10 (mkRv64CallState (ref_p61_add_mod_body ++ [0x00008067#32]) regs)) 10#5 =
      BitVec.ofNat 64 (fpAdd P61 fa fb).val := by
    change regGetC (execRv64Func 10 _).regs 10#5 = _
    rw [hA.2.2.2.1, ← hAgA 10#5 (by decide)]; change rA.a0 = _; rw [hA0A]
    change p61CondSub (regs 10#5 + regs 11#5) = _
    have h2p : 2 * P61 < 2 ^ 64 := by decide
    have hsumLt : (regs 10#5).toNat + (regs 11#5).toNat < 2 * P61 := by
      rw [Nat.two_mul]; exact Nat.add_lt_add ha hb
    have hsum : (regs 10#5 + regs 11#5).toNat = (regs 10#5).toNat + (regs 11#5).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hsumLt h2p)]
    rw [p61CondSub_exact _ (hsum ▸ hsumLt), hsum]; rfl
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hValA.trans hB.2.2.2.1.symm,
         fun r hr =>
           ⟨by change regGetC (execRv64Func 10 _).regs r = regGetC regs r
               rw [hA.2.2.2.1]; exact hFrA r (calleeSaved_not_aregC r hr),
            hB.2.2.2.2.2.1 r hr⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_p61_add_mod_abi_ct_equiv :
    LeafFuncAbiCtEquiv ref_p61_add_mod_words opt_p61_add_mod_words 10 8 10#5
      (taintMaskOf [10#5, 11#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61) ∧
    opt_p61_add_mod_words.length = 7 ∧
    ref_p61_add_mod_words.length = 8 ∧
    opt_p61_add_mod_words.length < ref_p61_add_mod_words.length := by
  refine ⟨⟨opt_p61_add_mod_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_p61_add_mod_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound opt_p61_add_mod_body 0x00008067#32 0#5 1#5 0#12
    (taintMaskOf [10#5, 11#5]) (taintMaskOf [10#5, 11#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2 (by decide) (by decide) (by decide)).1

/-! ### Target 5: `ct_select64` — Branchless XOR-Blend Conditional Select `7 → 6` insns (`-14.3%`) -/

def ref_ct_select64_words : List (BitVec 32) := [
{w_sel_ref}
]

def opt_ct_select64_words : List (BitVec 32) := [
{w_sel}
]

private def ref_ct_select64_body : List (BitVec 32) := ref_ct_select64_words.take 6
private def opt_ct_select64_body : List (BitVec 32) := opt_ct_select64_words.take 5

private theorem ref_ct_select64_words_eq :
    ref_ct_select64_words = ref_ct_select64_body ++ [0x00008067#32] := rfl
private theorem opt_ct_select64_words_eq :
    opt_ct_select64_words = opt_ct_select64_body ++ [0x00008067#32] := rfl

private theorem dec_sel0 : decodeStage3 0x00A03533#32 = .base (.sltu 10#5 0#5 10#5) := by decide
private theorem dec_sel1 : decodeStage3 0x40A00533#32 = .base (.sub 10#5 0#5 10#5) := by decide
private theorem dec_sel_o0 : decodeStage3 0x00153513#32 = .base (.sltiu 10#5 10#5 1#12) := by decide
private theorem dec_sel_o1 : decodeStage3 0xFFF50513#32 = .base (.addi 10#5 10#5 (-1#12)) := by decide
private theorem dec_sel_r2 : decodeStage3 0x00A5F5B3#32 = .base (.and 11#5 11#5 10#5) := by decide
private theorem dec_sel_r3 : decodeStage3 0xFFF54513#32 = .base (.xori 10#5 10#5 (-1#12)) := by decide
private theorem dec_sel_r4 : decodeStage3 0x00A67633#32 = .base (.and 12#5 12#5 10#5) := by decide
private theorem dec_sel_r5 : decodeStage3 0x00C5E533#32 = .base (.or 10#5 11#5 12#5) := by decide
private theorem dec_sel_o2 : decodeStage3 0x00C5C5B3#32 = .base (.xor 11#5 11#5 12#5) := by decide
private theorem dec_sel_o3 : decodeStage3 0x00B57533#32 = .base (.and 10#5 10#5 11#5) := by decide
private theorem dec_sel_o4 : decodeStage3 0x00C54533#32 = .base (.xor 10#5 10#5 12#5) := by decide

private theorem ct_mask_of_nonzero (c : BitVec 64) :
    (0#64 - (if BitVec.ult 0#64 c then 1#64 else 0#64)) = if c != 0#64 then -1#64 else 0#64 := by
  by_cases hc : c = 0#64
  · subst hc; decide
  · have hpos : 0 < c.toNat := by
      cases hz : c.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq hz) hc
      | succ _ => exact Nat.succ_pos _
    have hult : BitVec.ult 0#64 c = true := by unfold BitVec.ult; simp only [BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
    have hne : (c != 0#64) = true := bne_iff_ne.mpr hc
    rw [hult, hne]; decide

private theorem ct_mask_sltiu_addi (c : BitVec 64) :
    ((if BitVec.ult c ((1#12).signExtend 64) then 1#64 else 0#64) + (-1#12).signExtend 64) =
      if c != 0#64 then -1#64 else 0#64 := by
  by_cases hc : c = 0#64
  · subst hc; decide
  · have hpos : 0 < c.toNat := by
      cases hz : c.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq hz) hc
      | succ _ => exact Nat.succ_pos _
    have h1s : (1#12).signExtend 64 = 1#64 := by decide
    have hult : BitVec.ult c ((1#12).signExtend 64) = false := by
      rw [h1s]; unfold BitVec.ult; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
    have hne : (c != 0#64) = true := bne_iff_ne.mpr hc
    rw [hult, hne]; decide

theorem ct_select64_xor_blend_exact (c x y : BitVec 64) :
    ((((if BitVec.ult c ((1#12).signExtend 64) then 1#64 else 0#64) + (-1#12).signExtend 64) &&& (x ^^^ y)) ^^^ y) =
      if c != 0#64 then x else y := by
  rw [ct_mask_sltiu_addi]
  by_cases h : (c != 0#64) = true
  · simp only [h, ↓reduceIte]
    have hm : (-1#64 &&& (x ^^^ y)) = (x ^^^ y) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 : (-1#64).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        have hv : (-1#64).toNat = 2 ^ 64 - 1 := by decide
        rw [hv, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      rw [BitVec.getLsbD_and, h1, Bool.true_and]
    rw [hm, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · simp [h]

private theorem ct_select64_or_mask_exact (c x y : BitVec 64) :
    ((x &&& (0#64 - (if BitVec.ult 0#64 c then 1#64 else 0#64))) |||
     (y &&& ((0#64 - (if BitVec.ult 0#64 c then 1#64 else 0#64)) ^^^ (-1#12).signExtend 64))) =
      if c != 0#64 then x else y := by
  rw [ct_mask_of_nonzero]
  have hm1 : (-1#12).signExtend 64 = -1#64 := by decide
  rw [hm1]
  have hand1 : ∀ z : BitVec 64, (z &&& -1#64) = z := fun z => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (-1#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have hv : (-1#64).toNat = 2 ^ 64 - 1 := by decide
      rw [hv, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    rw [BitVec.getLsbD_and, h1, Bool.and_true]
  by_cases h : (c != 0#64) = true
  · simp only [h, ↓reduceIte, BitVec.xor_self, BitVec.and_zero, BitVec.or_zero, hand1]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, BitVec.and_zero, BitVec.zero_xor, BitVec.zero_or, hand1]

private theorem runReg8C_ref_ct_select (r0 : Reg8C) :
    ∃ r', runReg8C ref_ct_select64_body r0 = some r' ∧
      r'.a0 = ((r0.a1 &&& (0#64 - (if BitVec.ult 0#64 r0.a0 then 1#64 else 0#64))) |||
               (r0.a2 &&& ((0#64 - (if BitVec.ult 0#64 r0.a0 then 1#64 else 0#64)) ^^^ (-1#12).signExtend 64))) := by
  let a0 := r0.a0; let a1 := r0.a1; let a2 := r0.a2; let a3 := r0.a3
  let a4 := r0.a4; let a5 := r0.a5; let a6 := r0.a6; let a7 := r0.a7
  let nz := if BitVec.ult 0#64 a0 then 1#64 else 0#64
  let m  := 0#64 - nz
  let xm := a1 &&& m; let nm := m ^^^ (-1#12).signExtend 64; let ym := a2 &&& nm
  let s0 : Reg8C := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let s1 : Reg8C := ⟨nz, a1, a2, a3, a4, a5, a6, a7⟩
  let s2 : Reg8C := ⟨m, a1, a2, a3, a4, a5, a6, a7⟩
  let s3 : Reg8C := ⟨m, xm, a2, a3, a4, a5, a6, a7⟩
  let s4 : Reg8C := ⟨nm, xm, a2, a3, a4, a5, a6, a7⟩
  let s5 : Reg8C := ⟨nm, xm, ym, a3, a4, a5, a6, a7⟩
  let s6 : Reg8C := ⟨xm ||| ym, xm, ym, a3, a4, a5, a6, a7⟩
  refine ⟨s6, ?_, rfl⟩
  exact runReg8C_cons (stepReg8C_of_decode dec_sel0 (rfl : stepDecC _ s0 = some s1)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel1 (rfl : stepDecC _ s1 = some s2)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel_r2 (rfl : stepDecC _ s2 = some s3)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel_r3 (rfl : stepDecC _ s3 = some s4)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel_r4 (rfl : stepDecC _ s4 = some s5)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel_r5 (rfl : stepDecC _ s5 = some s6)) rfl

private theorem runReg8C_opt_ct_select (r0 : Reg8C) :
    ∃ r', runReg8C opt_ct_select64_body r0 = some r' ∧
      r'.a0 = ((((if BitVec.ult r0.a0 ((1#12).signExtend 64) then 1#64 else 0#64) + (-1#12).signExtend 64) &&& (r0.a1 ^^^ r0.a2)) ^^^ r0.a2) := by
  let a0 := r0.a0; let a1 := r0.a1; let a2 := r0.a2; let a3 := r0.a3
  let a4 := r0.a4; let a5 := r0.a5; let a6 := r0.a6; let a7 := r0.a7
  let iz := if BitVec.ult a0 ((1#12).signExtend 64) then 1#64 else 0#64
  let m  := iz + (-1#12).signExtend 64; let d := a1 ^^^ a2; let md := m &&& d
  let s0 : Reg8C := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let s1 : Reg8C := ⟨iz, a1, a2, a3, a4, a5, a6, a7⟩
  let s2 : Reg8C := ⟨m, a1, a2, a3, a4, a5, a6, a7⟩
  let s3 : Reg8C := ⟨m, d, a2, a3, a4, a5, a6, a7⟩
  let s4 : Reg8C := ⟨md, d, a2, a3, a4, a5, a6, a7⟩
  let s5 : Reg8C := ⟨md ^^^ a2, d, a2, a3, a4, a5, a6, a7⟩
  refine ⟨s5, ?_, rfl⟩
  exact runReg8C_cons (stepReg8C_of_decode dec_sel_o0 (rfl : stepDecC _ s0 = some s1)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel_o1 (rfl : stepDecC _ s1 = some s2)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel_o2 (rfl : stepDecC _ s2 = some s3)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel_o3 (rfl : stepDecC _ s3 = some s4)) <|
    runReg8C_cons (stepReg8C_of_decode dec_sel_o4 (rfl : stepDecC _ s4 = some s5)) rfl

theorem opt_ct_select64_valid_frame (regs : BitVec 5 → BitVec 64) (c x y : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = c) (hA1 : regs 11#5 = x) (hA2 : regs 12#5 = y) :
    let init := mkRv64CallState opt_ct_select64_words regs
    let st' := execRv64Func 8 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (if c != 0#64 then x else y) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    UartAndPrivCsrPreserved init st' := by
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  rcases runReg8C_opt_ct_select r0 with ⟨r', hRun, hA0'⟩
  rcases runReg8C_refines opt_ct_select64_body r0 r' regs (reg8C_agrees_init regs) hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execRv64Func_body_retC opt_ct_select64_body 2 regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel : opt_ct_select64_body.length + 1 + 2 = 8 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢; rw [opt_ct_select64_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2.1, ?_, hEx.2.2.2.2.2⟩
  · change regGetC (execRv64Func 8 _).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]; change r'.a0 = _
    rw [hA0']; change ((((if BitVec.ult (regs 10#5) ((1#12).signExtend 64) then 1#64 else 0#64) + (-1#12).signExtend 64) &&& (regs 11#5 ^^^ regs 12#5)) ^^^ regs 12#5) = _
    rw [hA0, hA1, hA2]; exact ct_select64_xor_blend_exact c x y
  · intro r hr; change regGetC (execRv64Func 8 _).regs r = regGetC regs r
    rw [hEx.2.2.2.1]; exact hFr r (calleeSaved_not_aregC r hr)

theorem opt_ct_select64_abi_equiv :
    LeafFuncEquiv ref_ct_select64_words opt_ct_select64_words 8 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  rcases runReg8C_ref_ct_select r0 with ⟨rA, hRunA, hA0A⟩
  rcases runReg8C_refines ref_ct_select64_body r0 rA regs (reg8C_agrees_init regs) hRunA with ⟨regsA, hAluA, hAgA, hFrA⟩
  have hA := execRv64Func_body_retC ref_ct_select64_body 1 regs regsA (by decide) hRa hAluA (hFrA 1#5 (by decide))
  have hFuelA : ref_ct_select64_body.length + 1 + 1 = 8 := rfl
  rw [hFuelA] at hA
  have hB := opt_ct_select64_valid_frame regs (regs 10#5) (regs 11#5) (regs 12#5) hRa rfl rfl rfl
  dsimp only at hA hB ⊢; rw [ref_ct_select64_words_eq]
  have hValA : readReg3 (execRv64Func 8 (mkRv64CallState (ref_ct_select64_body ++ [0x00008067#32]) regs)) 10#5 =
      (if regs 10#5 != 0#64 then regs 11#5 else regs 12#5) := by
    change regGetC (execRv64Func 8 _).regs 10#5 = _
    rw [hA.2.2.2.1, ← hAgA 10#5 (by decide)]; change rA.a0 = _; rw [hA0A]
    exact ct_select64_or_mask_exact (regs 10#5) (regs 11#5) (regs 12#5)
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hValA.trans hB.2.2.2.1.symm,
         fun r hr =>
           ⟨by change regGetC (execRv64Func 8 _).regs r = regGetC regs r
               rw [hA.2.2.2.1]; exact hFrA r (calleeSaved_not_aregC r hr),
            hB.2.2.2.2.2.1 r hr⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_ct_select64_abi_ct_equiv :
    LeafFuncAbiCtEquiv ref_ct_select64_words opt_ct_select64_words 8 8 10#5
      (taintMaskOf [10#5, 11#5, 12#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_ct_select64_words.length = 6 ∧
    ref_ct_select64_words.length = 7 ∧
    opt_ct_select64_words.length < ref_ct_select64_words.length := by
  refine ⟨⟨opt_ct_select64_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_ct_select64_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound opt_ct_select64_body 0x00008067#32 0#5 1#5 0#12
    (taintMaskOf [10#5, 11#5, 12#5]) (taintMaskOf [10#5, 11#5, 12#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2 (by decide) (by decide) (by decide)).1

/-! ### Targets 6 & 7: `ct_eq64` (`5 → 3`, `-40.0%`) & `ct_is_zero64` (`5 → 2`, `-60.0%`) — `1 → 0` Branch CT Upgrades -/

def ref_ct_eq64_words : List (BitVec 32) := [
{w_eq_ref}
]

def opt_ct_eq64_words : List (BitVec 32) := [
{w_eq}
]

def ref_ct_is_zero64_words : List (BitVec 32) := [
{w_zero_ref}
]

def opt_ct_is_zero64_words : List (BitVec 32) := [
{w_zero}
]

private def opt_ct_eq64_body : List (BitVec 32) := opt_ct_eq64_words.take 2
private def opt_ct_is_zero64_body : List (BitVec 32) := opt_ct_is_zero64_words.take 1

private theorem opt_ct_eq64_words_eq : opt_ct_eq64_words = opt_ct_eq64_body ++ [0x00008067#32] := rfl
private theorem opt_ct_is_zero64_words_eq : opt_ct_is_zero64_words = opt_ct_is_zero64_body ++ [0x00008067#32] := rfl

private theorem dec_eq0 : decodeStage3 0x00B54533#32 = .base (.xor 10#5 10#5 11#5) := by decide
private theorem dec_eq1 : decodeStage3 0x00153513#32 = .base (.sltiu 10#5 10#5 1#12) := by decide

private theorem stepStage3_branch_eqC (st : Stage3State) (w : BitVec 32) (rs1 rs2 : BitVec 5) (off : BitVec 13)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hPmp : st.pmpcfg0 = 0#64) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hW : readU32 st.mem st.pc = w) (hDec : decodeStage3 w = .base (.beq rs1 rs2 off)) :
    stepStage3 st = {{ st with mcycle := st.mcycle + 1, pc := if readReg3 st rs1 == readReg3 st rs2 then st.pc + off.signExtend 64 else st.pc + 4#64 }} := by
  rcases stepStage3_fetch_okC st hPriv hH hT hLo hHi (pmpAllowsMModeRom_of_pmpOff st hPmp) with ⟨hcond, hbump, htrans, hdram⟩
  have hTg : stepTargetC w st.pc st.regs =
      some (if regGetC st.regs rs1 == regGetC st.regs rs2 then st.pc + off.signExtend 64 else st.pc + 4#64, st.regs) := by
    unfold stepTargetC stepAluC; rw [hDec]
  exact stepStage3_of_stepTargetC_aux st {{ st with mcycle := st.mcycle + 1 }} w _ st.regs hcond hbump htrans hdram hW hTg

private theorem ref_beq_pattern_valid_frame (wBeq : BitVec 32) (rs1 rs2 : BitVec 5)
    (hDec : decodeStage3 wBeq = .base (.beq rs1 rs2 12#13))
    (regs : BitVec 5 → BitVec 64) (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let prog : List (BitVec 32) := [wBeq, 0x00000513#32, 0x00008067#32, 0x00100513#32, 0x00008067#32]
    let init := mkRv64CallState prog regs
    let st' := execRv64Func 6 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (if regGetC regs rs1 == regGetC regs rs2 then 1#64 else 0#64) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    UartAndPrivCsrPreserved init st' := by
  let prog : List (BitVec 32) := [wBeq, 0x00000513#32, 0x00008067#32, 0x00100513#32, 0x00008067#32]
  have hCode := codeLoadedAt_initStage3Mem prog [] [] (by show 4 * 5 ≤ 0x1000; decide)
  have hW0 : readU32 (initStage3Mem prog [] []) MROM_BASE = wBeq := by simpa using hCode 0 wBeq rfl
  have hW1 : readU32 (initStage3Mem prog [] []) (MROM_BASE + 4#64) = 0x00000513#32 := hCode 1 _ rfl
  have hW2 : readU32 (initStage3Mem prog [] []) (MROM_BASE + 8#64) = 0x00008067#32 := hCode 2 _ rfl
  have hW3 : readU32 (initStage3Mem prog [] []) (MROM_BASE + 12#64) = 0x00100513#32 := hCode 3 _ rfl
  have hW4 : readU32 (initStage3Mem prog [] []) (MROM_BASE + 16#64) = 0x00008067#32 := hCode 4 _ rfl
  have hD1 : decodeStage3 0x00000513#32 = .base (.addi 10#5 0#5 0#12) := by decide
  have hD3 : decodeStage3 0x00100513#32 = .base (.addi 10#5 0#5 1#12) := by decide
  have hMaskRet : (RustcValidation.RET_ADDR + 0#64) &&& (~~~1#64) = RustcValidation.RET_ADDR := by decide
  have hOff12 : (12#13).signExtend 64 = 12#64 := by decide
  dsimp only [mkRv64CallState]
  have hS0 := stepStage3_branch_eqC {{ mem := initStage3Mem prog [] [], pc := MROM_BASE, regs := regs }}
    wBeq rs1 rs2 12#13 rfl rfl rfl rfl (by show 0x80000000 ≤ MROM_BASE.toNat; decide) (by show MROM_BASE.toNat + 4 ≤ 0x80001000; decide) hW0 hDec
  have hNot0 : (MROM_BASE == RustcValidation.RET_ADDR) = false := by decide
  have hNot1 : (MROM_BASE + 4#64 == RustcValidation.RET_ADDR) = false := by decide
  have hNot2 : (MROM_BASE + 8#64 == RustcValidation.RET_ADDR) = false := by decide
  have hNot3 : (MROM_BASE + 12#64 == RustcValidation.RET_ADDR) = false := by decide
  have hNot4 : (MROM_BASE + 16#64 == RustcValidation.RET_ADDR) = false := by decide
  change let st' := execRv64Func 6 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE, regs := regs }}; _
  dsimp only
  -- Handle both taken and not-taken branch paths cleanly
  by_cases hEq : (regGetC regs rs1 == regGetC regs rs2) = true
  · have hEqR : (readReg3 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE, regs := regs }} rs1 ==
                 readReg3 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE, regs := regs }} rs2) = true := hEq
    rw [hEqR, hOff12] at hS0; simp only [↓reduceIte] at hS0
    have hA3 : stepAluC 0x00100513#32 regs = some (regSetC regs 10#5 1#64) := by
      simp only [stepAluC, hD3]; rfl
    have hStep1 := stepStage3_of_stepAluC_pmp
      {{ mem := initStage3Mem prog [] [], pc := MROM_BASE + 12#64, regs := regs, mcycle := 1 }}
      0x00100513#32 (regSetC regs 10#5 1#64) rfl rfl rfl
      (by show 0x80000000 ≤ (MROM_BASE + 12#64).toNat; decide)
      (by show (MROM_BASE + 12#64).toNat + 4 ≤ 0x80001000; decide)
      (pmpAllowsMModeRom_of_pmpOff _ rfl) hW3 hA3
    have hPc16 : MROM_BASE + 12#64 + 4#64 = MROM_BASE + 16#64 := by decide
    rw [hPc16] at hStep1
    have hStep2 := stepStage3_retC
      (m := initStage3Mem prog [] []) (p := MROM_BASE + 16#64) (r := regSetC regs 10#5 1#64) (c := 2)
      (by show 0x80000000 ≤ (MROM_BASE + 16#64).toNat; decide)
      (by show (MROM_BASE + 16#64).toNat + 4 ≤ 0x80001000; decide)
      hW4
    have hRa1 : readReg3 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE + 16#64, regs := regSetC regs 10#5 1#64, mcycle := 2 }} 1#5 = RustcValidation.RET_ADDR := by
      unfold readReg3 regSetC; simp [hRa]
    rw [hRa1, hMaskRet] at hStep2
    have hRun : execRv64Func 6 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE, regs := regs }} =
        {{ mem := initStage3Mem prog [] [], pc := RustcValidation.RET_ADDR, regs := regSetC regs 10#5 1#64, mcycle := 3 }} := by
      unfold execRv64Func; simp only [hNot0, Bool.false_eq_true, ↓reduceIte, hS0]
      unfold execRv64Func; simp only [hNot3, Bool.false_eq_true, ↓reduceIte, hStep1]
      unfold execRv64Func; simp only [hNot4, Bool.false_eq_true, ↓reduceIte, hStep2]
      exact execRv64Func_at_ret 3 _ rfl
    rw [hRun, hEq]
    refine ⟨rfl, rfl, rfl, by unfold readReg3 regSetC; simp, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    intro r hr; unfold readReg3 regSetC
    have hne : (r == 10#5) = false := by revert r hr; decide
    simp [hne]
  · have hEqF : (regGetC regs rs1 == regGetC regs rs2) = false := Bool.eq_false_iff.mpr hEq
    have hEqR : (readReg3 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE, regs := regs }} rs1 ==
                 readReg3 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE, regs := regs }} rs2) = false := hEqF
    rw [hEqR] at hS0; simp only [Bool.false_eq_true, ↓reduceIte] at hS0
    have hA1 : stepAluC 0x00000513#32 regs = some (regSetC regs 10#5 0#64) := by
      simp only [stepAluC, hD1]; rfl
    have hStep1 := stepStage3_of_stepAluC_pmp
      {{ mem := initStage3Mem prog [] [], pc := MROM_BASE + 4#64, regs := regs, mcycle := 1 }}
      0x00000513#32 (regSetC regs 10#5 0#64) rfl rfl rfl
      (by show 0x80000000 ≤ (MROM_BASE + 4#64).toNat; decide)
      (by show (MROM_BASE + 4#64).toNat + 4 ≤ 0x80001000; decide)
      (pmpAllowsMModeRom_of_pmpOff _ rfl) hW1 hA1
    have hPc8 : MROM_BASE + 4#64 + 4#64 = MROM_BASE + 8#64 := by decide
    rw [hPc8] at hStep1
    have hStep2 := stepStage3_retC
      (m := initStage3Mem prog [] []) (p := MROM_BASE + 8#64) (r := regSetC regs 10#5 0#64) (c := 2)
      (by show 0x80000000 ≤ (MROM_BASE + 8#64).toNat; decide)
      (by show (MROM_BASE + 8#64).toNat + 4 ≤ 0x80001000; decide)
      hW2
    have hRa1 : readReg3 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE + 8#64, regs := regSetC regs 10#5 0#64, mcycle := 2 }} 1#5 = RustcValidation.RET_ADDR := by
      unfold readReg3 regSetC; simp [hRa]
    rw [hRa1, hMaskRet] at hStep2
    have hRun : execRv64Func 6 {{ mem := initStage3Mem prog [] [], pc := MROM_BASE, regs := regs }} =
        {{ mem := initStage3Mem prog [] [], pc := RustcValidation.RET_ADDR, regs := regSetC regs 10#5 0#64, mcycle := 3 }} := by
      unfold execRv64Func; simp only [hNot0, Bool.false_eq_true, ↓reduceIte, hS0]
      unfold execRv64Func; simp only [hNot1, Bool.false_eq_true, ↓reduceIte, hStep1]
      unfold execRv64Func; simp only [hNot2, Bool.false_eq_true, ↓reduceIte, hStep2]
      exact execRv64Func_at_ret 3 _ rfl
    rw [hRun, hEqF]
    refine ⟨rfl, rfl, rfl, by unfold readReg3 regSetC; simp, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    intro r hr; unfold readReg3 regSetC
    have hne : (r == 10#5) = false := by revert r hr; decide
    simp [hne]

theorem opt_ct_eq64_valid_frame (regs : BitVec 5 → BitVec 64) (x y : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = x) (hA1 : regs 11#5 = y) :
    let init := mkRv64CallState opt_ct_eq64_words regs
    let st' := execRv64Func 6 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (if x == y then 1#64 else 0#64) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    UartAndPrivCsrPreserved init st' := by
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  let r1 : Reg8C := {{ r0 with a0 := r0.a0 ^^^ r0.a1 }}
  let r2 : Reg8C := {{ r1 with a0 := if BitVec.ult r1.a0 ((1#12).signExtend 64) then 1#64 else 0#64 }}
  have hRun : runReg8C opt_ct_eq64_body r0 = some r2 :=
    runReg8C_cons (stepReg8C_of_decode dec_eq0 (rfl : stepDecC _ r0 = some r1)) <|
      runReg8C_cons (stepReg8C_of_decode dec_eq1 (rfl : stepDecC _ r1 = some r2)) rfl
  rcases runReg8C_refines opt_ct_eq64_body r0 r2 regs (reg8C_agrees_init regs) hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execRv64Func_body_retC opt_ct_eq64_body 3 regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel : opt_ct_eq64_body.length + 1 + 3 = 6 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢; rw [opt_ct_eq64_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2.1, ?_, hEx.2.2.2.2.2⟩
  · change regGetC (execRv64Func 6 _).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]; change r2.a0 = _
    simp only [r2, r1, r0, hA0, hA1]; exact ct_eq_check_exact x y
  · intro r hr; change regGetC (execRv64Func 6 _).regs r = regGetC regs r
    rw [hEx.2.2.2.1]; exact hFr r (calleeSaved_not_aregC r hr)

theorem opt_ct_eq64_abi_equiv :
    LeafFuncEquiv ref_ct_eq64_words opt_ct_eq64_words 6 6 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  have hA := ref_beq_pattern_valid_frame 0x00B50663#32 10#5 11#5 (by decide) regs hRa
  have hB := opt_ct_eq64_valid_frame regs (regs 10#5) (regs 11#5) hRa rfl rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.1 r hr⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_ct_eq64_abi_ct_equiv :
    LeafFuncAbiCtEquiv ref_ct_eq64_words opt_ct_eq64_words 6 6 10#5
      (taintMaskOf [10#5, 11#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    checkBlockCtOk ref_ct_eq64_words (taintMaskOf [10#5, 11#5]) = false ∧
    opt_ct_eq64_words.length = 3 ∧
    ref_ct_eq64_words.length = 5 ∧
    opt_ct_eq64_words.length < ref_ct_eq64_words.length := by
  refine ⟨⟨opt_ct_eq64_abi_equiv, by decide, ?_⟩, by decide, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_ct_eq64_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound opt_ct_eq64_body 0x00008067#32 0#5 1#5 0#12
    (taintMaskOf [10#5, 11#5]) (taintMaskOf [10#5, 11#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2 (by decide) (by decide) (by decide)).1

theorem opt_ct_is_zero64_valid_frame (regs : BitVec 5 → BitVec 64) (x : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = x) :
    let init := mkRv64CallState opt_ct_is_zero64_words regs
    let st' := execRv64Func 6 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (if x == 0#64 then 1#64 else 0#64) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    UartAndPrivCsrPreserved init st' := by
  let r0 : Reg8C := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  let r1 : Reg8C := {{ r0 with a0 := if BitVec.ult r0.a0 ((1#12).signExtend 64) then 1#64 else 0#64 }}
  have hRun : runReg8C opt_ct_is_zero64_body r0 = some r1 :=
    runReg8C_cons (stepReg8C_of_decode dec_eq1 (rfl : stepDecC _ r0 = some r1)) rfl
  rcases runReg8C_refines opt_ct_is_zero64_body r0 r1 regs (reg8C_agrees_init regs) hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execRv64Func_body_retC opt_ct_is_zero64_body 4 regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel : opt_ct_is_zero64_body.length + 1 + 4 = 6 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢; rw [opt_ct_is_zero64_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2.1, ?_, hEx.2.2.2.2.2⟩
  · change regGetC (execRv64Func 6 _).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]; change r1.a0 = _
    simp only [r1, r0, hA0]
    have h0 := ct_eq_check_exact x 0#64
    rwa [BitVec.xor_zero] at h0
  · intro r hr; change regGetC (execRv64Func 6 _).regs r = regGetC regs r
    rw [hEx.2.2.2.1]; exact hFr r (calleeSaved_not_aregC r hr)

theorem opt_ct_is_zero64_abi_equiv :
    LeafFuncEquiv ref_ct_is_zero64_words opt_ct_is_zero64_words 6 6 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  have hA := ref_beq_pattern_valid_frame 0x00050663#32 10#5 0#5 (by decide) regs hRa
  have hB := opt_ct_is_zero64_valid_frame regs (regs 10#5) hRa rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.1 r hr⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_ct_is_zero64_abi_ct_equiv :
    LeafFuncAbiCtEquiv ref_ct_is_zero64_words opt_ct_is_zero64_words 6 6 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    checkBlockCtOk ref_ct_is_zero64_words (taintMaskOf [10#5]) = false ∧
    opt_ct_is_zero64_words.length = 2 ∧
    ref_ct_is_zero64_words.length = 5 ∧
    opt_ct_is_zero64_words.length < ref_ct_is_zero64_words.length := by
  refine ⟨⟨opt_ct_is_zero64_abi_equiv, by decide, ?_⟩, by decide, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_ct_is_zero64_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound opt_ct_is_zero64_body 0x00008067#32 0#5 1#5 0#12
    (taintMaskOf [10#5]) (taintMaskOf [10#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2 (by decide) (by decide) (by decide)).1

/-! ### Section 2: 4 Kernel-Rejected Negative-Control Mutants -/

/-- Mutant 1 (Subtle Carry-Overflow Bug): a `wc_mac_block_p61` that folds the masked product twice and
    ends in the 3-insn zero-if-P61 finalizer (`sltu; sub zero; and`). Passes `(0,0,0)`, `(1,1,1)`, `(1, P61-1, 1)`, and `(P61-1, P61-1, P61-1)`,
    but fails on `(k1 = 2^32 + 2, k2 = P61 - 1, msg = 2^31 - 1)` where `t = 2^61`! -/
def mut_wc_mac_zero_if_p61_words : List (BitVec 32) := [
{mut_mac_zero_p61}
]

private def mut_wc_mac_zero_if_p61_body : List (BitVec 32) := mut_wc_mac_zero_if_p61_words.take 16
private theorem mut_wc_mac_zero_if_p61_words_eq :
    mut_wc_mac_zero_if_p61_words = mut_wc_mac_zero_if_p61_body ++ [0x00008067#32] := rfl

private theorem mut_mac_cex_run :
    runReg8C mut_wc_mac_zero_if_p61_body ⟨0x100000002#64, 0x1FFFFFFFFFFFFFFE#64, 0x7FFFFFFF#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩ =
      some ⟨0#64, 0x1FFFFFFFFFFFFFFE#64, 0x7FFFFFFF#64, P61_BV, 0#64, 3#64, 0#64, 0#64⟩ := by decide

theorem mutant_wc_mac_zero_if_p61_rejected :
    ¬ LeafFuncEquiv rv64_wc_mac_block_words mut_wc_mac_zero_if_p61_words 48 18 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧
          (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61 ∧ (regs 12#5).toNat < P61) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 0x100000002#64
    else if r == 11#5 then 0x1FFFFFFFFFFFFFFE#64
    else if r == 12#5 then 0x7FFFFFFF#64
    else 0#64
  have hPre : regs 1#5 = RustcValidation.RET_ADDR ∧
      (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61 ∧ (regs 12#5).toNat < P61 :=
    ⟨rfl, by decide, by decide, by decide⟩
  have hOut := (hEq regs hPre).2.2.2.2.2.2.1
  have hA : readReg3 (execRv64Func 48 (mkRv64CallState rv64_wc_mac_block_words regs)) 10#5 = 1#64 := by
    rw [← execCryptoFunc_eq_execRv64FuncC 48 _]
    have hInitEq : mkRv64CallState rv64_wc_mac_block_words regs = mkCryptoCallState rv64_wc_mac_block_words regs := rfl
    have hV := (rustc_wc_mac_block_valid regs 0x100000002#64 0x1FFFFFFFFFFFFFFE#64 0x7FFFFFFF#64 rfl rfl rfl rfl).2.2.2
    rw [hInitEq, hV]; decide
  rcases runReg8C_refines mut_wc_mac_zero_if_p61_body _ _ regs (reg8C_agrees_init regs) mut_mac_cex_run with ⟨rOut, hAlu, hAg, hFr⟩
  have hEx := execRv64Func_body_retC mut_wc_mac_zero_if_p61_body 1 regs rOut (by decide) rfl hAlu (hFr 1#5 (by decide))
  have hFuelM : mut_wc_mac_zero_if_p61_body.length + 1 + 1 = 18 := rfl
  rw [hFuelM] at hEx
  have hB : readReg3 (execRv64Func 18 (mkRv64CallState mut_wc_mac_zero_if_p61_words regs)) 10#5 = 0#64 := by
    rw [mut_wc_mac_zero_if_p61_words_eq]
    change regGetC (execRv64Func 18 _).regs 10#5 = 0#64
    rw [hEx.2.2.2.1, ← hAg 10#5 (by decide)]; rfl
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Browser-Wasm-friendly variant of Mutant 1 rejection directly against the verified 14-insn
    `opt_wc_mac_block_words` (avoiding redundant re-export of `RustcCryptoValidation`). -/
theorem mutant_wc_mac_zero_if_p61_opt_rejected :
    ¬ LeafFuncEquiv opt_wc_mac_block_words mut_wc_mac_zero_if_p61_words 18 18 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧
          (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61 ∧ (regs 12#5).toNat < P61) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 0x100000002#64
    else if r == 11#5 then 0x1FFFFFFFFFFFFFFE#64
    else if r == 12#5 then 0x7FFFFFFF#64
    else 0#64
  have hPre : regs 1#5 = RustcValidation.RET_ADDR ∧
      (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61 ∧ (regs 12#5).toNat < P61 :=
    ⟨rfl, by decide, by decide, by decide⟩
  have hOut := (hEq regs hPre).2.2.2.2.2.2.1
  have hA : readReg3 (execRv64Func 18 (mkRv64CallState opt_wc_mac_block_words regs)) 10#5 = 1#64 := by
    have hV := (opt_wc_mac_block_valid_frame regs ⟨0x100000002, by decide⟩
      ⟨0x1FFFFFFFFFFFFFFE, by decide⟩ ⟨0x7FFFFFFF, by decide⟩ rfl rfl rfl rfl).2.2.2.1
    rw [hV]; decide
  rcases runReg8C_refines mut_wc_mac_zero_if_p61_body _ _ regs (reg8C_agrees_init regs) mut_mac_cex_run with ⟨rOut, hAlu, hAg, hFr⟩
  have hEx := execRv64Func_body_retC mut_wc_mac_zero_if_p61_body 1 regs rOut (by decide) rfl hAlu (hFr 1#5 (by decide))
  have hFuelM : mut_wc_mac_zero_if_p61_body.length + 1 + 1 = 18 := rfl
  rw [hFuelM] at hEx
  have hB : readReg3 (execRv64Func 18 (mkRv64CallState mut_wc_mac_zero_if_p61_words regs)) 10#5 = 0#64 := by
    rw [mut_wc_mac_zero_if_p61_words_eq]
    change regGetC (execRv64Func 18 _).regs 10#5 = 0#64
    rw [hEx.2.2.2.1, ← hAg 10#5 (by decide)]; rfl
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Mutant 2 (Wrong Constant): drops `+1` bias (`addi a1, a1, 0`) in `p61_mod_reduce`,
    leaving `x = P61 = 2^61 - 1` unreduced (`P61` instead of `0`). -/
def mut_p61_mod_no_bias_words : List (BitVec 32) := [
{mut_mod_no_bias}
]

private def mut_p61_mod_no_bias_body : List (BitVec 32) := mut_p61_mod_no_bias_words.take 8
private theorem mut_p61_mod_no_bias_words_eq :
    mut_p61_mod_no_bias_words = mut_p61_mod_no_bias_body ++ [0x00008067#32] := rfl

private theorem mut_mod_cex_run :
    runReg8C mut_p61_mod_no_bias_body ⟨P61_BV, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩ =
      some ⟨P61_BV, 0#64, P61_BV, 0#64, 0#64, 0#64, 0#64, 0#64⟩ := by decide

theorem mutant_p61_mod_no_bias_rejected :
    ¬ LeafFuncEquiv ref_p61_mod_reduce_words mut_p61_mod_no_bias_words 12 10 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else if r == 10#5 then P61_BV else 0#64
  have hOut := (hEq regs rfl).2.2.2.2.2.2.1
  have hA : readReg3 (execRv64Func 12 (mkRv64CallState ref_p61_mod_reduce_words regs)) 10#5 = 0#64 := by
    have hE := (opt_p61_mod_reduce_abi_equiv regs rfl).2.2.2.2.2.2.1
    have hO := (opt_p61_mod_reduce_valid_frame regs P61_BV rfl rfl).2.2.2.1
    rw [hE, hO]; decide
  rcases runReg8C_refines mut_p61_mod_no_bias_body _ _ regs (reg8C_agrees_init regs) mut_mod_cex_run with ⟨rOut, hAlu, hAg, hFr⟩
  have hEx := execRv64Func_body_retC mut_p61_mod_no_bias_body 1 regs rOut (by decide) rfl hAlu (hFr 1#5 (by decide))
  have hFuelM : mut_p61_mod_no_bias_body.length + 1 + 1 = 10 := rfl
  rw [hFuelM] at hEx
  have hB : readReg3 (execRv64Func 10 (mkRv64CallState mut_p61_mod_no_bias_words regs)) 10#5 = P61_BV := by
    rw [mut_p61_mod_no_bias_words_eq]
    change regGetC (execRv64Func 10 _).regs 10#5 = P61_BV
    rw [hEx.2.2.2.1, ← hAg 10#5 (by decide)]; rfl
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Mutant 3 (C-ABI Callee-Saved Clobber): functionally identical `ct_select64` that clobbers
    callee-saved `s0` (`x8`) via `addi s0, s0, 1` — killed by `LeafFuncEquiv`! -/
def mut_ct_select_clobber_s0_words : List (BitVec 32) := [
{mut_sel_clobber_s0}
]

theorem mutant_ct_select_clobber_s0_rejected :
    ¬ LeafFuncEquiv ref_ct_select64_words mut_ct_select_clobber_s0_words 8 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else 0#64
  have hS0 := ((hEq regs rfl).2.2.2.2.2.2.2.1 8#5 (by decide)).2
  have hMut : readReg3 (execRv64Func 8 (mkRv64CallState mut_ct_select_clobber_s0_words regs)) 8#5 = 1#64 := by
    decide
  have hInit : readReg3 (mkRv64CallState mut_ct_select_clobber_s0_words regs) 8#5 = 0#64 := rfl
  rw [hMut, hInit] at hS0
  exact absurd hS0 (by decide)

/-- Mutant 4 (Secret-Dependent Branch CT Violation): functionally identical branchy `ct_eq64`
    using `beq a0, a1, +12` — killed by `ConstTime.checkBlockCtOk` inside `LeafFuncAbiCtEquiv`! -/
def mut_ct_eq_secret_branch_words : List (BitVec 32) := [
{mut_eq_secret_branch}
]

theorem mutant_ct_eq_secret_branch_rejected :
    ¬ LeafFuncAbiCtEquiv ref_ct_eq64_words mut_ct_eq_secret_branch_words 6 6 10#5
        (taintMaskOf [10#5, 11#5])
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hCt
  have hStatic := hCt.2.1
  have hFalse : checkBlockCtOk mut_ct_eq_secret_branch_words (taintMaskOf [10#5, 11#5]) = false := by decide
  rw [hFalse] at hStatic
  cases hStatic

/-! ### Section 3: Browser-Wasm-Friendly Headline Bundle (`superopt_crypto_certs_headline_bundle`) -/

/-- **Headline Bundle (`superopt_crypto_certs_headline_bundle`):**
    Combines the certificates of all 7 constant-time, C-ABI frame-preserving cryptographic,
    Mersenne-61 field-arithmetic, and bit-manipulation kernels (`100 → 50` insns, `-50.0%`,
    `2 → 0` secret branches) together with static `ConstTime.checkBlockCtOk` proofs and all
    4 kernel-rejected negative-control mutants. Engineered for single-threaded browser
    `nanoda_lib 0.4.33` Wasm verification (`<= 25 MiB` raw / `<= 256 MB` RAM / `<= 5,000 ms`):
    `opt_wc_mac_block_words` is certified directly against `PhysProofISA.ItsCrypto.wcMac61`
    with full C-ABI/memory/`UartAndPrivCsrPreserved` framing (avoiding redundant re-export of
    `RustcCryptoValidation`, already exported as `leanos_rustc_crypto`), while full
    `LeafFuncAbiCtEquiv` against live `rustc 1.100.0` `rv64_wc_mac_block_words` is CI-gated
    in `opt_wc_mac_block_abi_ct_equiv` above. -/
theorem superopt_crypto_certs_headline_bundle :
    (∀ (regs : BitVec 5 → BitVec 64) (k1 k2 msg : Fin P61),
      regs 1#5 = RustcValidation.RET_ADDR →
      regs 10#5 = BitVec.ofNat 64 k1.val →
      regs 11#5 = BitVec.ofNat 64 k2.val →
      regs 12#5 = BitVec.ofNat 64 msg.val →
      let init := mkRv64CallState opt_wc_mac_block_words regs
      let st' := execRv64Func 18 init
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val ∧
      st'.mem = init.mem ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
      UartAndPrivCsrPreserved init st') ∧
    opt_wc_mac_block_words.length = 14 ∧
    rv64_wc_mac_block_words.length = 48 ∧
    LeafFuncEquiv ref_p61_mul_words opt_p61_mul_words 20 16 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61) ∧
    LeafFuncEquiv ref_p61_mod_reduce_words opt_p61_mod_reduce_words 12 10 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncEquiv ref_p61_add_mod_words opt_p61_add_mod_words 10 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61) ∧
    LeafFuncEquiv ref_ct_select64_words opt_ct_select64_words 8 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncEquiv ref_ct_eq64_words opt_ct_eq64_words 6 6 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncEquiv ref_ct_is_zero64_words opt_ct_is_zero64_words 6 6 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    checkBlockCtOk opt_wc_mac_block_words (taintMaskOf [10#5, 11#5, 12#5]) = true ∧
    checkBlockCtOk opt_p61_mul_words (taintMaskOf [10#5, 11#5]) = true ∧
    checkBlockCtOk opt_p61_mod_reduce_words (taintMaskOf [10#5]) = true ∧
    checkBlockCtOk opt_p61_add_mod_words (taintMaskOf [10#5, 11#5]) = true ∧
    checkBlockCtOk opt_ct_select64_words (taintMaskOf [10#5, 11#5, 12#5]) = true ∧
    checkBlockCtOk opt_ct_eq64_words (taintMaskOf [10#5, 11#5]) = true ∧
    checkBlockCtOk opt_ct_is_zero64_words (taintMaskOf [10#5]) = true ∧
    ¬ LeafFuncEquiv opt_wc_mac_block_words mut_wc_mac_zero_if_p61_words 18 18 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧
          (regs 10#5).toNat < P61 ∧ (regs 11#5).toNat < P61 ∧ (regs 12#5).toNat < P61) ∧
    ¬ LeafFuncEquiv ref_p61_mod_reduce_words mut_p61_mod_no_bias_words 12 10 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncEquiv ref_ct_select64_words mut_ct_select_clobber_s0_words 8 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncAbiCtEquiv ref_ct_eq64_words mut_ct_eq_secret_branch_words 6 6 10#5
        (taintMaskOf [10#5, 11#5])
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) :=
  ⟨opt_wc_mac_block_valid_frame,
   rfl,
   rfl,
   opt_p61_mul_abi_equiv,
   opt_p61_mod_reduce_abi_equiv,
   opt_p61_add_mod_abi_equiv,
   opt_ct_select64_abi_equiv,
   opt_ct_eq64_abi_equiv,
   opt_ct_is_zero64_abi_equiv,
   opt_wc_mac_block_ct_ok,
   by decide,
   by decide,
   by decide,
   by decide,
   by decide,
   by decide,
   mutant_wc_mac_zero_if_p61_opt_rejected,
   mutant_p61_mod_no_bias_rejected,
   mutant_ct_select_clobber_s0_rejected,
   mutant_ct_eq_secret_branch_rejected⟩

end PhysProofOS.SuperoptCryptoCerts
'''


def verify_lean_crypto_certs() -> None:
    """Compile PhysProofOS.SuperoptCryptoCerts and check `#print axioms` strictly in standard Lean 4 axioms."""
    env = sanitized_subprocess_env()
    subprocess.run(["lake", "build", "PhysProofOS.SuperoptCryptoCerts"], cwd=OS_DIR, env=env, check=True)
    theorems = [
        "shl3WcMac61Bv_exact",
        "opt_wc_mac_block_valid_frame",
        "opt_wc_mac_block_abi_equiv",
        "opt_wc_mac_block_abi_ct_equiv",
        "p61MulNoSubBv_exact",
        "shl3P61MulBv_exact",
        "opt_p61_mul_body_valid_frame",
        "opt_p61_mul_body_equiv_p61MulRoutine",
        "opt_p61_mul_valid_frame",
        "opt_p61_mul_abi_equiv",
        "opt_p61_mul_abi_ct_equiv",
        "shiftedModP61Bv_exact",
        "opt_p61_mod_reduce_valid_frame",
        "opt_p61_mod_reduce_abi_equiv",
        "opt_p61_mod_reduce_abi_ct_equiv",
        "p61AddShiftBv_exact",
        "opt_p61_add_mod_valid_frame",
        "opt_p61_add_mod_abi_equiv",
        "opt_p61_add_mod_abi_ct_equiv",
        "ct_select64_xor_blend_exact",
        "opt_ct_select64_valid_frame",
        "opt_ct_select64_abi_equiv",
        "opt_ct_select64_abi_ct_equiv",
        "opt_ct_eq64_valid_frame",
        "opt_ct_eq64_abi_equiv",
        "opt_ct_eq64_abi_ct_equiv",
        "opt_ct_is_zero64_valid_frame",
        "opt_ct_is_zero64_abi_equiv",
        "opt_ct_is_zero64_abi_ct_equiv",
        "mutant_wc_mac_zero_if_p61_rejected",
        "mutant_wc_mac_zero_if_p61_opt_rejected",
        "mutant_p61_mod_no_bias_rejected",
        "mutant_ct_select_clobber_s0_rejected",
        "mutant_ct_eq_secret_branch_rejected",
        "superopt_crypto_certs_headline_bundle",
    ]
    probe = "\n".join(
        ["import PhysProofOS.SuperoptCryptoCerts"]
        + [f"#print axioms PhysProofOS.SuperoptCryptoCerts.{t}" for t in theorems]
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=probe,
        text=True,
        capture_output=True,
        cwd=OS_DIR,
        env=env,
        check=True,
    )
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    import re as _re

    for line in proc.stdout.splitlines():
        if "depends on axioms:" in line:
            m = _re.search(r"\[([^\]]*)\]", line)
            if m:
                used = {x.strip() for x in m.group(1).split(",") if x.strip()}
                extra = used - allowed
                if extra:
                    raise RuntimeError(f"Disallowed axioms in SuperoptCryptoCerts: {extra} ({line})")
    if "sorryAx" in proc.stdout or "ofReduceBool" in proc.stdout:
        raise RuntimeError(f"Forbidden axiom detected:\n{proc.stdout}")
    print(
        f"[verify-lean] PhysProofOS.SuperoptCryptoCerts built & verified "
        f"({len(theorems)}/{len(theorems)} theorems, axioms <= {{propext, Classical.choice, Quot.sound}})"
    )


def emit_cegis_system_sim_ledger(
    results: Dict[str, Any],
    out_path: pathlib.Path,
    *,
    policy_model: str = "Gemini Neon (High)",
) -> Dict[str, Any]:
    """Emit a deterministic zero-PII `physproof-system-sim/v1` ledger from the results (+0 B ROM/Wasm)."""
    scripts_root = REPO_ROOT / "scripts"
    if str(scripts_root) not in sys.path:
        sys.path.insert(0, str(scripts_root))
    import system_sim_ledger as sim_mod  # type: ignore[import-not-found]

    ledger = sim_mod.seed_ledger_from_cegis_results(results, policy_model=policy_model)
    sha = ledger.save(out_path)
    return {
        "schema": sim_mod.SCHEMA_SYSTEM_SIM,
        "policy_model": ledger.policy_model,
        "sim_ledger_sha256": sha,
        "problem_count": len(ledger.problems),
        "repair_churn_gate": ledger.repair_churn_gate,
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Choose short RV64IM kernels from fixed candidate lists and emit their Lean 4 certificates"
    )
    ap.add_argument("--rustc-crypto-lean", type=pathlib.Path, default=RUSTC_CRYPTO_LEAN)
    ap.add_argument(
        "--backend",
        choices=("auto", "z3", "python"),
        default="auto",
        help="Verification/counterexample backend (auto selects z3 if installed, else python)",
    )
    ap.add_argument("--emit-lean", type=pathlib.Path, default=None, help="Write standalone Lean 4 certificate module")
    ap.add_argument("--check-lean", type=pathlib.Path, default=None, help="Assert Lean module matches deterministic output")
    ap.add_argument("--verify-lean", action="store_true", help="Run lake build + #print axioms check")
    ap.add_argument("--emit-qemu-bin", type=pathlib.Path, default=None, help="Write raw bare-metal RV64IM ROM binary (.bin)")
    ap.add_argument("--emit-qemu-elf", type=pathlib.Path, default=None, help="Write static ELF64 QEMU virt regression image (.elf + .bin)")
    ap.add_argument("--json-out", type=pathlib.Path, default=None, help="Write the candidates tried and their counterexamples as JSON")
    ap.add_argument(
        "--sim-ledger",
        type=pathlib.Path,
        default=None,
        help="Optional output path for deterministic zero-PII SystemSIM ledger (physproof-system-sim/v1)",
    )
    ap.add_argument(
        "--policy-model",
        default="Gemini Neon (High)",
        help="Validated >= Neon policy model for SystemSIM provenance",
    )
    args = ap.parse_args()

    eff_backend = resolve_backend(args.backend)
    results = run_all_cegis_targets(args.rustc_crypto_lean, backend=eff_backend)
    tot_b = sum(len(r.baseline_words) for r in results.values())
    tot_o = sum(len(r.opt_words) for r in results.values())
    tot_it = sum(r.iterations for r in results.values())
    print(
        f"[cegis] {len(results)}/7 RV64IM crypto/field/CT kernels chosen from the candidate lists "
        f"(backend={eff_backend}, z3_installed={HAS_Z3}, candidates_checked={tot_it}):"
    )
    for r in results.values():
        print(
            f"  - {r.target:18s}: {len(r.baseline_words):2d} -> {len(r.opt_words):2d} insns "
            f"(-{r.reduction_pct:4.1f}%) | iters={r.iterations} | W={len(r.witness_history)} "
            f"| CT={r.baseline_ct_ok}->{r.opt_ct_ok} ABI={r.opt_abi_ok} | checked by {r.backend} ({r.elapsed_ms:.1f} ms)"
        )
    print(
        f"  TOTAL: {tot_b} -> {tot_o} insns ({4 * tot_b} B -> {4 * tot_o} B, "
        f"-{100.0 * (tot_b - tot_o) / tot_b:.1f}%)"
    )

    lean_src = emit_lean_crypto_certificates(results)
    if args.emit_lean:
        args.emit_lean.parent.mkdir(parents=True, exist_ok=True)
        args.emit_lean.write_bytes(lean_src.encode("utf-8"))
        print(f"[emit-lean] Wrote {args.emit_lean} ({len(lean_src.splitlines())} lines)")

    if args.check_lean:
        existing = args.check_lean.read_text(encoding="utf-8")
        if existing.replace("\r\n", "\n") != lean_src.replace("\r\n", "\n"):
            print(f"ERROR: {args.check_lean} differs from the output of this script!", file=sys.stderr)
            return 1
        print(f"[check-lean] {args.check_lean} matches the output of this script byte for byte")

    if args.emit_qemu_bin or args.emit_qemu_elf:
        h_words = build_crypto_qemu_selftest_words(results)
        ok, uart, cyc = emulate_crypto_qemu_harness(h_words)
        if not ok or uart != "CEGIS_OK\n":
            print(
                f"ERROR: Crypto QEMU harness failed local RV64IM emulation: ok={ok} uart={uart!r} cyc={cyc}",
                file=sys.stderr,
            )
            return 1
        raw = b"".join(struct.pack("<I", w & MASK32) for w in h_words)
        if args.emit_qemu_bin:
            args.emit_qemu_bin.parent.mkdir(parents=True, exist_ok=True)
            args.emit_qemu_bin.write_bytes(raw)
            print(
                f"[emit-qemu-bin] Wrote {args.emit_qemu_bin} "
                f"({len(raw)} B / {len(h_words)} insns; local RV64IM emu: {uart.strip()} in {cyc} cyc)"
            )
        if args.emit_qemu_elf:
            elf = wrap_elf64_riscv(raw, flags=5, memsz=max(0x4000, len(raw)))
            args.emit_qemu_elf.parent.mkdir(parents=True, exist_ok=True)
            args.emit_qemu_elf.write_bytes(elf)
            bin_sibling = args.emit_qemu_elf.with_suffix(".bin")
            bin_sibling.write_bytes(raw)
            print(
                f"[emit-qemu-elf] Wrote {args.emit_qemu_elf} ({len(elf)} B ELF / {len(h_words)} insns; "
                f"local RV64IM emu: {uart.strip()} in {cyc} cyc)"
            )

    if args.verify_lean:
        verify_lean_crypto_certs()

    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "backend": eff_backend,
            "z3_installed": HAS_Z3,
            "total_baseline_insns": tot_b,
            "total_opt_insns": tot_o,
            "reduction_pct": round(100.0 * (tot_b - tot_o) / tot_b, 2),
            "total_cegis_iterations": tot_it,
            "targets": {
                k: {
                    "baseline_label": v.baseline_label,
                    "baseline_insns": len(v.baseline_words),
                    "opt_insns": len(v.opt_words),
                    "checked_by": v.backend,
                    "reduction_pct": round(v.reduction_pct, 2),
                    "cegis_iterations": v.iterations,
                    "witness_count": len(v.witness_history),
                    "witness_history": [
                        {REG_NAMES[rk]: f"0x{rv:x}" for rk, rv in w.items()}
                        for w in v.witness_history
                    ],
                    "opt_words": [f"0x{w:08x}" for w in v.opt_words],
                    "opt_disasm": [disasm_rv64(w) for w in v.opt_words],
                    "candidates_enumerated": v.candidates_enumerated,
                    "verified_vectors": v.verified_vectors,
                    "baseline_ct_ok": v.baseline_ct_ok,
                    "opt_ct_ok": v.opt_ct_ok,
                    "opt_abi_ok": v.opt_abi_ok,
                    "opt_branchless": v.opt_branchless,
                }
                for k, v in results.items()
            },
        }
        args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    if args.sim_ledger:
        sim_info = emit_cegis_system_sim_ledger(
            results,
            args.sim_ledger,
            policy_model=args.policy_model,
        )
        print(
            f"[sim-ledger] Wrote {args.sim_ledger} "
            f"(sha256={sim_info['sim_ledger_sha256'][:16]}..., "
            f"model={sim_info['policy_model']}, problems={sim_info['problem_count']})"
        )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
