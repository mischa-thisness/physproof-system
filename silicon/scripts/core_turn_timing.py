#!/usr/bin/env python3
"""Turn-timing test harness, pre-registered 1,000-pair generator, Dual Metric #1/#2 comparators,
T1c M1-M4 planted-mistake suite, T5 stratified overhead reporter, and watch-line emitter for
PhysProof Round 9 job TURN (`PhysProofSoC.Core64Clint` / `pp_rv64im_clint_core.v`).

Aligned verbatim with frozen pre-registration plan commit:
  `020da373e7dc64d87b5b7bce4fb9ce968bccd761` (`docs/research/2027-01-01_r9_turn_plan.md`)

Supports two cycle-accurate engines:
  --engine python     Zero-dependency pure-Python `Core64ClintSim` (`core64_clint_sim.py`).
                      Numbers are computed in the Python simulator (Verilator check pending).
  --engine verilator  Compiled Verilator C++ batch binary (`core_turn_tb.cpp` + `pp_rv64im_clint_core.v`
                      with `--public-flat-rw`).

Modes:
  --mode witness      Verify `RR_BOOT_STEPS = 9546` and `roundrobin-multi-switch-witness` (`IPC_MAC_OK\\n`).
  --mode controls     Run Clean-Pipeline Controls #1 (`(A,A)`), #2 (`+1`-cycle synthetic drift), and #3 (B progress).
  --mode t1a          T1a: verify unchanged `bootStage3RoundRobinRom` leaks Domain A timing to Domain B.
  --mode t1b          T1b: run `1,000` pre-registered random pairs (`seed = 20270901`, `850` mailbox-matched)
                      checking Dual Metric #1 (all 1,000 pairs) + Dual Metric #2 (all 850 matched pairs) + Control #3.
  --mode t1c          T1c: verify all 4/4 planted kernel mistakes (`M1`..`M4`, incl. `M3` class-specific discriminability).
  --mode t5           T5: steady-state `[T_0, T_6)` vs full-run `[0, T_6)` stratified wait/kernel overhead report.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import importlib.util
import json
import math
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Callable

SCRIPTS_DIR = Path(__file__).resolve().parent
SILICON = SCRIPTS_DIR.parent
REPO = SILICON.parent
sys.path.insert(0, str(SCRIPTS_DIR))
sys.path.insert(0, str(REPO / "scripts" / "lockstep"))

import core64_clint_sim as sim_mod  # noqa: E402
import rv64  # noqa: E402

PLAN_COMMIT = "020da373e7dc64d87b5b7bce4fb9ce968bccd761"

RTL = SILICON / "rtl" / "pp_rv64im_clint_core.v"
TB_CPP = SCRIPTS_DIR / "core_turn_tb.cpp"
DEFAULT_RR_LEAN = REPO / "os" / "PhysProofOS" / "RoundRobinRom.lean"
OUT_DIR = REPO / "build" / "check" / "core_turn_timing"

DRAM_BASE = 0x8000_0000
DOMA_CODE_BASE = 0x8000_2000
DOMB_CODE_BASE = 0x8000_4000
SATP_DOMA = 0x8000_1000_0008_0008
SATP_DOMB = 0x8000_2000_0008_000B
RR_SWITCH_COUNT_ADDR = 0x8000_1098
MAILBOX_ADDR = 0x8000_1040
CTX_B_ADDR = 0x8000_1200
DOMB_OWN_ADDR = 0x8000_4000
CTX_B_DW_LO = 0x1200 // 8
CTX_B_DW_HI = 0x12FF // 8
DOMB_DW_LO = 0x4000 // 8
DOMB_DW_HI = 0x5FFF // 8

# Frozen Stage-3 RoundRobinRom constants
RR_BOOT_STEPS = 9546
RR_BOOT_TICK = 28_670
RR_QUANTUM = 8_192
RR_TURN0_BUDGET = 8_043  # 36713 - 28670

# Frozen FixedTurnRom pre-registration constants (`020da37` §4.1 & §6.3)
FT_C0 = 32_768                # 0x8000
FT_WAKE_SUFFIX = 138          # 0x8A
FT_QUANTUM = 8_192            # 0x2000
FT_TURN_LEN = 10_240          # 0x2800
FT_NEXT_WAKE_ADDR = 0x8000_10A0
FT_T6 = FT_C0 + 6 * FT_TURN_LEN          # 94,208
FT_HORIZON_6_TURNS = 96_208              # >= T_6 + 2,000 buffer
FT_M1_REL_OFFSET = FT_TURN_LEN - FT_QUANTUM - FT_WAKE_SUFFIX  # 1,910
FT_M3_TURN_LEN = FT_QUANTUM + 700        # 8,892

DIRTY_VAULT_START = 0x8000_1000
DIRTY_VAULT_WORDS = 0x1000 // 4
DIRTY_PT_START = 0x8000_8000
DIRTY_PT_WORDS = 0x6000 // 4
UNUSED_SENTINEL_ADDR = 0x8000_6000
UNUSED_SENTINEL_WORDS = (0xDEADBEEF, 0xCAFEBABE, 0x13572468, 0xA5A55A5A)

DEFAULT_SEED = 20270901
DEFAULT_T1B_PAIRS = 1000
DEFAULT_T1A_PAIRS = 20
DEFAULT_TARGET_TURNS = 6
DEFAULT_MAX_CYCLES = 250_000
MAX_LOCAL_PYTHON_WORKERS = 2

CLASS_NAMES: dict[int, str] = {
    1: "c1_alu_branch",
    2: "c2_muldiv",
    3: "c3_sv39_mem",
    4: "c4_boundary_ecall",
    5: "c5_early_exit",
    6: "c6_crash_fault",
    7: "c7_tight_loops",
    8: "c8_adversarial",
}
PROGRAM_CATEGORIES = tuple(CLASS_NAMES[k] for k in range(1, 9))

DOM_B_WORKLOADS = (
    "b1_alu_mem",
    "b2_mul_mem",
    "b3_verify_mac",
    "b4_mem_branch",
    "b5_exit_turn5",
)

# Period-20 stratified schedule (`(class_num, mailbox_matched)`):
#   x50 (= 1,000 pairs): C1=150, C2=150, C3=150, C4=150 (50m/100u), C5=100, C6=100, C7=100, C8=100 (50m/50u) -> 850 matched.
#   x5  (=   100 pairs): C1=15,  C2=15,  C3=15,  C4=15  (5m/10u),   C5=10,  C6=10,  C7=10,  C8=10  (5m/5u)   ->  85 matched.
CLASS_BLOCK_20: tuple[tuple[int, bool], ...] = (
    (1, True),  (2, True),  (3, True),  (4, True),  (5, True),
    (6, True),  (7, True),  (8, True),  (1, True),  (2, True),
    (3, True),  (4, False), (5, True),  (6, True),  (7, True),
    (8, False), (1, True),  (2, True),  (3, True),  (4, False),
)

ABI_REGS: dict[str, int] = {
    "x0": 0, "zero": 0, "ra": 1, "sp": 2, "gp": 3, "tp": 4,
    "t0": 5, "t1": 6, "t2": 7, "s0": 8, "fp": 8, "s1": 9,
    "a0": 10, "a1": 11, "a2": 12, "a3": 13, "a4": 14, "a5": 15, "a6": 16, "a7": 17,
    "s2": 18, "s3": 19, "s4": 20, "s5": 21, "s6": 22, "s7": 23, "s8": 24, "s9": 25,
    "s10": 26, "s11": 27, "t3": 28, "t4": 29, "t5": 30, "t6": 31,
    **{f"x{i}": i for i in range(32)},
}
LEAN_CSRS: dict[str, int] = {f"CSR_{name.upper()}": num for name, num in rv64.CSRS.items()}


# ---------------------------------------------------------------------------
# Graceful optional import of `watch_line.py` (with spec-identical fallback)
# ---------------------------------------------------------------------------


def _load_watch_line_module():
    candidates: list[Path] = []
    env_path = os.environ.get("PHYSPROOF_WATCH_LINE")
    if env_path:
        candidates.append(Path(env_path))
    candidates.extend(
        [
            REPO.parent / "physproof-live" / "scripts" / "watch_line.py",
            REPO.parent / "physproof-coordination" / "round9" / "watch" / "watch_line.py",
            Path.home() / "Projects" / "physproof-coordination" / "round9" / "watch" / "watch_line.py",
            SCRIPTS_DIR / "watch_line.py",
        ]
    )
    for path in candidates:
        if path.is_file():
            spec = importlib.util.spec_from_file_location("physproof_watch_line", path)
            if spec and spec.loader:
                mod = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(mod)
                return mod
    return None


_WATCH_MOD = _load_watch_line_module()


class _FallbackWatch:
    """Zero-dependency fallback matching `round9/watch/watch_line.py` when running standalone."""

    LINE = re.compile(r"^\[WATCH\|([a-z]+)\|([a-z]+)\] (\{.*\})$")
    NAME = re.compile(r"^[a-z][a-z0-9_]{0,31}$")
    RUN = re.compile(r"^[a-z0-9][a-z0-9-]{2,47}$")
    PLAN = re.compile(r"^[0-9a-f]{7,40}$")
    BAD_TEXT = re.compile(
        r"[/\\@]|://|token|secret|passw|\bkeys?\b|\b(?:passed|proved|confirmed|refuted|verdict|first ever)\b",
        re.I,
    )
    MAX_LINE = 3500
    MAX_TEXT = 120
    MAX_POINTS = 64

    def __init__(self, job: str, run: str, plan: str, out=None, clock: Callable[[], float] = time.time) -> None:
        self.job = job
        self.run = run
        self.plan = plan
        self.out = out
        self.clock = clock
        self.n = 0
        self.left_out = 0
        self.last = {"tick": -math.inf, "state": -math.inf}

    def _valid(self, kind: str, d: dict) -> bool:
        if self.job not in ("ring", "swing", "turn", "engine") or kind not in ("tick", "state", "end"):
            return False
        if not self.RUN.match(str(d.get("run", ""))) or not self.PLAN.match(str(d.get("plan", ""))):
            return False
        texts = [str(d.get("part", "")), str(d.get("note", ""))]
        for k, v in d.get("num", {}).items():
            if not self.NAME.match(str(k)):
                return False
            if isinstance(v, str):
                texts.append(v)
        for text in texts:
            if len(text) > self.MAX_TEXT or self.BAD_TEXT.search(text):
                return False
        return True

    def _send(self, kind: str, part: str, done: float, of: float, **more) -> bool:
        now = self.clock()
        d = {
            "v": 1,
            "run": self.run,
            "n": self.n + 1,
            "t": int(now),
            "plan": self.plan,
            "part": part,
            "done": done,
            "of": of,
        }
        d.update({k: v for k, v in more.items() if v})
        if not self._valid(kind, d):
            self.left_out += 1
            return False
        line = f"[WATCH|{self.job}|{kind}] " + json.dumps(d, ensure_ascii=True, separators=(",", ":"), allow_nan=False)
        if len(line) > self.MAX_LINE:
            self.left_out += 1
            return False
        self.n += 1
        print(line, file=self.out or sys.stdout, flush=True)
        return True

    def tick(self, part: str, done: float, of: float, num: dict | None = None) -> bool:
        now = self.clock()
        if now - self.last["tick"] < 15.0:
            return False
        self.last["tick"] = now
        return self._send("tick", part, done, of, num=num)

    def state(
        self,
        part: str,
        done: float,
        of: float,
        num: dict | None = None,
        series: dict | None = None,
        note: str = "",
        now: bool = False,
    ) -> bool:
        t = self.clock()
        if not now and (t - self.last["state"] < 240.0):
            return False
        self.last["state"] = t
        small = {}
        for k, rows in (series or {}).items():
            if len(rows) > self.MAX_POINTS:
                rows = [rows[round(i * (len(rows) - 1) / (self.MAX_POINTS - 1))] for i in range(self.MAX_POINTS)]
            small[k] = rows
        return self._send("state", part, done, of, num=num, series=small, note=note)

    def end(
        self,
        status: str,
        part: str = "end",
        done: float = 1,
        of: float = 1,
        num: dict | None = None,
        note: str = "",
    ) -> bool:
        return self._send("end", part, done, of, num=num, note=note, status=status)


def make_watch(run: str, plan: str = PLAN_COMMIT, out=None, clock: Callable[[], float] = time.time):
    """Create a `[WATCH|turn|...]` emitter using `watch_line.Watch` when available, else fallback."""
    if _WATCH_MOD is not None:
        return _WATCH_MOD.Watch("turn", run, plan, out=out, clock=clock)
    return _FallbackWatch("turn", run, plan, out=out, clock=clock)


def parse_watch_line(line: str):
    """Validate a `[WATCH|...]` line using `watch_line.parse` when available."""
    if _WATCH_MOD is not None:
        return _WATCH_MOD.parse(line)
    m = _FallbackWatch.LINE.match(line.strip())
    if not m:
        return None
    try:
        d = json.loads(m.group(3))
    except ValueError:
        return None
    fw = _FallbackWatch(m.group(1), str(d.get("run", "")), str(d.get("plan", "")))
    return (m.group(1), m.group(2), d) if fw._valid(m.group(2), d) else None


# ---------------------------------------------------------------------------
# Lean ROM parser & JSON manifest loader (zero hand-copied hex drift)
# ---------------------------------------------------------------------------


def _parse_lean_int_token(tok: str, env: dict[str, int]) -> int:
    s = tok.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if s in env:
        return env[s]
    if "#" in s:
        val_s, bits_s = s.split("#", 1)
        val = int(val_s.strip(), 0)
        bits = int(bits_s.strip(), 0)
        if val < 0:
            return val
        if bits in (12, 13, 21) and val >= (1 << (bits - 1)):
            return val - (1 << bits)
        return val
    return int(s, 0)


def _encode_lean_expr(expr: str, env: dict[str, int]) -> int | None:
    cleaned = re.sub(r"--.*", "", expr).strip()
    if not cleaned:
        return None
    if re.fullmatch(r"(?:0x[0-9a-fA-F_]+|\d+)#32", cleaned):
        return int(cleaned.split("#", 1)[0].replace("_", ""), 0) & 0xFFFF_FFFF

    toks = re.findall(r"\([^)]+\)|\S+", cleaned)
    fn = toks[0]
    args = [_parse_lean_int_token(t, env) for t in toks[1:]]

    if fn == "encEcall":
        return rv64.encode("ecall")
    if fn == "encEbreak":
        return rv64.encode("ebreak")
    if fn == "encMret":
        return rv64.encode("mret")
    if fn == "encSret":
        return rv64.encode("sret")
    if fn == "encWfi":
        return rv64.encode("wfi")
    if fn == "encJalBack4":
        return 0xFFDFF06F
    if fn == "encFence":
        return rv64.encode("fence")
    if fn == "encSfenceVma":
        rs1 = args[0] if len(args) > 0 else 0
        rs2 = args[1] if len(args) > 1 else 0
        return rv64.encode("sfence.vma", rs1=rs1, rs2=rs2)

    if fn in ("encLui", "encAuipc"):
        imm20 = args[1] & 0xFFFFF
        if imm20 >= 0x80000:
            imm20 -= 0x100000
        return rv64.encode(fn[3:].lower(), rd=args[0], imm=imm20 << 12)
    if fn == "encJal":
        return rv64.encode("jal", rd=args[0], imm=args[1])
    if fn == "encJalr":
        return rv64.encode("jalr", rd=args[0], rs1=args[1], imm=args[2])

    branch_map = {
        "encBeq": "beq", "encBne": "bne", "encBlt": "blt",
        "encBge": "bge", "encBltu": "bltu", "encBgeu": "bgeu",
    }
    if fn in branch_map:
        return rv64.encode(branch_map[fn], rs1=args[0], rs2=args[1], imm=args[2])

    load_map = {
        "encLb": "lb", "encLh": "lh", "encLw": "lw", "encLd": "ld",
        "encLbu": "lbu", "encLhu": "lhu", "encLwu": "lwu",
    }
    if fn in load_map:
        return rv64.encode(load_map[fn], rd=args[0], rs1=args[1], imm=args[2])

    store_map = {"encSb": "sb", "encSh": "sh", "encSw": "sw", "encSd": "sd"}
    if fn in store_map:
        return rv64.encode(store_map[fn], rs1=args[0], rs2=args[1], imm=args[2])

    imm_map = {
        "encAddi": "addi", "encSlti": "slti", "encSltiu": "sltiu",
        "encXori": "xori", "encOri": "ori", "encAndi": "andi",
        "encSlli": "slli", "encSrli": "srli", "encSrai": "srai",
        "encAddiw": "addiw", "encSlliw": "slliw", "encSrliw": "srliw", "encSraiw": "sraiw",
    }
    if fn in imm_map:
        return rv64.encode(imm_map[fn], rd=args[0], rs1=args[1], imm=args[2])

    reg_map = {
        "encAdd": "add", "encSub": "sub", "encSll": "sll", "encSlt": "slt", "encSltu": "sltu",
        "encXor": "xor", "encSrl": "srl", "encSra": "sra", "encOr": "or", "encAnd": "and",
        "encMul": "mul", "encMulh": "mulh", "encMulhsu": "mulhsu", "encMulhu": "mulhu",
        "encDiv": "div", "encDivu": "divu", "encRem": "rem", "encRemu": "remu",
        "encAddw": "addw", "encSubw": "subw", "encSllw": "sllw", "encSrlw": "srlw", "encSraw": "sraw",
        "encMulw": "mulw", "encDivw": "divw", "encDivuw": "divuw", "encRemw": "remw", "encRemuw": "remuw",
    }
    if fn in reg_map:
        return rv64.encode(reg_map[fn], rd=args[0], rs1=args[1], rs2=args[2])

    csr_map = {
        "encCsrrw": "csrrw", "encCsrrs": "csrrs", "encCsrrc": "csrrc",
        "encCsrrwi": "csrrwi", "encCsrrsi": "csrrsi", "encCsrrci": "csrrci",
    }
    if fn in csr_map:
        return rv64.encode(csr_map[fn], rd=args[0], rs1=args[1], csr=args[2])

    raise ValueError(f"unsupported Lean instruction encoder {fn!r} in {expr!r}")


def parse_lean_rom(lean_path: Path, rom_def: str = "bootStage3RoundRobinRom") -> list[int]:
    """Parse a `List (BitVec 32)` ROM definition directly from a Lean source file."""
    text = lean_path.read_text(encoding="utf-8")
    env: dict[str, int] = {**ABI_REGS, **LEAN_CSRS}

    for m in re.finditer(
        r"(?:private\s+)?def\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*BitVec\s+(\d+)\s*:=\s*([^\n]+)",
        text,
    ):
        name, rhs = m.group(1), re.sub(r"--.*", "", m.group(3)).strip()
        if re.fullmatch(r"\(?-?(?:0x[0-9a-fA-F]+|\d+)#\d+\)?", rhs):
            env[name] = _parse_lean_int_token(rhs, env)

    list_defs: dict[str, list[int]] = {}
    for m in re.finditer(
        r"(?:private\s+)?def\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*List\s*\(BitVec\s+32\)\s*:=\s*\[(.*?)\]",
        text,
        re.S,
    ):
        name, body = m.group(1), m.group(2)
        words = []
        for item in body.split(","):
            w = _encode_lean_expr(item, env)
            if w is not None:
                words.append(w)
        list_defs[name] = words

    if rom_def in list_defs:
        return list_defs[rom_def]

    concat_m = re.search(
        rf"(?:private\s+)?def\s+{re.escape(rom_def)}\s*:\s*List\s*\(BitVec\s+32\)\s*:=\s*([^\n]+)",
        text,
    )
    if not concat_m:
        raise ValueError(f"ROM definition {rom_def!r} not found in {lean_path}")
    rhs = re.sub(r"--.*", "", concat_m.group(1)).strip()
    parts = [p.strip() for p in rhs.split("++")]
    out: list[int] = []
    for p in parts:
        if p not in list_defs:
            raise ValueError(f"ROM part {p!r} referenced by {rom_def!r} not found in {lean_path}")
        out.extend(list_defs[p])
    return out


def load_rom_manifest(manifest_path: Path, rom_key: str = "round_robin") -> tuple[list[int], dict[str, int]]:
    """Load kernel ROM words and constants from an `emit_kernel_roms` or standalone JSON manifest."""
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    if "roms" in data and rom_key in data["roms"]:
        raw_words = data["roms"][rom_key]
    elif "rom" in data:
        raw_words = data["rom"]
    else:
        avail = sorted(data.get("roms", {}).keys())
        raise ValueError(f"ROM key {rom_key!r} not in {manifest_path} (available: {avail})")

    words = [int(w, 0) & 0xFFFF_FFFF if isinstance(w, str) else int(w) & 0xFFFF_FFFF for w in raw_words]
    consts = {
        "domA_code_base": DOMA_CODE_BASE,
        "domB_code_base": DOMB_CODE_BASE,
        "satp_domA": SATP_DOMA,
        "satp_domB": SATP_DOMB,
        "rr_switch_count_addr": RR_SWITCH_COUNT_ADDR,
    }
    for k, v in data.get("constants", {}).items():
        consts[k] = int(v, 0) if isinstance(v, str) else int(v)
    return words, consts


def rom_sha256(words: list[int]) -> str:
    h = hashlib.sha256()
    for w in words:
        h.update((w & 0xFFFF_FFFF).to_bytes(4, "little"))
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Image assembly & dirty-RAM helper (exact parity with core_turn_tb.cpp)
# ---------------------------------------------------------------------------


def dirty_word(addr: int) -> int:
    x = ((addr ^ 0x5A5A_A5A5) * 0x45D9F3B) & 0xFFFF_FFFF
    return x if x != 0 else 0xA5A5_5A5A


def build_image_words(
    rom_words: list[int],
    dom_a_words: list[int],
    dom_b_words: list[int],
    dirty_ram: bool = True,
    dom_a_base: int = DOMA_CODE_BASE,
    dom_b_base: int = DOMB_CODE_BASE,
) -> dict[int, int]:
    words: dict[int, int] = {}
    if dirty_ram:
        for i in range(DIRTY_VAULT_WORDS):
            a = DIRTY_VAULT_START + 4 * i
            words[a] = dirty_word(a)
        for i in range(DIRTY_PT_WORDS):
            a = DIRTY_PT_START + 4 * i
            words[a] = dirty_word(a)
        for i, w in enumerate(UNUSED_SENTINEL_WORDS):
            words[UNUSED_SENTINEL_ADDR + 4 * i] = w
    for i, w in enumerate(rom_words):
        words[DRAM_BASE + 4 * i] = w & 0xFFFF_FFFF
    for i, w in enumerate(dom_a_words):
        words[dom_a_base + 4 * i] = w & 0xFFFF_FFFF
    for i, w in enumerate(dom_b_words):
        words[dom_b_base + 4 * i] = w & 0xFFFF_FFFF
    return words


# ---------------------------------------------------------------------------
# Witness payloads + exact single-cycle U-mode delay + 8-class generator (§6.1)
# ---------------------------------------------------------------------------


def rr_witness_payloads() -> tuple[list[int], list[int]]:
    """Exact `rrWitnessDomA` and `rrWitnessDomB` payloads from `os/PhysProofOS/RoundRobinIsolation.lean`."""
    dom_a = [
        rv64.encode("addi", rd=1, rs1=0, imm=0x100),
        rv64.encode("addi", rd=2, rs1=0, imm=0x200),
        rv64.encode("addi", rd=8, rs1=0, imm=0x300),
        rv64.encode("addi", rd=9, rs1=0, imm=0x400),
        rv64.encode("addi", rd=18, rs1=0, imm=0x500),
        rv64.encode("addi", rd=19, rs1=0, imm=0x655),
        rv64.encode("lui", rd=5, imm=1 << 12),
        rv64.encode("addi", rd=5, rs1=5, imm=54),
        rv64.encode("addi", rd=5, rs1=5, imm=-1),
        rv64.encode("bne", rs1=5, rs2=0, imm=-4),
        rv64.encode("add", rd=10, rs1=1, rs2=2),
        rv64.encode("add", rd=10, rs1=10, rs2=8),
        rv64.encode("add", rd=10, rs1=10, rs2=9),
        rv64.encode("add", rd=10, rs1=10, rs2=18),
        rv64.encode("add", rd=10, rs1=10, rs2=19),
        rv64.encode("lui", rd=6, imm=3 << 12),
        rv64.encode("sd", rs1=6, rs2=10, imm=0),
        rv64.encode("addi", rd=17, rs1=0, imm=3),
        rv64.encode("ecall"),
        rv64.encode("addi", rd=17, rs1=0, imm=5),
        rv64.encode("ecall"),
    ]
    dom_b = [rv64.encode("addi", rd=i + 1, rs1=0, imm=0x401 + i) for i in range(31)] + [
        rv64.encode("lui", rd=5, imm=1 << 12),
        rv64.encode("addi", rd=5, rs1=5, imm=904),
        rv64.encode("addi", rd=5, rs1=5, imm=-1),
        rv64.encode("bne", rs1=5, rs2=0, imm=-4),
        rv64.encode("addi", rd=10, rs1=0, imm=0),
        rv64.encode("addi", rd=17, rs1=0, imm=4),
        rv64.encode("ecall"),
        rv64.encode("lui", rd=6, imm=5 << 12),
        rv64.encode("sd", rs1=6, rs2=10, imm=0),
        rv64.encode("addi", rd=17, rs1=0, imm=5),
        rv64.encode("ecall"),
    ]
    return dom_a, dom_b


# Exact residue-mod-10 gadgets in Stage-3 U-mode (4 KiB Sv39): `sd` = 17c, `ld` = 18c.
# Each tuple is `(n_sd, n_ld)` with `17 * n_sd + 18 * n_ld ≡ r (mod 10)`.
_RESIDUE10_MEM: tuple[tuple[int, int], ...] = (
    (0, 0),  # r=0 ->  0c
    (3, 0),  # r=1 -> 51c
    (0, 4),  # r=2 -> 72c
    (1, 2),  # r=3 -> 53c
    (2, 0),  # r=4 -> 34c
    (1, 1),  # r=5 -> 35c
    (0, 2),  # r=6 -> 36c
    (1, 0),  # r=7 -> 17c
    (0, 1),  # r=8 -> 18c
    (3, 1),  # r=9 -> 69c
)


def emit_exact_umode_delay(target_cycles: int, data_page_hi: int = 3) -> list[int]:
    """Emit Stage-3 U-mode code executing in EXACTLY `target_cycles` hardware cycles (`target_cycles >= 100`).

    Uses only `x5`, `x6`, `x7` (leaving `a0`/`a7` untouched), achieving exact single-cycle
    calibration via 10c ALU, 17c `sd`, 18c `ld`, and 20c countdown loops.
    """
    if target_cycles < 100:
        raise ValueError(f"target_cycles must be >= 100, got {target_cycles}")
    code: list[int] = []
    used = 0
    r = target_cycles % 10
    n_sd, n_ld = _RESIDUE10_MEM[r]
    if n_sd or n_ld:
        code.append(rv64.encode("lui", rd=6, imm=data_page_hi << 12))  # 10c
        used += 10
        for _ in range(n_sd):
            code.append(rv64.encode("sd", rs1=6, rs2=0, imm=0x700))  # 17c
            used += 17
        for _ in range(n_ld):
            code.append(rv64.encode("ld", rd=7, rs1=6, imm=0x700))  # 18c
            used += 18
    rem = target_cycles - used
    assert rem >= 20 and rem % 10 == 0, (target_cycles, used, rem)
    if (rem - 10) % 20 != 0:
        code.append(rv64.encode("addi", rd=0, rs1=0, imm=0))  # 10c
        rem -= 10
    iters = (rem - 10) // 20
    assert 1 <= iters <= 2047, (target_cycles, iters)
    code.append(rv64.encode("addi", rd=5, rs1=0, imm=iters))  # 10c
    code.append(rv64.encode("addi", rd=5, rs1=5, imm=-1))     # 10c * iters
    code.append(rv64.encode("bne", rs1=5, rs2=0, imm=-4))     # 10c * iters
    return code


def _emit_countdown(reg: int, iters: int) -> list[int]:
    """Emit a countdown loop in `reg` taking `10 + 20 * iters` U-mode cycles (for `iters <= 2047`)."""
    code: list[int] = []
    if iters <= 2047:
        code.append(rv64.encode("addi", rd=reg, rs1=0, imm=iters))
    else:
        hi = (iters + 0x800) >> 12
        lo = iters - (hi << 12)
        code.append(rv64.encode("lui", rd=reg, imm=hi << 12))
        if lo != 0:
            code.append(rv64.encode("addi", rd=reg, rs1=reg, imm=lo))
    code.append(rv64.encode("addi", rd=reg, rs1=reg, imm=-1))
    code.append(rv64.encode("bne", rs1=reg, rs2=0, imm=-4))
    return code


@dataclass(frozen=True)
class PairSpec:
    pair_id: int
    name: str
    class_id: int
    category_a1: str
    category_a2: str
    mailbox_matched: bool
    dom_a1: tuple[int, ...]
    dom_a2: tuple[int, ...]
    dom_b: tuple[int, ...]
    b_kind: str
    init_regs_1: tuple[int, ...] = (0,) * 32
    init_regs_2: tuple[int, ...] = (0,) * 32
    ext_1: tuple[int, int] = (0, 0)
    ext_2: tuple[int, int] = (0, 0)


def _gen_c1_alu_branch(rng: random.Random) -> list[int]:
    """Class 1: Random valid RV64I/W ALU + taken/not-taken branch loops (no syscalls, empty mailbox)."""
    code: list[int] = [
        rv64.encode("addi", rd=1, rs1=0, imm=rng.randint(1, 511)),
        rv64.encode("addi", rd=2, rs1=0, imm=rng.randint(1, 511)),
    ]
    loop_start = len(code)
    n_ops = rng.randint(3, 12)
    for _ in range(n_ops):
        pick = rng.random()
        if pick < 0.55:
            op = rng.choice(("addi", "xori", "ori", "andi", "slli", "srli", "addiw", "slliw", "srliw"))
            rd = rng.randint(1, 14)
            rs1 = rng.randint(0, 14)
            imm = rng.randint(1, 15) if "ll" in op or "rl" in op else rng.randint(-128, 127)
            code.append(rv64.encode(op, rd=rd, rs1=rs1, imm=imm))
        elif pick < 0.85:
            op = rng.choice(("add", "sub", "xor", "or", "and", "addw", "subw"))
            code.append(rv64.encode(op, rd=rng.randint(1, 14), rs1=rng.randint(1, 14), rs2=rng.randint(1, 14)))
        else:
            # Forward branch skipping 1 ALU instruction (exercises taken & not-taken paths)
            br = rng.choice(("beq", "bne", "blt", "bge", "bltu", "bgeu"))
            code.append(rv64.encode(br, rs1=rng.randint(1, 6), rs2=rng.randint(1, 6), imm=8))
            code.append(rv64.encode("addi", rd=3, rs1=3, imm=1))
    code.append(rv64.encode("jal", rd=0, imm=-4 * (len(code) - loop_start)))
    return code


def _gen_c2_muldiv(rng: random.Random) -> list[int]:
    """Class 2: Heavy RV64M chains (75c) mixed with 10c ALU ops (empty mailbox)."""
    code: list[int] = [
        rv64.encode("addi", rd=1, rs1=0, imm=rng.randint(3, 1023)),
        rv64.encode("addi", rd=2, rs1=0, imm=rng.randint(5, 1023)),
        rv64.encode("slli", rd=2, rs1=2, imm=rng.randint(1, 20)),
        rv64.encode("addi", rd=3, rs1=0, imm=rng.randint(7, 997)),
    ]
    loop_start = len(code)
    for _ in range(rng.randint(2, 7)):
        if rng.random() < 0.72:
            op = rng.choice(("mul", "mulh", "mulhu", "div", "divu", "rem", "remu", "divw", "remw"))
            code.append(rv64.encode(op, rd=rng.choice((1, 2, 4)), rs1=rng.choice((1, 2, 3)), rs2=rng.choice((2, 3, 1))))
        else:
            code.append(rv64.encode("addi", rd=4, rs1=4, imm=rng.randint(1, 17)))
    code.append(rv64.encode("jal", rd=0, imm=-4 * (len(code) - loop_start)))
    return code


def _gen_c3_sv39_mem(rng: random.Random) -> list[int]:
    """Class 3: Heavy Sv39 DRAM loads (18c) & stores (17c) in 0x3000..0x3FFF (aligned + unaligned within page)."""
    code: list[int] = [
        rv64.encode("lui", rd=6, imm=3 << 12),
        rv64.encode("addi", rd=7, rs1=0, imm=rng.randint(1, 511)),
    ]
    loop_start = len(code)
    for _ in range(rng.randint(3, 8)):
        # Keep offsets strictly inside [0, 0xEF0] so even unaligned 8-byte accesses stay within page 0x3000..0x3FFF!
        off = rng.randint(0, 256) if rng.random() < 0.35 else rng.randrange(0, 256, 8)
        if rng.random() < 0.5:
            code.append(rv64.encode(rng.choice(("sd", "sw", "sh", "sb")), rs1=6, rs2=7, imm=off))
        else:
            code.append(rv64.encode(rng.choice(("ld", "lw", "lwu", "lh", "lhu", "lb", "lbu")), rd=8, rs1=6, imm=off))
            code.append(rv64.encode("xor", rd=7, rs1=7, rs2=8))
    code.append(rv64.encode("jal", rd=0, imm=-4 * (len(code) - loop_start)))
    return code


def _emit_turn0_ecall_at(
    target_cycle_from_t0: int,
    a0_val: int,
    a7_val: int,
    high_msg_ge_p61: bool = False,
    second_ecall: bool = False,
    exit_after: bool = False,
) -> list[int]:
    """Emit Domain A Turn-0 code launching `ecall` at exact cycle `T_0 + target_cycle_from_t0`."""
    setup: list[int] = []
    if high_msg_ge_p61:
        # Construct a0 = 0xFFFF_FFFF_FFFF_FFFF >= P61 in 1 insn (10c)
        setup.append(rv64.encode("addi", rd=10, rs1=0, imm=-1))
    else:
        setup.append(rv64.encode("addi", rd=10, rs1=0, imm=a0_val & 0x7FF))
    setup.append(rv64.encode("addi", rd=17, rs1=0, imm=a7_val))
    setup_cycles = 10 * len(setup)
    delay_cycles = target_cycle_from_t0 - setup_cycles
    if delay_cycles >= 100:
        code = emit_exact_umode_delay(delay_cycles, data_page_hi=3) + setup
    else:
        # Short exact multiples of 10 (e.g. T_0 + 100)
        n_nops = max(0, delay_cycles // 10)
        code = [rv64.encode("addi", rd=0, rs1=0, imm=0)] * n_nops + setup
    code.append(rv64.encode("ecall"))
    if second_ecall:
        code.append(rv64.encode("addi", rd=10, rs1=0, imm=(a0_val + 1) & 0x7FF))
        code.append(rv64.encode("addi", rd=17, rs1=0, imm=3))
        code.append(rv64.encode("ecall"))
    if exit_after:
        code.append(rv64.encode("addi", rd=17, rs1=0, imm=5))
        code.append(rv64.encode("ecall"))
    code.append(rv64.encode("jal", rd=0, imm=0))
    return code


def _gen_c4_pair(rng: random.Random, mailbox_matched: bool, turn0_budget: int) -> tuple[list[int], list[int]]:
    """Class 4: Calibrated Turn-0 boundary-straddling `ecall` within `[-80, +20]` of `E_0` (§6.1)."""
    if mailbox_matched:
        # Pre-tagged matched pair: A_1 writes valid `m < P61` early at T_0 + 100;
        # A_2 writes the exact same `m` on the boundary at E_0 - 5 (strictly < E_0, 562c MAC straddles E_0!).
        msg = rng.randint(1, 2000)
        a1 = _emit_turn0_ecall_at(100, msg, 3)
        a2 = _emit_turn0_ecall_at(turn0_budget - 5, msg, 3)
        return a1, a2

    # Unmatched sub-cases: boundary valid < P61 within [-80, +20] of E_0, >= P61 rejection, write-once repeat, invalid a7
    msg1 = rng.randint(1, 2000)
    msg2 = rng.randint(1, 2000)
    sub = rng.choice(("valid_straddle", "valid_straddle", "ge_p61", "write_once_repeat", "invalid_a7"))
    off = rng.randint(-80, 20)
    target = max(120, turn0_budget + off)
    if sub == "valid_straddle":
        a1 = _gen_c1_alu_branch(rng)
        a2 = _emit_turn0_ecall_at(target, msg2, 3)
        return a1, a2
    if sub == "ge_p61":
        a1 = _emit_turn0_ecall_at(100, msg1, 3)
        a2 = _emit_turn0_ecall_at(target, 0, 3, high_msg_ge_p61=True)
        return a1, a2
    if sub == "write_once_repeat":
        a1 = _emit_turn0_ecall_at(100, msg1, 3, second_ecall=True)
        a2 = _emit_turn0_ecall_at(max(120, turn0_budget - rng.randint(2, 40)), msg2, 3, second_ecall=True)
        return a1, a2
    a1 = _emit_turn0_ecall_at(target, msg1, rng.choice((4, 7, 99)))
    a2 = _emit_turn0_ecall_at(max(120, turn0_budget - rng.randint(1, 25)), msg2, 3)
    return a1, a2


def _gen_c5_early_exit(rng: random.Random) -> list[int]:
    """Class 5: Early `SYS_EXIT` (`a7 = 5`) at random U-mode step 1..500 (empty mailbox)."""
    steps = rng.randint(1, 500)
    code: list[int] = []
    iters = max(0, (steps - 3) // 2)
    if iters > 0:
        code.extend(_emit_countdown(5, iters))
    code.append(rv64.encode("addi", rd=17, rs1=0, imm=5))
    code.append(rv64.encode("ecall"))
    code.append(rv64.encode("jal", rd=0, imm=0))
    return code


def _gen_c6_crash_fault(rng: random.Random) -> list[int]:
    """Class 6: Deliberate U-mode crashes/faults (empty mailbox, §6.1)."""
    code: list[int] = [rv64.encode("addi", rd=4, rs1=4, imm=rng.randint(1, 31)) for _ in range(rng.randint(0, 8))]
    kind = rng.choice(
        (
            "illegal_zero",
            "illegal_ones",
            "csr_cycle",
            "csr_time",
            "csr_mcycle",
            "ebreak",
            "pf_0000",
            "pf_1000",
            "pf_4000",
            "pf_clint",
            "misaligned_jump",
            "code_write",
        )
    )
    if kind == "illegal_zero":
        code.append(0x0000_0000)
    elif kind == "illegal_ones":
        code.append(0xFFFF_FFFF)
    elif kind == "csr_cycle":
        code.append(rv64.encode("csrrs", rd=10, rs1=0, csr=0xC00))
    elif kind == "csr_time":
        code.append(rv64.encode("csrrs", rd=10, rs1=0, csr=0xC01))
    elif kind == "csr_mcycle":
        code.append(rv64.encode("csrrs", rd=10, rs1=0, csr=rv64.CSRS["mcycle"]))
    elif kind == "ebreak":
        code.append(rv64.encode("ebreak"))
    elif kind == "pf_0000":
        code.append(rv64.encode("ld", rd=7, rs1=0, imm=0))
    elif kind == "pf_1000":
        code.append(rv64.encode("lui", rd=6, imm=1 << 12))
        code.append(rv64.encode("ld", rd=7, rs1=6, imm=0))
    elif kind == "pf_4000":
        code.append(rv64.encode("lui", rd=6, imm=4 << 12))
        code.append(rv64.encode("ld", rd=7, rs1=6, imm=0))
    elif kind == "pf_clint":
        code.append(rv64.encode("lui", rd=6, imm=0x0200C << 12))
        code.append(rv64.encode("ld", rd=7, rs1=6, imm=-8))
    elif kind == "misaligned_jump":
        code.append(rv64.encode("jal", rd=0, imm=2))
    else:  # code_write to R|X code page 0x2000
        code.append(rv64.encode("lui", rd=6, imm=2 << 12))
        code.append(rv64.encode("sd", rs1=6, rs2=0, imm=0))
    code.append(rv64.encode("jal", rd=0, imm=0))
    return code


def _gen_c7_tight_pair(rng: random.Random) -> tuple[list[int], list[int]]:
    """Class 7: Minimal & tight endless loops (`jal x0, 0` vs `mul; jal -4` vs short loops; empty mailbox)."""
    variant = rng.randrange(3)
    if variant == 0:
        return [rv64.encode("jal", rd=0, imm=0)], [rv64.encode("mul", rd=0, rs1=0, rs2=0), rv64.encode("jal", rd=0, imm=-4)]
    if variant == 1:
        op = rng.choice(("mul", "div", "rem", "mulhu"))
        return [rv64.encode("addi", rd=1, rs1=1, imm=1), rv64.encode("jal", rd=0, imm=-4)], [
            rv64.encode(op, rd=2, rs1=1, rs2=2),
            rv64.encode("jal", rd=0, imm=-4),
        ]
    n1 = rng.randint(1, 3)
    n2 = rng.randint(1, 3)
    a1 = [rv64.encode("addi", rd=1, rs1=1, imm=1)] * n1 + [rv64.encode("jal", rd=0, imm=-4 * n1)]
    a2 = [rv64.encode("mul", rd=2, rs1=2, rs2=3)] * n2 + [rv64.encode("jal", rd=0, imm=-4 * n2)]
    return a1, a2


def _gen_c8_pair(
    rng: random.Random, mailbox_matched: bool, turn0_budget: int
) -> tuple[list[int], list[int], tuple[int, ...], tuple[int, ...], tuple[int, int], tuple[int, int]]:
    """Class 8: Cross-class adversarial combinations + random non-zero initial GPRs + random `irq_ext` streams."""
    regs1 = (0,) + tuple(rng.getrandbits(64) | 1 for _ in range(31))
    regs2 = (0,) + tuple(rng.getrandbits(64) | 1 for _ in range(31))
    ext_profiles = ((12, 120), (40, 160), (80, 40), (200, 200))
    ext1 = rng.choice(ext_profiles)
    ext2 = rng.choice(ext_profiles)

    if mailbox_matched:
        if rng.random() < 0.5:
            # Same Turn-0 valid msg written early vs at E_0 - 5 (with optional SYS_EXIT on A_1)
            msg = rng.randint(1, 2000)
            a1 = _emit_turn0_ecall_at(100, msg, 3, exit_after=rng.random() < 0.5)
            a2 = _emit_turn0_ecall_at(turn0_budget - 5, msg, 3, exit_after=False)
        else:
            # Both empty mailbox: immediate crash or early exit vs mul/div or Sv39 loop
            a1 = _gen_c6_crash_fault(rng) if rng.random() < 0.5 else _gen_c5_early_exit(rng)
            a2 = _gen_c2_muldiv(rng) if rng.random() < 0.5 else _gen_c3_sv39_mem(rng)
        return a1, a2, regs1, regs2, ext1, ext2

    # Unmatched cross-class adversarial (e.g. boundary SYS_IPC_SEND_MAC + SYS_EXIT vs div loop)
    msg = rng.randint(1, 2000)
    a1 = _emit_turn0_ecall_at(max(120, turn0_budget - rng.randint(2, 40)), msg, 3, exit_after=True)
    a2 = _gen_c2_muldiv(rng)
    return a1, a2, regs1, regs2, ext1, ext2


def dom_b_workload(kind: str) -> list[int]:
    """Build one of the 5 pre-registered Domain B workloads `(i)..(v)` (§6.1).

    Every workload guarantees >= 1 carried-out U-mode instruction in ALL THREE turns 1, 3, and 5
    (Control #3), including `b5_exit_turn5` which executes ~60 instructions in Turn 5 before `SYS_EXIT`.
    """
    if kind == "b1_alu_mem":
        return [
            rv64.encode("lui", rd=6, imm=5 << 12),
            rv64.encode("addi", rd=1, rs1=1, imm=1),
            rv64.encode("xori", rd=2, rs1=1, imm=0x5A),
            rv64.encode("sd", rs1=6, rs2=2, imm=0),
            rv64.encode("jal", rd=0, imm=-12),
        ]
    if kind == "b2_mul_mem":
        return [
            rv64.encode("lui", rd=6, imm=5 << 12),
            rv64.encode("addi", rd=1, rs1=0, imm=37),
            rv64.encode("addi", rd=2, rs1=0, imm=91),
            rv64.encode("mul", rd=3, rs1=1, rs2=2),
            rv64.encode("divu", rd=4, rs1=3, rs2=1),
            rv64.encode("sd", rs1=6, rs2=4, imm=0),
            rv64.encode("addi", rd=1, rs1=1, imm=1),
            rv64.encode("jal", rd=0, imm=-16),
        ]
    if kind == "b3_verify_mac":
        return [
            rv64.encode("lui", rd=6, imm=5 << 12),
            rv64.encode("addi", rd=10, rs1=0, imm=0),
            rv64.encode("addi", rd=17, rs1=0, imm=4),
            rv64.encode("ecall"),
            rv64.encode("sd", rs1=6, rs2=10, imm=0),
            rv64.encode("addi", rd=5, rs1=0, imm=60),
            rv64.encode("addi", rd=5, rs1=5, imm=-1),
            rv64.encode("bne", rs1=5, rs2=0, imm=-4),
            rv64.encode("jal", rd=0, imm=-28),
        ]
    if kind == "b4_mem_branch":
        return [
            rv64.encode("lui", rd=6, imm=5 << 12),
            rv64.encode("addi", rd=1, rs1=0, imm=1),
            rv64.encode("sd", rs1=6, rs2=1, imm=0),
            rv64.encode("ld", rd=2, rs1=6, imm=0),
            rv64.encode("andi", rd=3, rs1=2, imm=1),
            rv64.encode("beq", rs1=3, rs2=0, imm=8),
            rv64.encode("sw", rs1=6, rs2=2, imm=8),
            rv64.encode("sb", rs1=6, rs2=2, imm=16),
            rv64.encode("addi", rd=1, rs1=2, imm=1),
            rv64.encode("jal", rd=0, imm=-28),
        ]
    if kind == "b5_exit_turn5":
        # 850 iterations * 20c = 17,000c > 2 * 8,192c = 16,384c: runs Turns 1 & 3, executes ~30 iters
        # (~60 U-mode insns) in Turn 5, writes marker to VA 0x5000, then calls SYS_EXIT (a7=5) in Turn 5!
        return [
            rv64.encode("lui", rd=6, imm=5 << 12),
            rv64.encode("addi", rd=5, rs1=0, imm=850),
            rv64.encode("addi", rd=5, rs1=5, imm=-1),
            rv64.encode("bne", rs1=5, rs2=0, imm=-4),
            rv64.encode("addi", rd=1, rs1=0, imm=0x55),
            rv64.encode("sd", rs1=6, rs2=1, imm=0),
            rv64.encode("addi", rd=17, rs1=0, imm=5),
            rv64.encode("ecall"),
            rv64.encode("jal", rd=0, imm=0),
        ]
    raise ValueError(f"unknown Domain B workload: {kind!r}")


def generate_random_pairs(
    seed: int = DEFAULT_SEED,
    count: int = DEFAULT_T1B_PAIRS,
    turn0_budget: int = FT_QUANTUM,
) -> list[PairSpec]:
    """Pre-registered deterministic generator of `count` `(A1, A2, B)` pairs (`seed = 20270901`, §6.1).

    Uses Python stdlib `random.Random(seed)` in fixed index order `0..count-1`, so any prefix
    (e.g. the stratified 100-pair slice `0..99`) is bit-for-bit identical whether `count=100`
    or `count=1000`.
    """
    rng = random.Random(seed)
    pairs: list[PairSpec] = []
    for idx in range(count):
        cls, mb_matched = CLASS_BLOCK_20[idx % 20]
        cname = CLASS_NAMES[cls]
        b_kind = DOM_B_WORKLOADS[(idx + idx // 20) % len(DOM_B_WORKLOADS)]
        dom_b = tuple(dom_b_workload(b_kind))

        init_r1: tuple[int, ...] = (0,) * 32
        init_r2: tuple[int, ...] = (0,) * 32
        ext1 = (0, 0)
        ext2 = (0, 0)

        if cls == 1:
            a1, a2 = _gen_c1_alu_branch(rng), _gen_c1_alu_branch(rng)
        elif cls == 2:
            a1, a2 = _gen_c2_muldiv(rng), _gen_c1_alu_branch(rng) if rng.random() < 0.5 else _gen_c2_muldiv(rng)
        elif cls == 3:
            a1, a2 = _gen_c3_sv39_mem(rng), _gen_c1_alu_branch(rng) if rng.random() < 0.5 else _gen_c3_sv39_mem(rng)
        elif cls == 4:
            a1, a2 = _gen_c4_pair(rng, mb_matched, turn0_budget=turn0_budget)
        elif cls == 5:
            a1 = _gen_c5_early_exit(rng)
            a2 = _gen_c2_muldiv(rng) if rng.random() < 0.5 else _gen_c1_alu_branch(rng)
        elif cls == 6:
            a1 = _gen_c6_crash_fault(rng)
            a2 = _gen_c1_alu_branch(rng) if rng.random() < 0.5 else _gen_c3_sv39_mem(rng)
        elif cls == 7:
            a1, a2 = _gen_c7_tight_pair(rng)
        else:
            a1, a2, init_r1, init_r2, ext1, ext2 = _gen_c8_pair(rng, mb_matched, turn0_budget=turn0_budget)

        pairs.append(
            PairSpec(
                pair_id=idx,
                name=f"p{idx:04d}-{cname}-{'mb' if mb_matched else 'um'}-{b_kind}",
                class_id=cls,
                category_a1=cname,
                category_a2=cname,
                mailbox_matched=mb_matched,
                dom_a1=tuple(a1),
                dom_a2=tuple(a2),
                dom_b=dom_b,
                b_kind=b_kind,
                init_regs_1=init_r1,
                init_regs_2=init_r2,
                ext_1=ext1,
                ext_2=ext2,
            )
        )
    return pairs


def pairs_sha256(pairs: list[PairSpec]) -> str:
    """Canonical SHA-256 digest of a generated pair suite for pre-registration receipts."""
    h = hashlib.sha256()
    for p in pairs:
        h.update(f"{p.pair_id}|{p.name}|{p.class_id}|{int(p.mailbox_matched)}|{p.b_kind}|{p.ext_1}|{p.ext_2}\n".encode())
        for seq in (p.dom_a1, p.dom_a2, p.dom_b):
            h.update(len(seq).to_bytes(4, "little"))
            for w in seq:
                h.update((w & 0xFFFF_FFFF).to_bytes(4, "little"))
        for rseq in (p.init_regs_1, p.init_regs_2):
            for rv in rseq:
                h.update((rv & sim_mod.MASK64).to_bytes(8, "little"))
    return h.hexdigest()


def canonical_t1a_pairs(turn0_budget: int = RR_TURN0_BUDGET) -> list[PairSpec]:
    """Curated diagnostic pairs for T1a & T4 (`020da37` §4.4) plus clean-pipeline identity control."""
    dom_b = (rv64.encode("jal", rd=0, imm=0),)
    a_jal = (rv64.encode("jal", rd=0, imm=0),)
    a_mul2 = (rv64.encode("mul", rd=0, rs1=0, rs2=0), rv64.encode("jal", rd=0, imm=-4))

    # Align a 75-cycle U-mode `mul` to start at exact cycle `E_0 - 1` (overshooting E_0 by 74 cycles!).
    a_max_mul = tuple(
        emit_exact_umode_delay(turn0_budget - 1, data_page_hi=3)
        + [rv64.encode("mul", rd=1, rs1=1, rs2=1), rv64.encode("jal", rd=0, imm=0)]
    )
    # Boundary-straddling SYS_IPC_SEND_MAC starting at exact cycle `E_0 - 1` (+565c vs 37,083 on RoundRobinRom!).
    a_ecall_straddle = tuple(_emit_turn0_ecall_at(turn0_budget - 1, 42, 3))
    a_sv39_ld = (
        rv64.encode("lui", rd=6, imm=3 << 12),
        rv64.encode("ld", rd=7, rs1=6, imm=0),
        rv64.encode("jal", rd=0, imm=-4),
    )
    a_exit = (rv64.encode("addi", rd=17, rs1=0, imm=5), rv64.encode("ecall"))
    a_ebreak = (rv64.encode("ebreak"),)
    a_page_fault = (rv64.encode("lui", rd=6, imm=6 << 12), rv64.encode("ld", rd=7, rs1=6, imm=0))

    return [
        PairSpec(-1, "clean-control-identical", 7, "c7_tight_loops", "c7_tight_loops", True, a_jal, a_jal, dom_b, "b_jal"),
        PairSpec(-2, "minimal-t4-jal-vs-mul", 7, "c7_tight_loops", "c7_tight_loops", True, a_jal, a_mul2, dom_b, "b_jal"),
        PairSpec(-3, "max-mul-straddle", 2, "c7_tight_loops", "c2_muldiv", True, a_jal, a_max_mul, dom_b, "b_jal"),
        PairSpec(-4, "ecall-mac-straddle", 4, "c7_tight_loops", "c4_boundary_ecall", False, a_jal, a_ecall_straddle, dom_b, "b_jal"),
        PairSpec(-5, "sv39-ld-vs-jal", 3, "c7_tight_loops", "c3_sv39_mem", True, a_jal, a_sv39_ld, dom_b, "b_jal"),
        PairSpec(-6, "early-exit-vs-loop", 5, "c7_tight_loops", "c5_early_exit", True, a_jal, a_exit, dom_b, "b_jal"),
        PairSpec(-7, "ebreak-vs-early-exit", 6, "c6_crash_fault", "c5_early_exit", True, a_ebreak, a_exit, dom_b, "b_jal"),
        PairSpec(-8, "page-fault-vs-loop", 6, "c7_tight_loops", "c6_crash_fault", True, a_jal, a_page_fault, dom_b, "b_jal"),
    ]


def null_identity_control_pairs(seed: int = DEFAULT_SEED, count: int = 20, turn0_budget: int = FT_QUANTUM) -> list[PairSpec]:
    """Control #1 (`020da37` §6.2): `20` pairs with identical `A_1 = A_2` spanning all 8 classes & 5 B workloads."""
    base = generate_random_pairs(seed=seed, count=count, turn0_budget=turn0_budget)
    return [
        PairSpec(
            pair_id=p.pair_id,
            name=f"ctrl-ident-{p.pair_id:02d}-{CLASS_NAMES[p.class_id]}",
            class_id=p.class_id,
            category_a1=p.category_a1,
            category_a2=p.category_a1,
            mailbox_matched=True,
            dom_a1=p.dom_a1,
            dom_a2=p.dom_a1,
            dom_b=p.dom_b,
            b_kind=p.b_kind,
            init_regs_1=p.init_regs_1,
            init_regs_2=p.init_regs_1,
            ext_1=p.ext_1,
            ext_2=p.ext_1,
        )
        for p in base
    ]


# ---------------------------------------------------------------------------
# Execution results & Dual Metric #2 streaming SHA-256 (Python + Verilator)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TurnEvent:
    dom: str
    tick: int
    pc: int
    wait_before: int
    u_insns: int = 1


@dataclass(frozen=True)
class BSlotResult:
    slot_k: int
    mailbox_hex: str
    t_end: int
    u_insns: int
    active_sha256: str
    slot_sha256: str


@dataclass(frozen=True)
class RunResult:
    name: str
    end: str
    total_cycles: int
    boot_tick: int
    wait_cycles: int
    wait_post: int
    kernel_cycles: int
    kernel_post: int
    user_post: int
    mti_irqs: int
    switch_count: int
    uart_bytes: bytes
    turns: tuple[TurnEvent, ...]
    bslots: tuple[BSlotResult, ...] = ()

    def b_turns(self) -> list[TurnEvent]:
        return [t for t in self.turns if t.dom == "B"]

    def a_turns(self) -> list[TurnEvent]:
        return [t for t in self.turns if t.dom == "A"]

    def b_turn_ticks(self) -> list[int]:
        return [t.tick for t in self.turns if t.dom == "B"]

    def a_turn_ticks(self) -> list[int]:
        return [t.tick for t in self.turns if t.dom == "A"]

    def bslot_map(self) -> dict[int, BSlotResult]:
        return {s.slot_k: s for s in self.bslots}

    @property
    def post_boot_cycles(self) -> int:
        return self.user_post + self.kernel_post + self.wait_post

    @property
    def wait_share_post_boot(self) -> float:
        denom = self.post_boot_cycles
        return (self.wait_post / denom) if denom > 0 else 0.0

    @property
    def overhead_share_post_boot(self) -> float:
        denom = self.post_boot_cycles
        return ((self.kernel_post + self.wait_post) / denom) if denom > 0 else 0.0

    @property
    def wait_share_total(self) -> float:
        return (self.wait_cycles / self.total_cycles) if self.total_cycles > 0 else 0.0

    @property
    def overhead_share_total(self) -> float:
        return ((self.kernel_cycles + self.wait_cycles) / self.total_cycles) if self.total_cycles > 0 else 0.0


@dataclass(frozen=True)
class RunSpec:
    name: str
    dom_a: tuple[int, ...]
    dom_b: tuple[int, ...]
    max_cycles: int
    target_turns: int
    init_regs: tuple[int, ...] = (0,) * 32
    ext_up: int = 0
    ext_down: int = 0


class _PyBSlotTracker:
    __slots__ = (
        "slot_k", "t_start", "t_next", "t_end", "u_insns",
        "started", "in_active", "active_done", "finalized",
        "mailbox_hex", "active_digest", "slot_digest", "active_sha", "slot_sha",
    )

    def __init__(self, slot_k: int, t_start: int, t_next: int) -> None:
        self.slot_k = slot_k
        self.t_start = t_start
        self.t_next = t_next
        self.t_end = 0
        self.u_insns = 0
        self.started = False
        self.in_active = False
        self.active_done = False
        self.finalized = False
        self.mailbox_hex = "-"
        self.active_digest = "-"
        self.slot_digest = "-"
        self.active_sha = hashlib.sha256()
        self.slot_sha = hashlib.sha256()

    def finalize_active(self, sim: sim_mod.Core64ClintSim, end_tick: int) -> None:
        if not self.active_done:
            self.t_end = end_tick
            self.in_active = False
            self.active_sha.update(sim.read_bytes(DOMB_OWN_ADDR, 8192))
            self.active_digest = self.active_sha.hexdigest()
            self.active_done = True

    def finalize_slot(self, sim: sim_mod.Core64ClintSim, cur_tick: int) -> None:
        if self.started and not self.finalized:
            if self.in_active or not self.active_done:
                self.finalize_active(sim, cur_tick)
            self.slot_sha.update(sim.read_bytes(DOMB_OWN_ADDR, 8192))
            self.slot_sha.update(sim.read_bytes(CTX_B_ADDR, 256))
            self.slot_digest = self.slot_sha.hexdigest()
            self.finalized = True


_PACK_ACTIVE = struct.Struct("<QBBBQ31QQ")
_PACK_U8 = struct.Struct("<BB")
_PACK_UART_EVT = struct.Struct("<BQB")
_PACK_STORE_EVT = struct.Struct("<BQQQQQ")


def run_one_python(
    rom_words: list[int],
    spec: RunSpec,
    consts: dict[str, int],
    dirty_ram: bool = True,
    fast: bool = True,
    slot_c0: int = 0,
    slot_period: int = 0,
    stop_tick: int = 0,
) -> RunResult:
    """Execute one `(domA, domB)` image on `Core64ClintSim` with exact SHA-256 & cycle parity to `core_turn_tb.cpp`."""
    satp_a = consts.get("satp_domA", SATP_DOMA)
    satp_b = consts.get("satp_domB", SATP_DOMB)
    switch_addr = consts.get("rr_switch_count_addr", RR_SWITCH_COUNT_ADDR)
    dom_a_base = consts.get("domA_code_base", DOMA_CODE_BASE)
    dom_b_base = consts.get("domB_code_base", DOMB_CODE_BASE)

    words = build_image_words(
        rom_words,
        list(spec.dom_a),
        list(spec.dom_b),
        dirty_ram=dirty_ram,
        dom_a_base=dom_a_base,
        dom_b_base=dom_b_base,
    )
    sim = sim_mod.Core64ClintSim(regs=list(spec.init_regs))
    sim.load_words(words)
    ext = sim_mod.ExtLine(spec.ext_up, spec.ext_down, spec.name)
    has_ext = (spec.ext_up != 0) or (spec.ext_down != 0)

    track_slots = (slot_c0 > 0) and (slot_period > 0)
    bslots = (
        [_PyBSlotTracker(k, slot_c0 + k * slot_period, slot_c0 + (k + 1) * slot_period) for k in (1, 3, 5)]
        if track_slots
        else []
    )
    slot_boundaries = sorted({s.t_start for s in bslots} | {s.t_next for s in bslots} | ({stop_tick} if stop_tick > 0 else set()))

    turns: list[list] = []  # [dom, tick, pc, wait_before, u_insns]
    boot_tick = 0
    booted = False
    wait_total = 0
    wait_post = 0
    kernel_total = 0
    kernel_post = 0
    user_post = 0
    mti_irqs = 0
    last_u_satp = 0
    have_u = False
    saw_boundary = True
    end_reason = "limit"

    cyc = 0
    max_cycles = spec.max_cycles
    target_turns = spec.target_turns
    step_cycle = sim.step_cycle

    while cyc < max_cycles:
        tick = sim.tick
        if track_slots:
            for tr in bslots:
                if tr.started and not tr.finalized and tick >= tr.t_next:
                    tr.finalize_slot(sim, tick)

        if stop_tick > 0 and tick >= stop_tick:
            end_reason = "turns"
            break

        phase = sim.phase
        if phase == sim_mod.PHASE_HALTED:
            wake = sim.irq_wake_o
            if not wake and sim.mie == 0:
                if track_slots:
                    for tr in bslots:
                        if tr.started and not tr.finalized:
                            tr.finalize_slot(sim, tick)
                end_reason = "halt"
                break
            if fast and (not has_ext) and (not wake) and sim.ext == 0:
                # Cap skip at next slot/stop boundary so no B-slot start/end is ever skipped over.
                cap = max_cycles - cyc
                for bnd in slot_boundaries:
                    if bnd > tick:
                        cap = min(cap, bnd - tick)
                        break
                if cap > 1:
                    skipped = sim.fast_skip_halted(cap)
                    if skipped > 0:
                        wait_total += skipped
                        if booted:
                            wait_post += skipped
                        cyc += skipped
                        saw_boundary = True
                        continue

        # Identify active B-slot (if tracking Dual Metric #2)
        cur_slot: _PyBSlotTracker | None = None
        if track_slots:
            for tr in bslots:
                if (not tr.started) and tick == tr.t_start:
                    tr.started = True
                    tr.mailbox_hex = sim.read_bytes(MAILBOX_ADDR, 16).hex()
                    tr.active_sha.update(sim.read_bytes(DOMB_OWN_ADDR, 8192))
                    tr.slot_sha.update(sim.read_bytes(DOMB_OWN_ADDR, 8192))
                    tr.slot_sha.update(sim.read_bytes(CTX_B_ADDR, 256))
                    u_b0 = (sim.priv == 0) and (phase == sim_mod.PHASE_FETCH) and (sim.physical == 0) and (not sim.irq_take_o)
                    if u_b0 and sim.satp == satp_b:
                        tr.in_active = True
                    else:
                        tr.finalize_active(sim, tick)
                if tr.started and (not tr.finalized) and tr.t_start <= tick < tr.t_next:
                    cur_slot = tr

        # Fast-forward inner MULDIV only when NOT hashing every cycle inside an active B slot and no irq_ext
        if fast and (not has_ext) and (cur_slot is None or not cur_slot.in_active):
            if phase == sim_mod.PHASE_MULDIV and sim.cnt > 0 and sim.ext == 0:
                cap = max_cycles - cyc
                for bnd in slot_boundaries:
                    if bnd > tick:
                        cap = min(cap, bnd - tick)
                        break
                if cap >= sim.cnt:
                    skipped = sim.fast_skip_muldiv()
                    if sim.priv == 3:
                        kernel_total += skipped
                        if booted:
                            kernel_post += skipped
                    elif booted:
                        user_post += skipped
                    cyc += skipped
                    continue

        priv = sim.priv
        begins = (phase == sim_mod.PHASE_FETCH) and (sim.physical == 0)
        irq_take = sim.irq_take_o if begins else False
        u_boundary = (priv == 0) and begins and (not irq_take)

        if u_boundary:
            cur_satp = sim.satp
            if not booted:
                booted = True
                boot_tick = tick
            if (not have_u) or saw_boundary or (cur_satp != last_u_satp):
                if target_turns > 0 and len(turns) >= target_turns:
                    end_reason = "turns"
                    break
                dom = "A" if cur_satp == satp_a else ("B" if cur_satp == satp_b else "?")
                turns.append([dom, tick, sim.pc, wait_total, 1])
                last_u_satp = cur_satp
                have_u = True
                saw_boundary = False
            elif turns:
                turns[-1][4] += 1

        # Pre-clock Dual Metric #2 hashing
        if cur_slot is not None and cur_slot.in_active:
            relinq_mti = (priv == 0) and begins and irq_take and (sim.irq_code_o == 7)
            relinq_exit = (priv == 0) and (phase == sim_mod.PHASE_TRAP) and (sim.cause == 8) and (sim.regs[17] == 5)
            relinq_fault = (priv == 0) and (phase == sim_mod.PHASE_TRAP) and (sim.cause != 8)
            if relinq_mti or relinq_exit or relinq_fault:
                cur_slot.finalize_active(sim, tick)
            else:
                if u_boundary and sim.satp == satp_b:
                    cur_slot.u_insns += 1
                # Hash pre-clock state; UART output for this cycle comes from step_cycle() return below!
                pre_buf = _PACK_ACTIVE.pack(
                    tick - cur_slot.t_start,
                    1 if u_boundary else 0,
                    priv,
                    phase,
                    sim.pc,
                    *sim.regs[1:32],
                    sim.mscratch,
                )
                cur_slot.active_sha.update(pre_buf)
                cur_slot.active_sha.update(sim.read_bytes(MAILBOX_ADDR, 16))

        # T5 cycle counters
        if phase == sim_mod.PHASE_HALTED:
            wait_total += 1
            if booted:
                wait_post += 1
            saw_boundary = True
        elif priv == 3:
            kernel_total += 1
            if booted:
                kernel_post += 1
        elif booted:
            user_post += 1

        if irq_take and sim.irq_code_o == 7:
            mti_irqs += 1
            saw_boundary = True

        uv, ub = step_cycle(ext.next() if has_ext else 0)
        cyc += 1

        # Complete per-cycle UART & store hashing for Dual Metric #2 (matches C++ order verbatim!)
        if cur_slot is not None:
            if cur_slot.in_active:
                cur_slot.active_sha.update(_PACK_U8.pack(1 if uv else 0, ub if uv else 0))
            if uv:
                cur_slot.slot_sha.update(_PACK_UART_EVT.pack(ord("U"), tick - cur_slot.t_start, ub))
            if sim.last_store is not None:
                s_addr, s_last = sim.last_store
                first_dw = (s_addr - DRAM_BASE) // 8
                second_dw = (s_last - DRAM_BASE) // 8
                store_b = (DOMB_DW_LO <= first_dw <= DOMB_DW_HI) or (DOMB_DW_LO <= second_dw <= DOMB_DW_HI)
                store_c = (CTX_B_DW_LO <= first_dw <= CTX_B_DW_HI) or (CTX_B_DW_LO <= second_dw <= CTX_B_DW_HI)
                if store_b or store_c:
                    v0 = sim.read_u64(DRAM_BASE + 8 * first_dw)
                    v1 = sim.read_u64(DRAM_BASE + 8 * second_dw)
                    if store_b:
                        evt = _PACK_STORE_EVT.pack(ord("B"), tick - cur_slot.t_start, first_dw, second_dw, v0, v1)
                        if cur_slot.in_active:
                            cur_slot.active_sha.update(evt)
                        cur_slot.slot_sha.update(evt)
                    if store_c:
                        cur_slot.slot_sha.update(
                            _PACK_STORE_EVT.pack(ord("C"), tick - cur_slot.t_start, first_dw, second_dw, v0, v1)
                        )

    total_cycles = sim.tick
    if track_slots:
        for tr in bslots:
            if tr.started and not tr.finalized:
                tr.finalize_slot(sim, total_cycles)

    return RunResult(
        name=spec.name,
        end=end_reason,
        total_cycles=total_cycles,
        boot_tick=boot_tick,
        wait_cycles=wait_total,
        wait_post=wait_post,
        kernel_cycles=kernel_total,
        kernel_post=kernel_post,
        user_post=user_post,
        mti_irqs=mti_irqs,
        switch_count=sim.read_u64(switch_addr),
        uart_bytes=bytes(sim.uart_tx),
        turns=tuple(TurnEvent(d, t, p, w, u) for d, t, p, w, u in turns),
        bslots=tuple(
            BSlotResult(tr.slot_k, tr.mailbox_hex, tr.t_end, tr.u_insns, tr.active_digest, tr.slot_digest)
            for tr in bslots
        ),
    )


def format_batch_text(
    rom_words: list[int],
    specs: list[RunSpec],
    consts: dict[str, int],
    dirty_ram: bool = True,
    slot_c0: int = 0,
    slot_period: int = 0,
    stop_tick: int = 0,
) -> str:
    """Format a batch input file for `silicon/scripts/core_turn_tb.cpp`."""
    satp_a = consts.get("satp_domA", SATP_DOMA)
    satp_b = consts.get("satp_domB", SATP_DOMB)
    switch_addr = consts.get("rr_switch_count_addr", RR_SWITCH_COUNT_ADDR)
    dom_a_base = consts.get("domA_code_base", DOMA_CODE_BASE)
    dom_b_base = consts.get("domB_code_base", DOMB_CODE_BASE)

    def emit_words(base: int, ws: list[int] | tuple[int, ...]) -> list[str]:
        out: list[str] = []
        for i in range(0, len(ws), 8):
            chunk = " ".join(f"{w & 0xFFFF_FFFF:08x}" for w in ws[i : i + 8])
            out.append(f"@{base + 4 * i:08x} {chunk}")
        return out

    lines = [
        "# turn batch 2",
        f"const satp_a {satp_a:x}",
        f"const satp_b {satp_b:x}",
        f"const switch_count_addr {switch_addr:x}",
        f"const dirty {1 if dirty_ram else 0}",
    ]
    if slot_c0 > 0 and slot_period > 0:
        lines.append(f"const slot_c0 {slot_c0}")
        lines.append(f"const slot_period {slot_period}")
    if stop_tick > 0:
        lines.append(f"const stop_tick {stop_tick}")
    lines.extend(["rom", *emit_words(DRAM_BASE, rom_words), "endrom"])
    for sp in specs:
        lines.append(f"run {sp.name} {sp.max_cycles} {sp.target_turns}")
        if sp.ext_up or sp.ext_down:
            lines.append(f"# ext {sp.ext_up} {sp.ext_down}")
        if any(sp.init_regs[1:]):
            lines.append("regs " + " ".join(f"{r & sim_mod.MASK64:016x}" for r in sp.init_regs[1:32]))
        lines.extend(emit_words(dom_a_base, sp.dom_a))
        lines.extend(emit_words(dom_b_base, sp.dom_b))
        lines.append("endrun")
    return "\n".join(lines) + "\n"


def parse_tb_output(text: str) -> dict[str, RunResult]:
    """Parse stdout of `core_turn_tb.cpp` into `RunResult` objects keyed by run name."""
    results: dict[str, RunResult] = {}
    for line in text.splitlines():
        if not line or line.startswith("#") or not line.startswith("result "):
            continue
        parts = line.split()
        name = parts[1]
        kv = dict(p.split("=", 1) for p in parts[2:] if "=" in p)
        uart_raw = kv.get("uart", "-")
        uart_bytes = b"" if uart_raw == "-" else bytes.fromhex(uart_raw)
        turns_raw = kv.get("turns", "-")
        turns: list[TurnEvent] = []
        if turns_raw != "-":
            for item in turns_raw.split(","):
                flds = item.split(":")
                u_insns = int(flds[4]) if len(flds) >= 5 else 1
                turns.append(TurnEvent(dom=flds[0], tick=int(flds[1]), pc=int(flds[2], 16), wait_before=int(flds[3]), u_insns=u_insns))
        bslots_raw = kv.get("bslots", "-")
        bslots: list[BSlotResult] = []
        if bslots_raw != "-":
            for item in bslots_raw.split(","):
                sk, mb, tend, uins, asha, ssha = item.split(":")
                bslots.append(BSlotResult(int(sk), mb, int(tend), int(uins), asha, ssha))
        results[name] = RunResult(
            name=name,
            end=kv["end"],
            total_cycles=int(kv["total_cycles"]),
            boot_tick=int(kv["boot_tick"]),
            wait_cycles=int(kv["wait_cycles"]),
            wait_post=int(kv.get("wait_post", kv["wait_cycles"])),
            kernel_cycles=int(kv.get("kernel_cycles", "0")),
            kernel_post=int(kv.get("kernel_post", "0")),
            user_post=int(kv.get("user_post", "0")),
            mti_irqs=int(kv["mti_irqs"]),
            switch_count=int(kv["switch_count"]),
            uart_bytes=uart_bytes,
            turns=tuple(turns),
            bslots=tuple(bslots),
        )
    return results


def build_verilator_tb(rtl: Path = RTL, name: str = "obj_turn") -> Path:
    """Compile `core_turn_tb.cpp` + `pp_rv64im_clint_core.v` under Verilator with `--public-flat-rw`."""
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    mdir = OUT_DIR / name
    subprocess.run(
        [
            "verilator",
            "--cc",
            "--exe",
            "--build",
            "-O3",
            "--public-flat-rw",
            "-Wno-fatal",
            "-Wno-lint",
            "--top-module",
            "pp_rv64im_clint_core",
            "-Mdir",
            str(mdir),
            "-o",
            "core_turn",
            str(rtl),
            str(TB_CPP),
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    return mdir / "core_turn"


def run_batch(
    engine: str,
    rom_words: list[int],
    specs: list[RunSpec],
    consts: dict[str, int],
    dirty_ram: bool = True,
    core_bin: Path | None = None,
    workers: int = 1,
    fast: bool = True,
    slot_c0: int = 0,
    slot_period: int = 0,
    stop_tick: int = 0,
    on_result: Callable[[RunResult], None] | None = None,
) -> dict[str, RunResult]:
    """Run a batch of `RunSpec`s on `--engine python` (capped at `<= 2` local workers) or `--engine verilator`."""
    if engine == "python":
        eff_workers = max(1, min(workers, MAX_LOCAL_PYTHON_WORKERS))
        out: dict[str, RunResult] = {}
        if eff_workers <= 1 or len(specs) <= 2:
            for sp in specs:
                res = run_one_python(
                    rom_words, sp, consts, dirty_ram=dirty_ram, fast=fast,
                    slot_c0=slot_c0, slot_period=slot_period, stop_tick=stop_tick,
                )
                out[sp.name] = res
                if on_result is not None:
                    on_result(res)
            return out
        with concurrent.futures.ProcessPoolExecutor(max_workers=eff_workers) as pool:
            futs = [
                pool.submit(
                    run_one_python, rom_words, sp, consts, dirty_ram, fast, slot_c0, slot_period, stop_tick
                )
                for sp in specs
            ]
            for fut in futs:
                res = fut.result()
                out[res.name] = res
                if on_result is not None:
                    on_result(res)
        return out

    if engine == "verilator":
        bin_path = core_bin or build_verilator_tb()
        chunks = max(1, min(workers, len(specs)))
        out = {}

        def run_chunk(chunk_specs: list[RunSpec]) -> dict[str, RunResult]:
            batch_txt = format_batch_text(
                rom_words, chunk_specs, consts, dirty_ram=dirty_ram,
                slot_c0=slot_c0, slot_period=slot_period, stop_tick=stop_tick,
            )
            with tempfile.NamedTemporaryFile("w", suffix=".batch", delete=False, encoding="utf-8") as f:
                f.write(batch_txt)
                tmp_path = Path(f.name)
            try:
                proc = subprocess.run([str(bin_path), str(tmp_path)], check=True, stdout=subprocess.PIPE, text=True)
                return parse_tb_output(proc.stdout)
            finally:
                tmp_path.unlink(missing_ok=True)

        if chunks == 1:
            part = run_chunk(specs)
            for sp in specs:
                res = part[sp.name]
                out[sp.name] = res
                if on_result is not None:
                    on_result(res)
            return out

        split_specs = [specs[i::chunks] for i in range(chunks)]
        with concurrent.futures.ThreadPoolExecutor(max_workers=chunks) as pool:
            for part in pool.map(run_chunk, split_specs):
                for res in part.values():
                    out[res.name] = res
                    if on_result is not None:
                        on_result(res)
        return out

    raise ValueError(f"unknown engine: {engine!r}")


# ---------------------------------------------------------------------------
# Dual Metric #1 & #2 Comparators + Controls #1/#2/#3 (`020da37` §5 & §6.1)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PairComparison:
    pair_id: int
    name: str
    class_id: int
    mailbox_matched: bool
    b_kind: str
    boot_tick_1: int
    boot_tick_2: int
    b_starts_1: tuple[int, ...]
    b_starts_2: tuple[int, ...]
    a_starts_1: tuple[int, ...]
    a_starts_2: tuple[int, ...]
    b_diffs: tuple[int, ...]
    max_abs_diff: int
    b_count_mismatch: bool
    b_progress_ok: bool
    metric1_errors: tuple[str, ...]
    metric2_errors: tuple[str, ...]

    @property
    def b_ran(self) -> bool:
        return len(self.b_starts_1) > 0 and len(self.b_starts_2) > 0

    @property
    def ok_fixed_turn(self) -> bool:
        return (
            self.b_progress_ok
            and (not self.b_count_mismatch)
            and self.max_abs_diff == 0
            and len(self.metric1_errors) == 0
            and len(self.metric2_errors) == 0
        )


def compare_pair(
    pair: PairSpec,
    r1: RunResult,
    r2: RunResult,
    expected_c0: int | None = None,
    expected_period: int | None = None,
    require_all_3_b_turns: bool = False,
    check_metric2: bool = False,
) -> PairComparison:
    """Evaluate Dual Metric #1, Control #3, and Dual Metric #2 verbatim per `020da37` §5 & §6.1."""
    bt1 = r1.b_turns()
    bt2 = r2.b_turns()
    at1 = r1.a_turns()
    at2 = r2.a_turns()
    b1 = tuple(t.tick for t in bt1)
    b2 = tuple(t.tick for t in bt2)
    a1 = tuple(t.tick for t in at1)
    a2 = tuple(t.tick for t in at2)

    n = min(len(b1), len(b2))
    diffs = tuple(b2[i] - b1[i] for i in range(n))
    max_abs = max((abs(d) for d in diffs), default=0)
    count_mismatch = len(b1) != len(b2)

    m1_errs: list[str] = []
    m2_errs: list[str] = []

    # Control #3: Domain B progress guard (`>= 1` carried-out U-mode insn in all 3 turns 1, 3, 5)
    if require_all_3_b_turns:
        b_progress_ok = (
            len(bt1) >= 3
            and len(bt2) >= 3
            and all(bt1[j].u_insns >= 1 for j in range(3))
            and all(bt2[j].u_insns >= 1 for j in range(3))
        )
        if not b_progress_ok:
            m1_errs.append(
                f"Control#3 FAIL: B turns/insns r1={[(t.tick, t.u_insns) for t in bt1]} "
                f"r2={[(t.tick, t.u_insns) for t in bt2]}"
            )
    else:
        b_progress_ok = (len(bt1) > 0 and len(bt2) > 0 and bt1[0].u_insns >= 1 and bt2[0].u_insns >= 1)

    # Dual Metric #1: exact schedule alignment for B turns {1,3,5} and observed A turns {0,2,4}
    if expected_c0 is not None and expected_period is not None:
        if len(b1) != 3 or len(b2) != 3:
            m1_errs.append(f"Metric1 B turn count != 3: len(b1)={len(b1)}, len(b2)={len(b2)}")
        for j in range(3):
            k = 2 * j + 1
            exp_t = expected_c0 + k * expected_period
            t1 = b1[j] if j < len(b1) else None
            t2 = b2[j] if j < len(b2) else None
            if t1 is None or t2 is None:
                m1_errs.append(f"Metric1 B turn {k}: missing tick (t1={t1}, t2={t2}, expected {exp_t})")
            elif t1 != exp_t or t2 != exp_t or t1 != t2:
                m1_errs.append(f"Metric1 B turn {k}: got ({t1}, {t2}), expected {exp_t}")

        for side_lbl, a_list in (("r1", a1), ("r2", a2)):
            for j, t_a in enumerate(a_list):
                k = 2 * j
                exp_t = expected_c0 + k * expected_period
                if t_a != exp_t:
                    m1_errs.append(f"Metric1 A turn {k} ({side_lbl}): got {t_a}, expected {exp_t}")
        for j in range(min(len(a1), len(a2))):
            if a1[j] != a2[j]:
                m1_errs.append(f"Metric1 A turn {2 * j}: mismatch ({a1[j]} vs {a2[j]})")

    # Dual Metric #2: on all fixed generator-tagged `mailbox_matched = True` pairs
    if check_metric2 and pair.mailbox_matched:
        s1_map = r1.bslot_map()
        s2_map = r2.bslot_map()
        for k in (1, 3, 5):
            if k not in s1_map or k not in s2_map:
                m2_errs.append(f"Metric2 slot {k}: missing bslot telemetry")
                continue
            s1, s2 = s1_map[k], s2_map[k]
            # Hard precondition check (zero dynamic filtering!)
            if s1.mailbox_hex == "-" or s2.mailbox_hex == "-" or s1.mailbox_hex != s2.mailbox_hex:
                m2_errs.append(f"Metric2 slot {k} HARD FAIL mailbox mismatch: r1={s1.mailbox_hex} r2={s2.mailbox_hex}")
            if s1.u_insns < 1 or s2.u_insns < 1:
                m2_errs.append(f"Metric2 slot {k}: B executed 0 U-mode insns (r1={s1.u_insns}, r2={s2.u_insns})")
            if s1.t_end != s2.t_end:
                m2_errs.append(f"Metric2 slot {k}: relinquish cycle t_end mismatch ({s1.t_end} vs {s2.t_end})")
            if s1.active_sha256 == "-" or s1.active_sha256 != s2.active_sha256:
                m2_errs.append(f"Metric2 slot {k}: active-turn [T_k, t_end_k) state/UART digest mismatch")
            if s1.slot_sha256 == "-" or s1.slot_sha256 != s2.slot_sha256:
                m2_errs.append(f"Metric2 slot {k}: full-slot [T_k, T_k+1) Dom.B.own/CTX_B/UART digest mismatch")

    return PairComparison(
        pair_id=pair.pair_id,
        name=pair.name,
        class_id=pair.class_id,
        mailbox_matched=pair.mailbox_matched,
        b_kind=pair.b_kind,
        boot_tick_1=r1.boot_tick,
        boot_tick_2=r2.boot_tick,
        b_starts_1=b1,
        b_starts_2=b2,
        a_starts_1=a1,
        a_starts_2=a2,
        b_diffs=diffs,
        max_abs_diff=max_abs,
        b_count_mismatch=count_mismatch,
        b_progress_ok=b_progress_ok,
        metric1_errors=tuple(m1_errs),
        metric2_errors=tuple(m2_errs),
    )


def verify_synthetic_1cycle_drift_control() -> tuple[bool, int]:
    """Control #2 (`020da37` §6.2): inject +1-cycle shift into one trace; comparator MUST fail loudly."""
    p = PairSpec(0, "ctrl-synth-1cyc", 7, "c7_tight_loops", "c7_tight_loops", True, (0x6F,), (0x6F,), (0x6F,), "b1_alu_mem")
    turns1 = (
        TurnEvent("A", FT_C0, 0x2000, 0, 10),
        TurnEvent("B", FT_C0 + FT_TURN_LEN, 0x4000, 100, 10),
        TurnEvent("A", FT_C0 + 2 * FT_TURN_LEN, 0x2000, 200, 10),
        TurnEvent("B", FT_C0 + 3 * FT_TURN_LEN, 0x4000, 300, 10),
        TurnEvent("A", FT_C0 + 4 * FT_TURN_LEN, 0x2000, 400, 10),
        TurnEvent("B", FT_C0 + 5 * FT_TURN_LEN, 0x4000, 500, 10),
    )
    turns2 = (
        turns1[0],
        TurnEvent("B", FT_C0 + FT_TURN_LEN + 1, 0x4000, 100, 10),  # +1 cycle injected!
        *turns1[2:],
    )
    r1 = RunResult("c1", "turns", FT_T6, FT_C0, 1000, 1000, 500, 500, 40000, 6, 5, b"", turns1)
    r2 = RunResult("c2", "turns", FT_T6, FT_C0, 1000, 1000, 500, 500, 40000, 6, 5, b"", turns2)
    cmp = compare_pair(p, r1, r2, expected_c0=FT_C0, expected_period=FT_TURN_LEN, require_all_3_b_turns=True)
    return (not cmp.ok_fixed_turn) and cmp.max_abs_diff == 1 and len(cmp.metric1_errors) > 0, cmp.max_abs_diff


def watch_tool_name(engine: str) -> str:
    """Exact live-feed `num["tool"]` label per Claude's 18:47 PT `lab_core_clock.js` schema."""
    return "Python core64_clint_sim" if engine == "python" else "Verilator"


def watch_series_key(kernel: str) -> str:
    """Exact live-feed `series` key (`"old_kernel"` or `"new_kernel"`)."""
    if kernel not in ("old", "new"):
        raise ValueError(f"watch kernel must be 'old' or 'new', got {kernel!r}")
    return "old_kernel" if kernel == "old" else "new_kernel"


def cross_check_results(
    res_a: dict[str, RunResult],
    res_b: dict[str, RunResult],
    label_a: str = "verilator",
    label_b: str = "python",
) -> list[str]:
    """Compare two independent engine runs cycle-by-cycle on every turn start, `t_end`, `u_insns`,
    T5 counters, UART bytes, and Dual Metric #2 SHA-256 hashes. Empty list means 100% agreement."""
    diffs: list[str] = []
    keys_a, keys_b = set(res_a), set(res_b)
    if keys_a != keys_b:
        diffs.append(f"run-name set mismatch: only_in_{label_a}={sorted(keys_a - keys_b)[:5]}, only_in_{label_b}={sorted(keys_b - keys_a)[:5]}")
    for name in sorted(keys_a & keys_b):
        a, b = res_a[name], res_b[name]
        for fld in (
            "end", "total_cycles", "boot_tick", "wait_cycles", "wait_post",
            "kernel_cycles", "kernel_post", "user_post", "mti_irqs", "switch_count", "uart_bytes",
        ):
            va, vb = getattr(a, fld), getattr(b, fld)
            if va != vb:
                diffs.append(f"{name}: {fld} mismatch ({label_a}={va!r}, {label_b}={vb!r})")
        if a.turns != b.turns:
            diffs.append(f"{name}: turns mismatch ({label_a}={a.turns!r}, {label_b}={b.turns!r})")
        if a.bslots != b.bslots:
            diffs.append(f"{name}: bslots mismatch ({label_a}={a.bslots!r}, {label_b}={b.bslots!r})")
    return diffs


def evaluate_pairs(
    engine: str,
    rom_words: list[int],
    pairs: list[PairSpec],
    consts: dict[str, int],
    max_cycles: int = DEFAULT_MAX_CYCLES,
    target_turns: int = DEFAULT_TARGET_TURNS,
    dirty_ram: bool = True,
    core_bin: Path | None = None,
    workers: int = 1,
    fast: bool = True,
    expected_c0: int | None = None,
    expected_period: int | None = None,
    require_all_3_b_turns: bool = False,
    check_metric2: bool = False,
    stop_tick: int = 0,
    watch=None,
    watch_part: str = "turn timing",
    watch_kernel: str = "old",
) -> tuple[list[PairComparison], dict[str, RunResult]]:
    specs: list[RunSpec] = []
    for p in pairs:
        specs.append(RunSpec(f"{p.name}__a1", p.dom_a1, p.dom_b, max_cycles, target_turns, p.init_regs_1, p.ext_1[0], p.ext_1[1]))
        specs.append(RunSpec(f"{p.name}__a2", p.dom_a2, p.dom_b, max_cycles, target_turns, p.init_regs_2, p.ext_2[0], p.ext_2[1]))

    slot_c0 = expected_c0 if (check_metric2 and expected_c0) else 0
    slot_period = expected_period if (check_metric2 and expected_period) else 0
    results = run_batch(
        engine=engine,
        rom_words=rom_words,
        specs=specs,
        consts=consts,
        dirty_ram=dirty_ram,
        core_bin=core_bin,
        workers=workers,
        fast=fast,
        slot_c0=slot_c0,
        slot_period=slot_period,
        stop_tick=stop_tick,
    )

    comps: list[PairComparison] = []
    max_diff_seen = 0
    nonzero_pairs = 0
    b_turns_checked = 0
    series_rows: list[list[int]] = []
    ref_b0: int | None = (expected_c0 + expected_period) if (expected_c0 and expected_period) else None
    w_tool = watch_tool_name(engine)
    w_series_key = watch_series_key(watch_kernel) if watch is not None else ""

    for idx, p in enumerate(pairs, start=1):
        r1 = results[f"{p.name}__a1"]
        r2 = results[f"{p.name}__a2"]
        c = compare_pair(
            p,
            r1,
            r2,
            expected_c0=expected_c0,
            expected_period=expected_period,
            require_all_3_b_turns=require_all_3_b_turns,
            check_metric2=check_metric2,
        )
        comps.append(c)
        if c.max_abs_diff > max_diff_seen:
            max_diff_seen = c.max_abs_diff
        if c.max_abs_diff != 0 or c.b_count_mismatch or c.metric1_errors or c.metric2_errors:
            nonzero_pairs += 1
        b_turns_checked += min(len(c.b_starts_1), len(c.b_starts_2))
        if c.b_starts_1 and c.b_starts_2:
            if ref_b0 is None:
                ref_b0 = c.b_starts_1[0]
            series_rows.append([idx, c.b_starts_1[0] - ref_b0, c.b_starts_2[0] - ref_b0])
        if watch is not None:
            nums = {
                "kernel": watch_kernel,
                "tool": w_tool,
                "pairs_done": idx,
                "max_diff_cycles": max_diff_seen,
                "nonzero_pairs": nonzero_pairs,
                "b_turns_checked": b_turns_checked,
            }
            watch.tick(watch_part, idx, len(pairs), num=nums)
            if idx == len(pairs):
                watch.state(
                    watch_part,
                    idx,
                    len(pairs),
                    num=nums,
                    series={w_series_key: series_rows[-64:]},
                    now=True,
                )
    return comps, results


# ---------------------------------------------------------------------------
# T1c Planted Mistakes (`M1`..`M4`, `020da37` §6.3)
# ---------------------------------------------------------------------------

T1C_ALIASES: dict[str, str] = {
    "M1": "M1", "alarm_from_now": "M1",
    "M2": "M2", "no_waiting": "M2",
    "M3": "M3", "s_too_small": "M3",
    "M4": "M4", "idle_turns_skipped": "M4",
}
T1C_MISTAKE_IDS = ("M1", "M2", "M3", "M4")


def t1c_probe_suite(turn0_budget: int = FT_QUANTUM) -> dict[int, list[PairSpec]]:
    """Targeted pairs per class for T1c `M1..M4` (including `M3` discriminability across C1/C2/C7 vs C4)."""
    pairs = generate_random_pairs(seed=DEFAULT_SEED, count=40, turn0_budget=turn0_budget)
    by_cls: dict[int, list[PairSpec]] = {k: [] for k in range(1, 9)}
    for p in pairs:
        if p.class_id == 4 and not p.mailbox_matched:
            continue  # use calibrated Turn-0 valid < P61 E_0-5 boundary straddlers!
        if len(by_cls[p.class_id]) < 2:
            by_cls[p.class_id].append(p)
    return by_cls


def mutate_fixed_turn_rom(rom_words: list[int], mistake: str) -> list[int]:
    """Apply one of the 4 pre-registered planted mistakes (`M1..M4`, `020da37` §6.3) to `bootStage3FixedTurnRom`.

      - `M1` (`alarm_from_now`): trampoline-patches `ld rd, rs1, 0x0A0` (`FT_NEXT_WAKE_ADDR` load in the handler)
        to compute `rd := mtime + 1910` (`S - Q - W_suffix`), keeping nominal spacing `~S` while injecting drift.
      - `M2` (`no_waiting`): replaces the turn-padding `wfi` (first non-final `wfi`) with `nop` (`addi x0, x0, 0`).
      - `M3` (`s_too_small`): replaces every `FT_TURN_LEN = 10,240` synthesis (`lui r, 3; addi r, r, -2048`)
        in-place with `S' = Q + 700 = 8,892` (`lui r, 2; addi r, r, 700`), zero branch relocation.
      - `M4` (`idle_turns_skipped`): replaces the `Branch B` idle-turn retention `add rd, rd, rs`
        immediately following a `FT_NEXT_WAKE` (`0x0A0`) load + `10,240` load with `nop` (`addi x0, x0, 0`).
    """
    mid = T1C_ALIASES.get(mistake)
    if mid is None:
        raise ValueError(f"unknown T1c mistake {mistake!r} (expected one of {sorted(T1C_ALIASES)})")
    out = list(rom_words)
    nop_word = rv64.encode("addi", rd=0, rs1=0, imm=0)
    wfi_word = rv64.encode("wfi")

    if mid == "M2":
        wfi_idxs = [i for i, w in enumerate(out) if w == wfi_word]
        if len(wfi_idxs) < 2:
            raise ValueError(f"M2: expected >= 2 `wfi` insns (turn-padding + halt), found {len(wfi_idxs)}")
        out[wfi_idxs[0]] = nop_word
        return out

    if mid == "M3":
        patched = 0
        for i in range(len(out) - 1):
            ins0 = rv64.decode(out[i])
            ins1 = rv64.decode(out[i + 1])
            if (
                ins0 is not None
                and ins1 is not None
                and ins0.name == "lui"
                and ins1.name == "addi"
                and ins0.rd == ins1.rd == ins1.rs1
                and (ins0.imm + ins1.imm) == FT_TURN_LEN
            ):
                rd = ins0.rd
                # 8,892 = (2 << 12) + 700 -> exact 2-insn in-place replacement!
                out[i] = rv64.encode("lui", rd=rd, imm=2 << 12)
                out[i + 1] = rv64.encode("addi", rd=rd, rs1=rd, imm=700)
                patched += 1
        if patched == 0:
            raise ValueError("M3: no `FT_TURN_LEN = 10,240` (`lui; addi`) synthesis found in ROM")
        return out

    if mid == "M1":
        # Find every `ld rd, rs1, 0x0A0` (loading `FT_NEXT_WAKE`) in the handler and trampoline to `mtime + 1910`.
        load_sites: list[tuple[int, int]] = []
        for i, w in enumerate(out):
            ins = rv64.decode(w)
            if ins is not None and ins.name == "ld" and ins.imm == 0x0A0:
                load_sites.append((i, ins.rd))
        if not load_sites:
            raise ValueError("M1: no `ld rd, base, 0x0A0` (`FT_NEXT_WAKE`) found in ROM")
        for site_idx, rd in load_sites:
            # Pick a scratch register distinct from `rd`, `x0`, `s0(8)`, `s1(9)`, `t6(31)`
            scratch = 5 if rd != 5 else 7  # t0 or t2 (clobbered immediately inside arm_wfi_and_enter)
            tramp_idx = len(out)
            out[site_idx] = rv64.encode("jal", rd=0, imm=4 * (tramp_idx - site_idx))
            out.append(rv64.encode("lui", rd=scratch, imm=0x0200C << 12))
            out.append(rv64.encode("ld", rd=rd, rs1=scratch, imm=-8))
            out.append(rv64.encode("addi", rd=rd, rs1=rd, imm=FT_M1_REL_OFFSET))
            out.append(rv64.encode("jal", rd=0, imm=4 * ((site_idx + 1) - len(out))))
        if 4 * len(out) > 4096:
            raise ValueError(f"M1 trampoline overflowed 4 KiB ROM ({4 * len(out)} bytes)")
        return out

    # M4: idle_turns_skipped — neutralize `add rd, rd, rs` advancing `W_target += S` in Branch B
    # Pattern: `ld r_w, base, 0x0A0` followed within 4 insns by `add r_w, r_w, r_s` (while `sd base, ..., 0x0A0` is NOT right next to it, or specifically the Branch B add where `rd == rs1` or `rd == rs2` of the `0x0A0` load!).
    patched = 0
    for i, w in enumerate(out):
        ins = rv64.decode(w)
        if ins is not None and ins.name == "ld" and ins.imm == 0x0A0:
            r_w = ins.rd
            for j in range(i + 1, min(len(out), i + 6)):
                ins_j = rv64.decode(out[j])
                if ins_j is not None and ins_j.name == "add" and ins_j.rd == r_w and (ins_j.rs1 == r_w or ins_j.rs2 == r_w):
                    out[j] = nop_word
                    patched += 1
                    break
    if patched == 0:
        raise ValueError("M4: no Branch-B `W_target += S` (`ld ..., 0x0A0` -> `add r_w, r_w, r_s`) found in ROM")
    return out


def evaluate_t1c_result(mistake: str, comps: list[PairComparison]) -> tuple[bool, str]:
    """Verify §6.3 acceptance criteria for planted mistake `M1..M4`."""
    mid = T1C_ALIASES[mistake]
    by_cls: dict[int, list[PairComparison]] = {}
    for c in comps:
        by_cls.setdefault(c.class_id, []).append(c)

    def cls_leaks(cls_id: int) -> tuple[bool, int]:
        cs = by_cls.get(cls_id, [])
        if not cs:
            return False, 0
        max_d = max(c.max_abs_diff for c in cs)
        any_bad = any((c.max_abs_diff > 0) or c.b_count_mismatch or (not c.b_ran) or bool(c.metric1_errors) for c in cs)
        return any_bad, max_d

    if mid == "M1":
        ok2, d2 = cls_leaks(2)
        ok4, d4 = cls_leaks(4)
        ok = ok2 and ok4
        return ok, f"M1(C2_max={d2}, C4_max={d4})"
    if mid == "M2":
        res = {k: cls_leaks(k) for k in (2, 4, 5, 6)}
        ok = all(v[0] for v in res.values())
        return ok, "M2(" + ", ".join(f"C{k}={v[1]}" for k, v in res.items()) + ")"
    if mid == "M3":
        # §6.3 discriminability: MUST have Δtick == 0 on C1, C2, C7 AND Δtick > 0 specifically on C4!
        non_sys_zero = all(
            all(c.max_abs_diff == 0 and (not c.b_count_mismatch) for c in by_cls.get(k, []))
            and len(by_cls.get(k, [])) > 0
            for k in (1, 2, 7)
        )
        c4_leaks, d4 = cls_leaks(4)
        c127_max = max((c.max_abs_diff for k in (1, 2, 7) for c in by_cls.get(k, [])), default=-1)
        ok = non_sys_zero and c4_leaks and (d4 > 0)
        return ok, f"M3(C1/2/7_max={c127_max}, C4_max={d4})"
    # M4
    ok5, d5 = cls_leaks(5)
    ok6, d6 = cls_leaks(6)
    ok = ok5 and ok6
    return ok, f"M4(C5_max={d5}, C6_max={d6})"


# ---------------------------------------------------------------------------
# Witness verification & T5 stratified overhead (`020da37` §5 & §6)
# ---------------------------------------------------------------------------


def verify_roundrobin_witness(rom_words: list[int], consts: dict[str, int]) -> dict[str, object]:
    """Verify `RR_BOOT_STEPS = 9546` and full `roundrobin-multi-switch-witness` on `Core64ClintSim`."""
    dom_a, dom_b = rr_witness_payloads()
    words = build_image_words(
        rom_words, dom_a, dom_b, dirty_ram=True,
        dom_a_base=consts.get("domA_code_base", DOMA_CODE_BASE),
        dom_b_base=consts.get("domB_code_base", DOMB_CODE_BASE),
    )
    sim = sim_mod.Core64ClintSim()
    sim.load_words(words)

    boot_steps = None
    boot_tick = None
    boot_pc = None
    boot_satp = None
    mti_irqs = 0
    halted_step = None

    for step in range(45_000):
        res = sim.step_instruction(fast=True)
        if res.kind == "irq" and res.irq_code == 7:
            mti_irqs += 1
        if boot_steps is None and sim.priv == sim_mod.PRIV_U:
            boot_steps = step + 1
            boot_tick = sim.tick
            boot_pc = sim.pc
            boot_satp = sim.satp
        if sim.phase == sim_mod.PHASE_HALTED and sim.mie == 0:
            halted_step = step + 1
            break

    unused_ok = all(sim.read_u32(UNUSED_SENTINEL_ADDR + 4 * i) == w for i, w in enumerate(UNUSED_SENTINEL_WORDS))
    uart_text = bytes(sim.uart_tx).decode("ascii", errors="replace")
    switch_count = sim.read_u64(consts.get("rr_switch_count_addr", RR_SWITCH_COUNT_ADDR))
    return {
        "engine": "python_sim",
        "computed_not_proved": True,
        "rom_len": len(rom_words),
        "rom_sha256": rom_sha256(rom_words),
        "boot_steps": boot_steps,
        "boot_tick": boot_tick,
        "boot_pc": boot_pc,
        "boot_satp": boot_satp,
        "halted_step": halted_step,
        "total_cycles": sim.tick,
        "mti_irqs": mti_irqs,
        "switch_count": switch_count,
        "uart": uart_text,
        "vault_canary": sim.read_u8(0x8000_1000),
        "vault_k1": sim.read_u64(0x8000_1020),
        "domA_data_0": sim.read_u64(0x8000_3000),
        "domB_data_0": sim.read_u64(0x8000_5000),
        "unused_sentinel_intact": unused_ok,
        "ok": (
            boot_steps == RR_BOOT_STEPS
            and boot_pc == 0x2000
            and boot_satp == consts.get("satp_domA", SATP_DOMA)
            and halted_step is not None
            and uart_text == "IPC_MAC_OK\n"
            and switch_count >= 3
            and mti_irqs >= 2
            and sim.read_u8(0x8000_1000) == 0xA5
            and sim.read_u64(0x8000_1020) == 0x1337_0000_0000_05A5
            and sim.read_u64(0x8000_3000) == 0x1555
            and sim.read_u64(0x8000_5000) == 1
            and unused_ok
        ),
    }


def t5_stratified_specs(
    turn0_budget: int = FT_QUANTUM,
    max_cycles: int = FT_HORIZON_6_TURNS,
    target_turns: int = 6,
) -> list[tuple[str, RunSpec]]:
    """Stratified T5 benchmark suite (`020da37` §5): non-syscall active, syscall active, idle turns."""
    sample = generate_random_pairs(seed=DEFAULT_SEED, count=20, turn0_budget=turn0_budget)
    by_cls = {p.class_id: p for p in reversed(sample)}
    b_alu = tuple(dom_b_workload("b1_alu_mem"))
    b_ver = tuple(dom_b_workload("b3_verify_mac"))
    return [
        ("non_syscall_active", RunSpec("t5-c1-alu", by_cls[1].dom_a1, b_alu, max_cycles, target_turns)),
        ("non_syscall_active", RunSpec("t5-c2-muldiv", by_cls[2].dom_a1, b_alu, max_cycles, target_turns)),
        ("non_syscall_active", RunSpec("t5-c3-sv39", by_cls[3].dom_a1, b_alu, max_cycles, target_turns)),
        ("non_syscall_active", RunSpec("t5-c7-tight", by_cls[7].dom_a2, b_alu, max_cycles, target_turns)),
        ("syscall_active", RunSpec("t5-c4-boundary-ipc", by_cls[4].dom_a2, b_ver, max_cycles, target_turns)),
        ("syscall_active", RunSpec("t5-b3-verify-mac", by_cls[1].dom_a1, b_ver, max_cycles, target_turns)),
        ("idle_turns", RunSpec("t5-c5-early-exit", by_cls[5].dom_a1, b_alu, max_cycles, target_turns)),
        ("idle_turns", RunSpec("t5-c6-crash-fault", by_cls[6].dom_a1, b_alu, max_cycles, target_turns)),
    ]


# ---------------------------------------------------------------------------
# CLI entrypoint
# ---------------------------------------------------------------------------


def _load_rom_from_args(args: argparse.Namespace) -> tuple[list[int], dict[str, int], str]:
    consts = {
        "domA_code_base": DOMA_CODE_BASE,
        "domB_code_base": DOMB_CODE_BASE,
        "satp_domA": SATP_DOMA,
        "satp_domB": SATP_DOMB,
        "rr_switch_count_addr": RR_SWITCH_COUNT_ADDR,
    }
    if args.manifest:
        words, consts = load_rom_manifest(args.manifest, rom_key=args.rom_key)
        return words, consts, f"manifest:{args.manifest.name}:{args.rom_key}"
    lean_path = args.rom_lean or DEFAULT_RR_LEAN
    words = parse_lean_rom(lean_path, rom_def=args.rom_def)
    return words, consts, f"lean:{lean_path.name}:{args.rom_def}"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mode", choices=("witness", "controls", "t1a", "t1b", "t1c", "t5"), default="t1a")
    ap.add_argument("--engine", choices=("python", "verilator"), default="python")
    ap.add_argument("--rom-lean", type=Path, help="Lean file containing kernel ROM definition")
    ap.add_argument("--rom-def", default="bootStage3RoundRobinRom", help="Lean ROM definition name")
    ap.add_argument("--manifest", type=Path, help="JSON ROM manifest (`emit_kernel_roms` or single ROM)")
    ap.add_argument("--rom-key", default="round_robin", help="Key in manifest `roms` map")
    ap.add_argument("--core-bin", type=Path, help="Pre-built Verilator `core_turn` binary")
    ap.add_argument("--seed", type=int, default=DEFAULT_SEED)
    ap.add_argument("--pairs", type=int, help="Number of pairs (default: 20 for t1a, 1000 for t1b)")
    ap.add_argument("--turns", type=int, default=DEFAULT_TARGET_TURNS, help="Target total U-mode turns per run")
    ap.add_argument("--max-cycles", type=int, default=DEFAULT_MAX_CYCLES)
    ap.add_argument("--c0", type=int, default=FT_C0, help="Scheduled Turn 0 start cycle c_0 (default: 32768)")
    ap.add_argument("--period", type=int, default=FT_TURN_LEN, help="Scheduled turn period S (default: 10240)")
    ap.add_argument("--quantum", type=int, default=FT_QUANTUM, help="Turn quantum Q (default: 8192)")
    ap.add_argument("--t1c-manifest", type=Path, help="Optional JSON mapping M1..M4 to mutated ROM word lists")
    ap.add_argument("--workers", type=int, default=1, help="Worker count (Python engine capped at <= 2 locally)")
    ap.add_argument("--no-fast", action="store_true", help="Disable fast MULDIV/HALTED skip in Python simulator")
    ap.add_argument("--watch-run", help="Emit `[WATCH|turn|...]` lines with this run id (e.g. turn-test-01)")
    ap.add_argument("--watch-plan", default=PLAN_COMMIT, help="Frozen plan commit SHA for watch lines")
    ap.add_argument("--watch-kernel", choices=("old", "new"), help="Explicit kernel label for watch lines (auto-detected if omitted)")
    ap.add_argument("--cross-check", action="store_true", help="Run BOTH Verilator and Python engines on identical pairs and require 0 cycle/hash discrepancies")
    ap.add_argument("--cross-check-limit", type=int, default=0, help="Limit cross-check to first N pairs (0 = all pairs in run)")
    ap.add_argument("--json-out", type=Path, help="Write structured computed results JSON to path")
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    rom_words, consts, rom_label = _load_rom_from_args(args)
    watch = make_watch(args.watch_run, args.watch_plan) if args.watch_run else None
    fast = not args.no_fast
    is_rr = "RoundRobin" in rom_label or "round_robin" in rom_label
    watch_kernel = args.watch_kernel or ("old" if (args.mode == "t1a" or is_rr) else "new")
    w_tool = watch_tool_name(args.engine)
    engine_note = "computed in Python simulator (Verilator check pending)" if args.engine == "python" else "computed in Verilator"

    if args.mode == "witness":
        info = verify_roundrobin_witness(rom_words, consts)
        print(
            f"witness [{rom_label}] ({engine_note}): boot_steps={info['boot_steps']} (expected {RR_BOOT_STEPS}), "
            f"boot_tick={info['boot_tick']}, halted_step={info['halted_step']}, total_cycles={info['total_cycles']}, "
            f"switch_count={info['switch_count']}, mti_irqs={info['mti_irqs']}, uart={info['uart']!r}, ok={info['ok']}"
        )
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(info, indent=2) + "\n", encoding="utf-8")
        return 0 if info["ok"] else 1

    if args.mode == "controls":
        is_rr = "RoundRobin" in rom_label or "round_robin" in rom_label
        budget = RR_TURN0_BUDGET if is_rr else args.quantum
        ctrl_pairs = null_identity_control_pairs(seed=args.seed, count=20, turn0_budget=budget)
        comps, _ = evaluate_pairs(
            engine=args.engine,
            rom_words=rom_words,
            pairs=ctrl_pairs,
            consts=consts,
            max_cycles=args.max_cycles if is_rr else FT_HORIZON_6_TURNS,
            target_turns=0 if not is_rr else 6,
            core_bin=args.core_bin,
            workers=args.workers,
            fast=fast,
            expected_c0=None if is_rr else args.c0,
            expected_period=None if is_rr else args.period,
            require_all_3_b_turns=True,
            check_metric2=not is_rr,
            stop_tick=0 if is_rr else (args.c0 + 6 * args.period),
        )
        c1_max = max(c.max_abs_diff for c in comps)
        c1_ok = all(c.max_abs_diff == 0 and (not c.b_count_mismatch) for c in comps)
        c2_ok, c2_delta = verify_synthetic_1cycle_drift_control()
        c3_ok = all(c.b_progress_ok for c in comps)
        ok = c1_ok and c2_ok and c3_ok
        print(
            f"CONTROLS [{rom_label}] ({engine_note}): "
            f"C1_null_ident={c1_ok}(max_diff={c1_max}), C2_synth_1cyc={c2_ok}(delta={c2_delta}), C3_b_progress={c3_ok}"
        )
        return 0 if ok else 1

    if args.mode == "t1a":
        n_rand = args.pairs if args.pairs is not None else DEFAULT_T1A_PAIRS
        pairs = canonical_t1a_pairs(turn0_budget=RR_TURN0_BUDGET) + generate_random_pairs(
            seed=args.seed, count=n_rand, turn0_budget=RR_TURN0_BUDGET
        )
        comps, primary_res = evaluate_pairs(
            engine=args.engine,
            rom_words=rom_words,
            pairs=pairs,
            consts=consts,
            max_cycles=args.max_cycles,
            target_turns=args.turns,
            core_bin=args.core_bin,
            workers=args.workers,
            fast=fast,
            watch=watch,
            watch_part="t1a old kernel",
            watch_kernel=watch_kernel,
        )
        cc_diffs: list[str] = []
        cc_runs = 0
        if args.cross_check:
            other_engine = "python" if args.engine == "verilator" else "verilator"
            cc_pairs = pairs[: args.cross_check_limit] if args.cross_check_limit > 0 else pairs
            _, other_res = evaluate_pairs(
                engine=other_engine,
                rom_words=rom_words,
                pairs=cc_pairs,
                consts=consts,
                max_cycles=args.max_cycles,
                target_turns=args.turns,
                core_bin=args.core_bin,
                workers=args.workers,
                fast=fast,
            )
            sub_primary = {k: primary_res[k] for k in other_res}
            cc_runs = len(sub_primary)
            cc_diffs = cross_check_results(sub_primary, other_res, label_a=args.engine, label_b=other_engine)
            print(f"CROSS-CHECK {args.engine} vs {other_engine}: {cc_runs} runs compared, {len(cc_diffs)} discrepancies")
            for d in cc_diffs[:10]:
                print(f"  CROSS-CHECK DIFF: {d}")
        clean_ctrl = next(c for c in comps if c.name == "clean-control-identical")
        leaks = [c for c in comps if c.name != "clean-control-identical" and (c.max_abs_diff > 0 or c.b_count_mismatch)]
        max_leak = max(comps, key=lambda c: c.max_abs_diff)
        print(f"T1a [{rom_label}] ({engine_note}), {len(comps)} pairs, {time.monotonic() - t0:.2f}s:")
        for c in comps:
            if c.pair_id < 0 or c.max_abs_diff > 0:
                print(
                    f"  [{c.name:40s}] boot={c.boot_tick_1} B1={list(c.b_starts_1)} B2={list(c.b_starts_2)} "
                    f"diffs={list(c.b_diffs)} max_abs={c.max_abs_diff}"
                )
        print(
            f"SUMMARY T1a: leaking_pairs={len(leaks)}/{len(comps) - 1}, "
            f"largest_abs_diff={max_leak.max_abs_diff} cycles ({max_leak.name}), "
            f"clean_control_diff={clean_ctrl.max_abs_diff}"
        )
        ok = (clean_ctrl.max_abs_diff == 0) and clean_ctrl.b_ran and (len(leaks) > 0) and (len(cc_diffs) == 0)
        if watch is not None:
            watch.end(
                "done" if ok else "failed",
                part="t1a old kernel",
                done=len(comps),
                of=len(comps),
                num={
                    "kernel": watch_kernel,
                    "tool": w_tool,
                    "pairs_done": len(comps),
                    "max_diff_cycles": max_leak.max_abs_diff,
                    "nonzero_pairs": len(leaks),
                },
            )
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(
                json.dumps(
                    {
                        "mode": "t1a",
                        "plan_commit": args.watch_plan,
                        "kernel": watch_kernel,
                        "tool": w_tool,
                        "engine": args.engine,
                        "computed_not_proved": True,
                        "rom_label": rom_label,
                        "rom_sha256": rom_sha256(rom_words),
                        "seed": args.seed,
                        "clean_control_diff": clean_ctrl.max_abs_diff,
                        "leaking_pairs": len(leaks),
                        "largest_abs_diff": max_leak.max_abs_diff,
                        "largest_leak_pair": max_leak.name,
                        "cross_check": {"enabled": args.cross_check, "runs_compared": cc_runs, "discrepancies": len(cc_diffs), "ok": len(cc_diffs) == 0},
                        "pairs": [asdict(c) for c in comps],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
        return 0 if ok else 1

    if args.mode == "t1b":
        n_rand = args.pairs if args.pairs is not None else DEFAULT_T1B_PAIRS
        pairs = generate_random_pairs(seed=args.seed, count=n_rand, turn0_budget=args.quantum)
        t6 = args.c0 + 6 * args.period
        horizon = max(args.max_cycles, t6 + 2000)
        comps, primary_res = evaluate_pairs(
            engine=args.engine,
            rom_words=rom_words,
            pairs=pairs,
            consts=consts,
            max_cycles=horizon,
            target_turns=0,
            core_bin=args.core_bin,
            workers=args.workers,
            fast=fast,
            expected_c0=args.c0,
            expected_period=args.period,
            require_all_3_b_turns=True,
            check_metric2=True,
            stop_tick=t6,
            watch=watch,
            watch_part="t1b fixed turn",
            watch_kernel=watch_kernel,
        )
        cc_diffs = []
        cc_runs = 0
        if args.cross_check:
            other_engine = "python" if args.engine == "verilator" else "verilator"
            cc_pairs = pairs[: args.cross_check_limit] if args.cross_check_limit > 0 else pairs
            _, other_res = evaluate_pairs(
                engine=other_engine,
                rom_words=rom_words,
                pairs=cc_pairs,
                consts=consts,
                max_cycles=horizon,
                target_turns=0,
                core_bin=args.core_bin,
                workers=args.workers,
                fast=fast,
                expected_c0=args.c0,
                expected_period=args.period,
                require_all_3_b_turns=True,
                check_metric2=True,
                stop_tick=t6,
            )
            sub_primary = {k: primary_res[k] for k in other_res}
            cc_runs = len(sub_primary)
            cc_diffs = cross_check_results(sub_primary, other_res, label_a=args.engine, label_b=other_engine)
            print(f"CROSS-CHECK {args.engine} vs {other_engine}: {cc_runs} runs compared, {len(cc_diffs)} discrepancies")
            for d in cc_diffs[:10]:
                print(f"  CROSS-CHECK DIFF: {d}")
        failures = [c for c in comps if not c.ok_fixed_turn]
        matched_n = sum(1 for p in pairs if p.mailbox_matched)
        m2_fails = sum(1 for c in comps if c.metric2_errors)
        max_diff = max((c.max_abs_diff for c in comps), default=0)
        print(
            f"T1b [{rom_label}] ({engine_note}): {len(comps)} pairs (seed={args.seed}, pairs_sha256={pairs_sha256(pairs)[:16]}), "
            f"mailbox_matched={matched_n}, max_diff={max_diff} cycles, failures={len(failures)} (metric2_fails={m2_fails}), "
            f"{time.monotonic() - t0:.2f}s"
        )
        for c in failures[:10]:
            print(f"  FAIL [{c.name}]: m1={list(c.metric1_errors)} m2={list(c.metric2_errors)}")
        ok = (len(failures) == 0) and (len(cc_diffs) == 0)
        if watch is not None:
            watch.end(
                "done" if ok else "failed",
                part="t1b fixed turn",
                done=len(comps),
                of=len(comps),
                num={
                    "kernel": watch_kernel,
                    "tool": w_tool,
                    "pairs_done": len(comps),
                    "max_diff_cycles": max_diff,
                    "nonzero_pairs": len(failures),
                },
            )
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(
                json.dumps(
                    {
                        "mode": "t1b",
                        "plan_commit": args.watch_plan,
                        "kernel": watch_kernel,
                        "tool": w_tool,
                        "engine": args.engine,
                        "computed_not_proved": True,
                        "rom_label": rom_label,
                        "rom_sha256": rom_sha256(rom_words),
                        "pairs_sha256": pairs_sha256(pairs),
                        "seed": args.seed,
                        "pairs_tested": len(comps),
                        "mailbox_matched_pairs": matched_n,
                        "c0": args.c0,
                        "period": args.period,
                        "max_abs_diff": max_diff,
                        "failures": len(failures),
                        "metric2_failures": m2_fails,
                        "cross_check": {"enabled": args.cross_check, "runs_compared": cc_runs, "discrepancies": len(cc_diffs), "ok": len(cc_diffs) == 0},
                        "sample_failures": [asdict(c) for c in failures[:20]],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
        return 0 if ok else 1

    if args.mode == "t1c":
        probes_by_cls = t1c_probe_suite(turn0_budget=args.quantum)
        probes = [p for cls_id in (1, 2, 4, 5, 6, 7) for p in probes_by_cls[cls_id]]
        mutated_roms: dict[str, list[int]] = {}
        if args.t1c_manifest:
            raw = json.loads(args.t1c_manifest.read_text(encoding="utf-8"))
            for m_name, raw_ws in raw.items():
                mid = T1C_ALIASES.get(m_name, m_name)
                mutated_roms[mid] = [int(w, 0) & 0xFFFF_FFFF if isinstance(w, str) else int(w) & 0xFFFF_FFFF for w in raw_ws]
        else:
            for mid in T1C_MISTAKE_IDS:
                mutated_roms[mid] = mutate_fixed_turn_rom(rom_words, mid)

        rows: list[dict[str, object]] = []
        caught_n = 0
        for idx, mid in enumerate(T1C_MISTAKE_IDS, start=1):
            if mid not in mutated_roms:
                rows.append({"mutant": mid, "caught": False, "detail": "missing mutant ROM"})
                continue
            m_period = FT_M3_TURN_LEN if mid == "M3" else args.period
            comps, _ = evaluate_pairs(
                engine=args.engine,
                rom_words=mutated_roms[mid],
                pairs=probes,
                consts=consts,
                max_cycles=FT_HORIZON_6_TURNS,
                target_turns=6,
                core_bin=args.core_bin,
                workers=args.workers,
                fast=fast,
                expected_c0=args.c0 if mid == "M3" else None,
                expected_period=m_period if mid == "M3" else None,
                require_all_3_b_turns=False,
                check_metric2=False,
            )
            caught, detail = evaluate_t1c_result(mid, comps)
            if caught:
                caught_n += 1
            rows.append({"mutant": mid, "caught": caught, "detail": detail})
            print(f"  T1c [{mid}] caught={caught} {detail}")
            if watch is not None:
                watch.tick("t1c planted mistakes", idx, len(T1C_MISTAKE_IDS), num={"kernel": watch_kernel, "tool": w_tool, "found": caught_n, "checked": idx})
        ok = caught_n == len(T1C_MISTAKE_IDS)
        print(f"SUMMARY T1c ({engine_note}): {caught_n}/{len(T1C_MISTAKE_IDS)} planted mistakes caught")
        if watch is not None:
            watch.end(
                "done" if ok else "failed",
                part="t1c planted mistakes",
                done=len(T1C_MISTAKE_IDS),
                of=len(T1C_MISTAKE_IDS),
                num={"kernel": watch_kernel, "tool": w_tool, "found": caught_n},
            )
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(
                json.dumps({"mode": "t1c", "plan_commit": args.watch_plan, "engine": args.engine, "computed_not_proved": True, "rows": rows}, indent=2) + "\n",
                encoding="utf-8",
            )
        return 0 if ok else 1

    # mode == "t5"
    is_rr = "RoundRobin" in rom_label or "round_robin" in rom_label
    budget = RR_TURN0_BUDGET if is_rr else args.quantum
    t6 = 0 if is_rr else (args.c0 + 6 * args.period)
    labeled_specs = t5_stratified_specs(
        turn0_budget=budget,
        max_cycles=args.max_cycles if is_rr else FT_HORIZON_6_TURNS,
        target_turns=6 if is_rr else 0,
    )
    results = run_batch(
        engine=args.engine,
        rom_words=rom_words,
        specs=[sp for _, sp in labeled_specs],
        consts=consts,
        core_bin=args.core_bin,
        workers=args.workers,
        fast=fast,
        stop_tick=t6,
    )
    rows = []
    print(f"T5 overhead [{rom_label}] ({engine_note}):")
    for stratum, sp in labeled_specs:
        r = results[sp.name]
        row = {
            "stratum": stratum,
            "name": r.name,
            "end": r.end,
            "boot_tick": r.boot_tick,
            "total_cycles": r.total_cycles,
            "post_boot_cycles": r.post_boot_cycles,
            "wait_post": r.wait_post,
            "kernel_post": r.kernel_post,
            "user_post": r.user_post,
            "wait_total": r.wait_cycles,
            "kernel_total": r.kernel_cycles,
            "steady_wfi_share": round(r.wait_share_post_boot, 6),
            "steady_kern_plus_wfi_share": round(r.overhead_share_post_boot, 6),
            "full_wfi_share": round(r.wait_share_total, 6),
            "full_kern_plus_wfi_share": round(r.overhead_share_total, 6),
        }
        rows.append(row)
        print(
            f"  [{stratum:18s} | {r.name:18s}] steady[T0,T6): wfi={100*r.wait_share_post_boot:5.2f}% "
            f"k+wfi={100*r.overhead_share_post_boot:5.2f}% (post={r.post_boot_cycles}) | "
            f"full[0,T6): wfi={100*r.wait_share_total:5.2f}% k+wfi={100*r.overhead_share_total:5.2f}% (tot={r.total_cycles})"
        )
    if is_rr:
        print(f"  analytical nominal switch overhead (RoundRobinRom): 363 / (8192 + 363) = {100*363/8555:.2f}% (wfi = 0.00%)")
    else:
        print(
            f"  analytical nominal non-syscall slack (FixedTurnRom, S={args.period}, Q={args.quantum}): "
            f"(S - Q) / S = {100*(args.period - args.quantum)/args.period:.2f}% (~100% on idle turns)"
        )
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(
            json.dumps(
                {"mode": "t5", "plan_commit": args.watch_plan, "engine": args.engine, "computed_not_proved": True, "rom_label": rom_label, "rows": rows},
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
