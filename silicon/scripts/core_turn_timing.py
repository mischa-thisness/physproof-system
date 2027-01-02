#!/usr/bin/env python3
"""Turn-timing test harness, pre-registered random program generator, and watch-line emitter
for PhysProof Round 9 job TURN (`PhysProofSoC.Core64Clint` / `pp_rv64im_clint_core.v`).

Supports two cycle-accurate engines:
  --engine python     Zero-dependency pure-Python `Core64ClintSim` (`core64_clint_sim.py`).
                      Numbers are computed in the Python simulator (Verilator check pending).
  --engine verilator  Compiled Verilator C++ batch binary (`core_turn_tb.cpp` + `pp_rv64im_clint_core.v`).

Modes:
  --mode witness      Verify `RR_BOOT_STEPS = 9546` and `roundrobin-multi-switch-witness` (`IPC_MAC_OK\\n`).
  --mode t1a          T1a: verify the published `bootStage3RoundRobinRom` leaks Domain A timing to Domain B,
                      plus clean-pipeline identical-pair control (`diff == 0`).
  --mode t1b          T1b: run `1,000` pre-registered random `(A1, A2)` pairs (`seed = 20270901`) against a
                      candidate fixed-turn kernel ROM and check `0`-cycle difference across every turn of B.
  --mode t1c          T1c: verify planted-mistake detection (`alarm_from_now`, `no_waiting`, `s_too_small`,
                      `idle_turns_skipped`).
  --mode t5           T5: measure wait-cycle share (`HALTED` wait cycles / post-boot cycles and total cycles).

ROMs are parsed directly from Lean sources (e.g. `os/PhysProofOS/RoundRobinRom.lean`) or loaded from a
JSON manifest (`emit_kernel_roms` or standalone ROM JSON) so there is zero hand-copied hex drift.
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
RR_BOOT_STEPS = 9546
RR_QUANTUM = 8192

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

PROGRAM_CATEGORIES = (
    "alu_loop",
    "muldiv_heavy",
    "sv39_mem",
    "syscall_ipc",
    "boundary_ecall",
    "early_exit",
    "crash_fault",
    "mixed_random",
)

ABI_REGS: dict[str, int] = {
    "x0": 0, "zero": 0, "ra": 1, "sp": 2, "gp": 3, "tp": 4,
    "t0": 5, "t1": 6, "t2": 7, "s0": 8, "fp": 8, "s1": 9,
    "a0": 10, "a1": 11, "a2": 12, "a3": 13, "a4": 14, "a5": 15, "a6": 16, "a7": 17,
    "s2": 18, "s3": 19, "s4": 20, "s5": 21, "s6": 22, "s7": 23, "s8": 24, "s9": 25,
    "s10": 26, "s11": 27, "t3": 28, "t4": 29, "t5": 30, "t6": 31,
    **{f"x{i}": i for i in range(32)},
}

LEAN_CSRS: dict[str, int] = {
    f"CSR_{name.upper()}": num for name, num in rv64.CSRS.items()
}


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


def make_watch(run: str, plan: str, out=None, clock: Callable[[], float] = time.time):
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
        # Keep signed values intact for rv64.encode range checks; wrap only when caller masks.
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
    # Raw 32-bit BitVec literal (e.g. `0x00000013#32`)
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

    # Collect scalar BitVec / Nat definitions in the file (registers, CSRs, constants).
    for m in re.finditer(
        r"(?:private\s+)?def\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*BitVec\s+(\d+)\s*:=\s*([^\n]+)",
        text,
    ):
        name, rhs = m.group(1), re.sub(r"--.*", "", m.group(3)).strip()
        if re.fullmatch(r"\(?-?(?:0x[0-9a-fA-F]+|\d+)#\d+\)?", rhs):
            env[name] = _parse_lean_int_token(rhs, env)

    # Collect all `List (BitVec 32)` literal definitions in the file.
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

    # Resolve `def <rom_def> : List (BitVec 32) := part0 ++ part1 ++ ...`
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
    raw_words: list[str | int]
    if "roms" in data and rom_key in data["roms"]:
        raw_words = data["roms"][rom_key]
    elif "rom" in data:
        raw_words = data["rom"]
    else:
        avail = sorted(data.get("roms", {}).keys())
        raise ValueError(f"ROM key {rom_key!r} not in {manifest_path} (available: {avail})")

    words = [int(w, 0) & 0xFFFF_FFFF if isinstance(w, str) else int(w) & 0xFFFF_FFFF for w in raw_words]
    consts_raw = data.get("constants", {})
    consts = {
        "domA_code_base": DOMA_CODE_BASE,
        "domB_code_base": DOMB_CODE_BASE,
        "satp_domA": SATP_DOMA,
        "satp_domB": SATP_DOMB,
        "rr_switch_count_addr": RR_SWITCH_COUNT_ADDR,
    }
    for k, v in consts_raw.items():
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
# Witness & curated payloads + pre-registered random pair generator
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


@dataclass(frozen=True)
class PairSpec:
    pair_id: int
    name: str
    category_a1: str
    category_a2: str
    dom_a1: tuple[int, ...]
    dom_a2: tuple[int, ...]
    dom_b: tuple[int, ...]
    b_kind: str


def _emit_countdown(reg: int, iters: int) -> list[int]:
    """Emit a countdown loop in `reg` taking `2 * iters` U-mode ALU instructions (`20 * iters` cycles)."""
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


def _gen_dom_a(rng: random.Random, category: str, quantum: int = RR_QUANTUM) -> list[int]:
    """Generate one deterministic Domain A U-mode program belonging to `category`."""
    code: list[int] = []
    if category == "alu_loop":
        body_len = rng.randint(1, 8)
        for _ in range(body_len):
            op = rng.choice(("addi", "xori", "ori", "andi", "slli", "srli"))
            rd = rng.randint(1, 15)
            rs1 = rng.randint(0, 15)
            imm = rng.randint(1, 31) if op in ("slli", "srli") else rng.randint(-128, 127)
            code.append(rv64.encode(op, rd=rd, rs1=rs1, imm=imm))
        code.append(rv64.encode("jal", rd=0, imm=-4 * len(code)))
        return code

    if category == "muldiv_heavy":
        # Seed non-zero operands in x1..x4, then loop 68-cycle RV64M ops (75 cycles each in U-mode).
        code.append(rv64.encode("addi", rd=1, rs1=0, imm=rng.randint(3, 1023)))
        code.append(rv64.encode("addi", rd=2, rs1=0, imm=rng.randint(5, 1023)))
        code.append(rv64.encode("slli", rd=2, rs1=2, imm=rng.randint(1, 20)))
        code.append(rv64.encode("addi", rd=3, rs1=0, imm=rng.randint(7, 997)))
        loop_start = len(code)
        n_ops = rng.randint(2, 6)
        for _ in range(n_ops):
            op = rng.choice(("mul", "mulh", "mulhu", "mulhsu", "div", "divu", "rem", "remu", "mulw", "divw", "remw"))
            rd = rng.choice((1, 2, 4))
            rs1 = rng.choice((1, 2, 3))
            rs2 = rng.choice((2, 3, 1))
            code.append(rv64.encode(op, rd=rd, rs1=rs1, rs2=rs2))
        if rng.random() < 0.5:
            code.append(rv64.encode("addi", rd=4, rs1=4, imm=1))
        code.append(rv64.encode("jal", rd=0, imm=-4 * (len(code) - loop_start)))
        return code

    if category == "sv39_mem":
        # Domain A data page is VA 0x3000..0x3FFF (17-cycle stores, 18-cycle loads in U-mode).
        code.append(rv64.encode("lui", rd=6, imm=3 << 12))
        code.append(rv64.encode("addi", rd=7, rs1=0, imm=rng.randint(1, 511)))
        loop_start = len(code)
        for _ in range(rng.randint(2, 6)):
            off = rng.randrange(0, 256, 8)
            if rng.random() < 0.5:
                code.append(rv64.encode(rng.choice(("sd", "sw", "sb")), rs1=6, rs2=7, imm=off))
            else:
                code.append(rv64.encode(rng.choice(("ld", "lw", "lwu", "lb", "lbu")), rd=8, rs1=6, imm=off))
                code.append(rv64.encode("xor", rd=7, rs1=7, rs2=8))
        code.append(rv64.encode("jal", rd=0, imm=-4 * (len(code) - loop_start)))
        return code

    if category == "syscall_ipc":
        # Issue SYS_IPC_SEND_MAC (a7=3) and/or refused syscalls (a7=4, 99), then loop.
        msg = rng.randint(1, 2000)
        code.append(rv64.encode("addi", rd=10, rs1=0, imm=msg))
        if rng.random() < 0.35:
            # Make a larger < P61 message via shift
            code.append(rv64.encode("slli", rd=10, rs1=10, imm=rng.randint(4, 40)))
        if rng.random() < 0.5:
            code.extend(_emit_countdown(5, rng.randint(1, 60)))
        code.append(rv64.encode("addi", rd=17, rs1=0, imm=3))
        code.append(rv64.encode("ecall"))
        loop_start = len(code)
        if rng.random() < 0.5:
            # Repeated refused/second syscall loop (cannot starve B because mtimecmp is not reset!)
            code.append(rv64.encode("addi", rd=17, rs1=0, imm=rng.choice((3, 4, 7, 99))))
            code.append(rv64.encode("ecall"))
        else:
            code.append(rv64.encode("addi", rd=11, rs1=11, imm=1))
        code.append(rv64.encode("jal", rd=0, imm=-4 * (len(code) - loop_start)))
        return code

    if category == "boundary_ecall":
        # Time a countdown loop so SYS_IPC_SEND_MAC (a7=3) or refused ecall straddles the timer expiry!
        # ~149 cycles elapse between arming mtimecmp and U-mode entry; each loop iter = 20 cycles.
        base_iters = max(10, (quantum - 180) // 20)
        iters = max(5, base_iters + rng.randint(-6, 4))
        code.extend(_emit_countdown(5, iters))
        # Optional 18-cycle load to shift parity mod 10!
        if rng.random() < 0.5:
            code.append(rv64.encode("lui", rd=6, imm=3 << 12))
            code.append(rv64.encode("ld", rd=7, rs1=6, imm=0))
        code.append(rv64.encode("addi", rd=10, rs1=0, imm=rng.randint(1, 1023)))
        code.append(rv64.encode("addi", rd=17, rs1=0, imm=rng.choice((3, 3, 3, 99))))
        code.append(rv64.encode("ecall"))
        code.append(rv64.encode("jal", rd=0, imm=0))
        return code

    if category == "early_exit":
        # Optional short preamble (ALU / mul / IPC send) then SYS_EXIT (a7=5).
        pre = rng.randint(0, 6)
        for _ in range(pre):
            if rng.random() < 0.35:
                code.append(rv64.encode("mul", rd=4, rs1=4, rs2=5))
            else:
                code.append(rv64.encode("addi", rd=4, rs1=4, imm=rng.randint(1, 17)))
        if rng.random() < 0.4:
            code.extend(_emit_countdown(5, rng.randint(1, 40)))
        if rng.random() < 0.35:
            code.append(rv64.encode("addi", rd=10, rs1=0, imm=rng.randint(1, 500)))
            code.append(rv64.encode("addi", rd=17, rs1=0, imm=3))
            code.append(rv64.encode("ecall"))
        code.append(rv64.encode("addi", rd=17, rs1=0, imm=5))
        code.append(rv64.encode("ecall"))
        code.append(rv64.encode("jal", rd=0, imm=0))
        return code

    if category == "crash_fault":
        # Optional short preamble then deterministic user fault.
        for _ in range(rng.randint(0, 5)):
            code.append(rv64.encode("addi", rd=4, rs1=4, imm=rng.randint(1, 31)))
        fault_kind = rng.choice(("ebreak", "illegal_zero", "illegal_ones", "unmapped_load", "code_write", "vault_probe"))
        if fault_kind == "ebreak":
            code.append(rv64.encode("ebreak"))
        elif fault_kind == "illegal_zero":
            code.append(0x0000_0000)
        elif fault_kind == "illegal_ones":
            code.append(0xFFFF_FFFF)
        elif fault_kind == "unmapped_load":
            code.append(rv64.encode("lui", rd=6, imm=6 << 12))
            code.append(rv64.encode("ld", rd=7, rs1=6, imm=0))
        elif fault_kind == "code_write":
            code.append(rv64.encode("lui", rd=6, imm=2 << 12))
            code.append(rv64.encode("sd", rs1=6, rs2=0, imm=0))
        else:
            code.append(rv64.encode("lui", rd=6, imm=1 << 12))
            code.append(rv64.encode("ld", rd=7, rs1=6, imm=0))
        code.append(rv64.encode("jal", rd=0, imm=0))
        return code

    # mixed_random
    code.append(rv64.encode("lui", rd=6, imm=3 << 12))
    code.append(rv64.encode("addi", rd=1, rs1=0, imm=rng.randint(1, 255)))
    code.append(rv64.encode("addi", rd=2, rs1=0, imm=rng.randint(1, 255)))
    loop_start = len(code)
    for _ in range(rng.randint(3, 10)):
        pick = rng.random()
        if pick < 0.35:
            code.append(rv64.encode(rng.choice(("add", "sub", "xor", "or", "and")), rd=rng.randint(1, 5), rs1=1, rs2=2))
        elif pick < 0.60:
            code.append(rv64.encode(rng.choice(("mul", "mulhu", "divu", "remu")), rd=3, rs1=1, rs2=2))
        elif pick < 0.85:
            off = rng.randrange(0, 128, 8)
            if rng.random() < 0.5:
                code.append(rv64.encode("sd", rs1=6, rs2=3, imm=off))
            else:
                code.append(rv64.encode("ld", rd=4, rs1=6, imm=off))
        else:
            code.append(rv64.encode("addi", rd=17, rs1=0, imm=rng.choice((3, 99))))
            code.append(rv64.encode("ecall"))
    code.append(rv64.encode("jal", rd=0, imm=-4 * (len(code) - loop_start)))
    return code


def _gen_dom_b_probe(rng: random.Random) -> tuple[str, list[int]]:
    """Generate a non-exiting Domain B U-mode workload so Domain B genuinely runs every turn."""
    kind = rng.choice(("b_alu_loop", "b_sv39_mem", "b_mul_loop", "b_verify_loop"))
    if kind == "b_alu_loop":
        return kind, [
            rv64.encode("addi", rd=1, rs1=1, imm=1),
            rv64.encode("xori", rd=2, rs1=1, imm=0x5A),
            rv64.encode("jal", rd=0, imm=-8),
        ]
    if kind == "b_sv39_mem":
        return kind, [
            rv64.encode("lui", rd=6, imm=5 << 12),
            rv64.encode("addi", rd=1, rs1=1, imm=1),
            rv64.encode("sd", rs1=6, rs2=1, imm=0),
            rv64.encode("ld", rd=2, rs1=6, imm=0),
            rv64.encode("jal", rd=0, imm=-12),
        ]
    if kind == "b_mul_loop":
        return kind, [
            rv64.encode("addi", rd=1, rs1=0, imm=37),
            rv64.encode("addi", rd=2, rs1=0, imm=91),
            rv64.encode("mul", rd=3, rs1=1, rs2=2),
            rv64.encode("addi", rd=1, rs1=1, imm=1),
            rv64.encode("jal", rd=0, imm=-8),
        ]
    # b_verify_loop: runs ALU work + periodic SYS_IPC_VERIFY_MAC (a7=4, mask=0)
    return kind, [
        rv64.encode("lui", rd=6, imm=5 << 12),
        rv64.encode("addi", rd=10, rs1=0, imm=0),
        rv64.encode("addi", rd=17, rs1=0, imm=4),
        rv64.encode("ecall"),
        rv64.encode("sd", rs1=6, rs2=10, imm=0),
        rv64.encode("addi", rd=5, rs1=0, imm=40),
        rv64.encode("addi", rd=5, rs1=5, imm=-1),
        rv64.encode("bne", rs1=5, rs2=0, imm=-4),
        rv64.encode("jal", rd=0, imm=-28),
    ]


def generate_random_pairs(
    seed: int = DEFAULT_SEED,
    count: int = DEFAULT_T1B_PAIRS,
    quantum: int = RR_QUANTUM,
) -> list[PairSpec]:
    """Pre-registered deterministic generator of `count` `(A1, A2, B)` pairs (`seed = 20270901`).

    Each pair `i` is seeded independently from `(seed, i)` so any prefix `0..k-1` is identical
    regardless of `count`. Covers all 8 program categories (`PROGRAM_CATEGORIES`).
    """
    n_cat = len(PROGRAM_CATEGORIES)
    pairs: list[PairSpec] = []
    for idx in range(count):
        rng = random.Random(f"physproof-r9-turn-{seed}-{idx}")
        cat1 = PROGRAM_CATEGORIES[idx % n_cat]
        cat2 = PROGRAM_CATEGORIES[(idx // n_cat + 1 + (idx % (n_cat - 1))) % n_cat]
        if cat2 == cat1:
            cat2 = PROGRAM_CATEGORIES[(idx + 1) % n_cat]
        a1 = _gen_dom_a(rng, cat1, quantum=quantum)
        a2 = _gen_dom_a(rng, cat2, quantum=quantum)
        b_kind, dom_b = _gen_dom_b_probe(rng)
        pairs.append(
            PairSpec(
                pair_id=idx,
                name=f"rand-{idx:04d}-{cat1}-vs-{cat2}",
                category_a1=cat1,
                category_a2=cat2,
                dom_a1=tuple(a1),
                dom_a2=tuple(a2),
                dom_b=tuple(dom_b),
                b_kind=b_kind,
            )
        )
    return pairs


def canonical_t1a_pairs(quantum: int = RR_QUANTUM) -> list[PairSpec]:
    """Curated diagnostic pairs for T1a, T4 minimal counterexample, and clean-pipeline control."""
    dom_b = (rv64.encode("jal", rd=0, imm=0),)
    a_jal = (rv64.encode("jal", rd=0, imm=0),)
    a_mul2 = (rv64.encode("mul", rd=1, rs1=1, rs2=1), rv64.encode("jal", rd=0, imm=-4))

    # Align a single 75-cycle U-mode `mul` to start 1 cycle before mtimecmp (28670 + 8042 = 36712 vs 36713!).
    # Wait: 400 loop iters (8000 cyc) + addi (10) + lui (10) + ld (18) + addi (10)?
    # Let's hit 8042 = 400*20 + 10 (init) + 10 (lui) + 18 (ld) + 4? No, U-mode instructions are 10, 17, 18, 75 cycles.
    # 18 + 18 + 18 + 18 = 72 -> mod 10 = 2!
    # 397*20 = 7940 + 10 (init) + 10 (lui) + 4*18 (72) + 10 (addi) = 8042 cycles!
    # Then `mul` starts at tick = 28670 + 8042 = 36712 (1 cycle before mtimecmp = 36713) -> ends at 36787 (+74 cyc overshoot)!
    iters_mul = max(10, (quantum - 149 - 102) // 20)
    a_max_mul = tuple(
        _emit_countdown(5, iters_mul)
        + [
            rv64.encode("lui", rd=6, imm=3 << 12),
            rv64.encode("ld", rd=7, rs1=6, imm=0),
            rv64.encode("ld", rd=7, rs1=6, imm=0),
            rv64.encode("ld", rd=7, rs1=6, imm=0),
            rv64.encode("ld", rd=7, rs1=6, imm=0),
            rv64.encode("addi", rd=7, rs1=7, imm=1),
            rv64.encode("mul", rd=1, rs1=1, rs2=1),
            rv64.encode("jal", rd=0, imm=0),
        ]
    )

    # Boundary-straddling SYS_IPC_SEND_MAC (a7=3) starting right before mtimecmp = 36713.
    iters_ecall = max(10, (quantum - 192) // 20)
    a_ecall_straddle = tuple(
        _emit_countdown(5, iters_ecall)
        + [
            rv64.encode("addi", rd=10, rs1=0, imm=42),
            rv64.encode("addi", rd=17, rs1=0, imm=3),
            rv64.encode("ecall"),
            rv64.encode("jal", rd=0, imm=0),
        ]
    )

    a_sv39_ld = (
        rv64.encode("lui", rd=6, imm=3 << 12),
        rv64.encode("ld", rd=7, rs1=6, imm=0),
        rv64.encode("jal", rd=0, imm=-4),
    )
    a_exit = (rv64.encode("addi", rd=17, rs1=0, imm=5), rv64.encode("ecall"))
    a_ebreak = (rv64.encode("ebreak"),)
    a_page_fault = (rv64.encode("lui", rd=6, imm=6 << 12), rv64.encode("ld", rd=7, rs1=6, imm=0))

    return [
        PairSpec(-1, "clean-control-identical", "alu_loop", "alu_loop", a_jal, a_jal, dom_b, "b_jal"),
        PairSpec(-2, "minimal-t4-jal-vs-mul", "alu_loop", "muldiv_heavy", a_jal, a_mul2, dom_b, "b_jal"),
        PairSpec(-3, "max-mul-straddle", "alu_loop", "muldiv_heavy", a_jal, a_max_mul, dom_b, "b_jal"),
        PairSpec(-4, "ecall-mac-straddle", "alu_loop", "boundary_ecall", a_jal, a_ecall_straddle, dom_b, "b_jal"),
        PairSpec(-5, "sv39-ld-vs-jal", "alu_loop", "sv39_mem", a_jal, a_sv39_ld, dom_b, "b_jal"),
        PairSpec(-6, "early-exit-vs-loop", "alu_loop", "early_exit", a_jal, a_exit, dom_b, "b_jal"),
        PairSpec(-7, "ebreak-vs-early-exit", "crash_fault", "early_exit", a_ebreak, a_exit, dom_b, "b_jal"),
        PairSpec(-8, "page-fault-vs-loop", "alu_loop", "crash_fault", a_jal, a_page_fault, dom_b, "b_jal"),
    ]


# ---------------------------------------------------------------------------
# Execution results & engines (Python simulator + Verilator C++ testbench)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TurnEvent:
    dom: str
    tick: int
    pc: int
    wait_before: int


@dataclass(frozen=True)
class RunResult:
    name: str
    end: str
    total_cycles: int
    boot_tick: int
    wait_cycles: int
    mti_irqs: int
    switch_count: int
    uart_bytes: bytes
    turns: tuple[TurnEvent, ...]

    def b_turn_ticks(self) -> list[int]:
        return [t.tick for t in self.turns if t.dom == "B"]

    def a_turn_ticks(self) -> list[int]:
        return [t.tick for t in self.turns if t.dom == "A"]

    @property
    def post_boot_cycles(self) -> int:
        return max(0, self.total_cycles - self.boot_tick) if self.boot_tick > 0 else self.total_cycles

    @property
    def wait_share_post_boot(self) -> float:
        denom = self.post_boot_cycles
        return (self.wait_cycles / denom) if denom > 0 else 0.0

    @property
    def wait_share_total(self) -> float:
        return (self.wait_cycles / self.total_cycles) if self.total_cycles > 0 else 0.0


@dataclass(frozen=True)
class RunSpec:
    name: str
    dom_a: tuple[int, ...]
    dom_b: tuple[int, ...]
    max_cycles: int
    target_turns: int


def run_one_python(
    rom_words: list[int],
    spec: RunSpec,
    consts: dict[str, int],
    dirty_ram: bool = True,
    fast: bool = True,
) -> RunResult:
    """Execute one `(domA, domB)` image on `Core64ClintSim` with exact parity to `core_turn_tb.cpp`."""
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
    sim = sim_mod.Core64ClintSim()
    sim.load_words(words)

    turns: list[TurnEvent] = []
    boot_tick = 0
    booted = False
    wait_cycles = 0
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
        phase = sim.phase
        if phase == sim_mod.PHASE_HALTED:
            wake = sim.irq_wake_o
            if not wake and sim.mie == 0:
                end_reason = "halt"
                break
            if fast and not wake and sim.ext == 0:
                skipped = sim.fast_skip_halted(max_cycles - cyc)
                if skipped > 0:
                    wait_cycles += skipped
                    cyc += skipped
                    saw_boundary = True
                    continue
            wait_cycles += 1
            saw_boundary = True
            step_cycle(0)
            cyc += 1
            continue

        if fast and phase == sim_mod.PHASE_MULDIV and sim.cnt > 0 and sim.ext == 0:
            rem = max_cycles - cyc
            if rem >= sim.cnt:
                skipped = sim.fast_skip_muldiv()
                cyc += skipped
                continue

        if phase == sim_mod.PHASE_FETCH and sim.physical == 0:
            irq_take = sim.irq_take_o
            if not irq_take and sim.priv == sim_mod.PRIV_U:
                cur_satp = sim.satp
                if not booted:
                    booted = True
                    boot_tick = sim.tick
                if not have_u or saw_boundary or cur_satp != last_u_satp:
                    dom = "A" if cur_satp == satp_a else ("B" if cur_satp == satp_b else "?")
                    turns.append(TurnEvent(dom=dom, tick=sim.tick, pc=sim.pc, wait_before=wait_cycles))
                    last_u_satp = cur_satp
                    have_u = True
                    saw_boundary = False
                    if target_turns > 0 and len(turns) >= target_turns:
                        end_reason = "turns"
                        break
            elif irq_take and sim.irq_code_o == 7:
                mti_irqs += 1
                saw_boundary = True

        step_cycle(0)
        cyc += 1

    return RunResult(
        name=spec.name,
        end=end_reason,
        total_cycles=sim.tick,
        boot_tick=boot_tick,
        wait_cycles=wait_cycles,
        mti_irqs=mti_irqs,
        switch_count=sim.read_u64(switch_addr),
        uart_bytes=bytes(sim.uart_tx),
        turns=tuple(turns),
    )


def format_batch_text(
    rom_words: list[int],
    specs: list[RunSpec],
    consts: dict[str, int],
    dirty_ram: bool = True,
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
        "# turn batch 1",
        f"const satp_a {satp_a:x}",
        f"const satp_b {satp_b:x}",
        f"const switch_count_addr {switch_addr:x}",
        f"const dirty {1 if dirty_ram else 0}",
        "rom",
        *emit_words(DRAM_BASE, rom_words),
        "endrom",
    ]
    for sp in specs:
        lines.append(f"run {sp.name} {sp.max_cycles} {sp.target_turns}")
        lines.extend(emit_words(dom_a_base, sp.dom_a))
        lines.extend(emit_words(dom_b_base, sp.dom_b))
        lines.append("endrun")
    return "\n".join(lines) + "\n"


def parse_tb_output(text: str) -> dict[str, RunResult]:
    """Parse stdout of `core_turn_tb.cpp` into `RunResult` objects keyed by run name."""
    results: dict[str, RunResult] = {}
    for line in text.splitlines():
        if not line or line.startswith("#"):
            continue
        if not line.startswith("result "):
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
                dom, tick_s, pc_s, wait_s = item.split(":")
                turns.append(TurnEvent(dom=dom, tick=int(tick_s), pc=int(pc_s, 16), wait_before=int(wait_s)))
        results[name] = RunResult(
            name=name,
            end=kv["end"],
            total_cycles=int(kv["total_cycles"]),
            boot_tick=int(kv["boot_tick"]),
            wait_cycles=int(kv["wait_cycles"]),
            mti_irqs=int(kv["mti_irqs"]),
            switch_count=int(kv["switch_count"]),
            uart_bytes=uart_bytes,
            turns=tuple(turns),
        )
    return results


def build_verilator_tb(rtl: Path = RTL, name: str = "obj_turn") -> Path:
    """Compile `core_turn_tb.cpp` + `pp_rv64im_clint_core.v` under Verilator."""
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
    on_result: Callable[[RunResult], None] | None = None,
) -> dict[str, RunResult]:
    """Run a batch of `RunSpec`s on either `--engine python` or `--engine verilator`."""
    if engine == "python":
        out: dict[str, RunResult] = {}
        if workers <= 1 or len(specs) <= 2:
            for sp in specs:
                res = run_one_python(rom_words, sp, consts, dirty_ram=dirty_ram, fast=fast)
                out[sp.name] = res
                if on_result is not None:
                    on_result(res)
            return out
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
            futs = [pool.submit(run_one_python, rom_words, sp, consts, dirty_ram, fast) for sp in specs]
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
            batch_txt = format_batch_text(rom_words, chunk_specs, consts, dirty_ram=dirty_ram)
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
# Pair comparison, T1a / T1b / T1c / T5 / witness analysis
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PairComparison:
    pair_id: int
    name: str
    category_a1: str
    category_a2: str
    b_kind: str
    boot_tick_1: int
    boot_tick_2: int
    b_starts_1: tuple[int, ...]
    b_starts_2: tuple[int, ...]
    b_diffs: tuple[int, ...]
    max_abs_diff: int
    b_count_mismatch: bool
    b_ran: bool
    schedule_error: str | None


def compare_pair(
    pair: PairSpec,
    r1: RunResult,
    r2: RunResult,
    expected_period: int | None = None,
) -> PairComparison:
    b1 = r1.b_turn_ticks()
    b2 = r2.b_turn_ticks()
    n = min(len(b1), len(b2))
    diffs = tuple(b2[i] - b1[i] for i in range(n))
    max_abs = max((abs(d) for d in diffs), default=0)
    b_ran = len(b1) > 0 and len(b2) > 0
    count_mismatch = len(b1) != len(b2)
    sched_err: str | None = None
    if expected_period is not None and b_ran:
        c0 = r1.boot_tick
        for idx, (t1, t2) in enumerate(zip(b1, b2)):
            expected = c0 + (2 * idx + 1) * expected_period
            if t1 != expected or t2 != expected:
                sched_err = f"B turn {idx}: got ({t1}, {t2}), expected c0+(2*{idx}+1)*S={expected}"
                break
    return PairComparison(
        pair_id=pair.pair_id,
        name=pair.name,
        category_a1=pair.category_a1,
        category_a2=pair.category_a2,
        b_kind=pair.b_kind,
        boot_tick_1=r1.boot_tick,
        boot_tick_2=r2.boot_tick,
        b_starts_1=tuple(b1),
        b_starts_2=tuple(b2),
        b_diffs=diffs,
        max_abs_diff=max_abs,
        b_count_mismatch=count_mismatch,
        b_ran=b_ran,
        schedule_error=sched_err,
    )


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
    expected_period: int | None = None,
    watch=None,
    watch_part: str = "turn timing",
) -> tuple[list[PairComparison], dict[str, RunResult]]:
    specs: list[RunSpec] = []
    for p in pairs:
        specs.append(RunSpec(f"{p.name}__a1", p.dom_a1, p.dom_b, max_cycles, target_turns))
        specs.append(RunSpec(f"{p.name}__a2", p.dom_a2, p.dom_b, max_cycles, target_turns))

    results = run_batch(
        engine=engine,
        rom_words=rom_words,
        specs=specs,
        consts=consts,
        dirty_ram=dirty_ram,
        core_bin=core_bin,
        workers=workers,
        fast=fast,
    )

    comps: list[PairComparison] = []
    max_diff_seen = 0
    nonzero_pairs = 0
    b_turns_checked = 0
    series_rows: list[list[int]] = []
    ref_b0: int | None = None

    for idx, p in enumerate(pairs, start=1):
        r1 = results[f"{p.name}__a1"]
        r2 = results[f"{p.name}__a2"]
        c = compare_pair(p, r1, r2, expected_period=expected_period)
        comps.append(c)
        if c.max_abs_diff > max_diff_seen:
            max_diff_seen = c.max_abs_diff
        if c.max_abs_diff != 0 or c.b_count_mismatch:
            nonzero_pairs += 1
        b_turns_checked += min(len(c.b_starts_1), len(c.b_starts_2))
        if c.b_starts_1 and c.b_starts_2:
            if ref_b0 is None:
                ref_b0 = (c.boot_tick_1 + expected_period) if expected_period else c.b_starts_1[0]
            series_rows.append([idx, c.b_starts_1[0] - ref_b0, c.b_starts_2[0] - ref_b0])
        if watch is not None:
            nums = {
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
                    series={"pair_starts": series_rows[-64:]},
                    now=True,
                )
    return comps, results


# ---------------------------------------------------------------------------
# T1c planted-mistake negative controls
# ---------------------------------------------------------------------------

T1C_MISTAKE_NAMES = ("alarm_from_now", "no_waiting", "s_too_small", "idle_turns_skipped")


def t1c_probe_pairs(quantum: int = RR_QUANTUM) -> list[PairSpec]:
    """Minimal targeted pairs guaranteed to expose each of the 4 T1c planted mistakes."""
    by_name = {p.name: p for p in canonical_t1a_pairs(quantum=quantum)}
    return [
        by_name["minimal-t4-jal-vs-mul"],
        by_name["max-mul-straddle"],
        by_name["ecall-mac-straddle"],
        by_name["early-exit-vs-loop"],
        by_name["ebreak-vs-early-exit"],
    ]


def mutate_fixed_turn_rom(rom_words: list[int], mistake: str) -> list[int]:
    """Apply a surgical planted mistake to a fixed-turn kernel ROM (for T1c verification).

    Recognizes standard RISC-V patterns used by fixed-turn kernels:
      - `no_waiting`: replaces the first non-final `wfi` (turn-padding `wfi`, before permanent halt) with `nop`.
      - `s_too_small`: halves the first `lui` immediate >= 2 loading the period/quantum constant `S` in the handler.
      - `alarm_from_now` / `idle_turns_skipped`: requires an explicit ROM mutation entry in `--t1c-manifest`
        if the kernel layout differs, or uses the `--t1c-manifest` JSON directly.
    """
    out = list(rom_words)
    wfi_word = rv64.encode("wfi")
    nop_word = rv64.encode("addi", rd=0, rs1=0, imm=0)
    if mistake == "no_waiting":
        wfi_indices = [i for i, w in enumerate(out) if w == wfi_word]
        if len(wfi_indices) < 2:
            raise ValueError(
                f"no_waiting: expected >= 2 `wfi` instructions (padding + permanent halt), found {len(wfi_indices)}"
            )
        out[wfi_indices[0]] = nop_word
        return out
    if mistake == "s_too_small":
        # Shrink the first `lui` after the trap handler prologue with imm20 in 2..16 (period/quantum constant).
        for i in range(100, len(out)):
            w = out[i]
            if (w & 0x7F) == 0x37:
                imm20 = (w >> 12) & 0xFFFFF
                if 2 <= imm20 <= 16:
                    rd = (w >> 7) & 0x1F
                    # Replace with `addi rd, x0, 256` (far below worst-case syscall + switch handler!)
                    out[i] = rv64.encode("addi", rd=rd, rs1=0, imm=256)
                    return out
        raise ValueError("s_too_small: no period/quantum `lui` constant found after index 100")
    raise ValueError(f"auto-mutation for {mistake!r} requires --t1c-manifest JSON with explicit mutated ROM words")


def check_mistake_detected(comps: list[PairComparison]) -> tuple[bool, int, str]:
    """Return `(detected, max_diff, witness_name)` for a T1c planted-mistake probe run."""
    best_diff = 0
    best_name = ""
    for c in comps:
        if not c.b_ran:
            return True, best_diff, f"{c.name} (B never ran)"
        if c.schedule_error is not None:
            return True, c.max_abs_diff, f"{c.name} ({c.schedule_error})"
        if c.b_count_mismatch or c.max_abs_diff > 0:
            if c.max_abs_diff >= best_diff:
                best_diff = c.max_abs_diff
                best_name = c.name
    if best_name:
        return True, best_diff, best_name
    return False, 0, ""


# ---------------------------------------------------------------------------
# Witness verification & T5 wait-cycle share
# ---------------------------------------------------------------------------


def verify_roundrobin_witness(
    rom_words: list[int],
    consts: dict[str, int],
) -> dict[str, object]:
    """Verify `RR_BOOT_STEPS = 9546` and full `roundrobin-multi-switch-witness` on `Core64ClintSim`."""
    dom_a, dom_b = rr_witness_payloads()
    words = build_image_words(
        rom_words,
        dom_a,
        dom_b,
        dirty_ram=True,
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

    unused_ok = all(
        sim.read_u32(UNUSED_SENTINEL_ADDR + 4 * i) == w for i, w in enumerate(UNUSED_SENTINEL_WORDS)
    )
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


def t5_benchmark_specs(max_cycles: int = 300_000, target_turns: int = 6) -> list[RunSpec]:
    dom_a_wit, dom_b_wit = rr_witness_payloads()
    dom_b_loop = (rv64.encode("jal", rd=0, imm=0),)
    canon = {p.name: p for p in canonical_t1a_pairs()}
    return [
        RunSpec("t5-rr-witness-to-halt", tuple(dom_a_wit), tuple(dom_b_wit), max_cycles, 0),
        RunSpec("t5-jal-vs-jal", canon["clean-control-identical"].dom_a1, dom_b_loop, max_cycles, target_turns),
        RunSpec("t5-mul-vs-jal", canon["minimal-t4-jal-vs-mul"].dom_a2, dom_b_loop, max_cycles, target_turns),
        RunSpec("t5-ecall-straddle", canon["ecall-mac-straddle"].dom_a2, dom_b_loop, max_cycles, target_turns),
        RunSpec("t5-early-exit", canon["early-exit-vs-loop"].dom_a2, dom_b_loop, max_cycles, target_turns),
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
    ap.add_argument("--mode", choices=("witness", "t1a", "t1b", "t1c", "t5"), default="t1a")
    ap.add_argument("--engine", choices=("python", "verilator"), default="python")
    ap.add_argument("--rom-lean", type=Path, help="Lean file containing kernel ROM definition")
    ap.add_argument("--rom-def", default="bootStage3RoundRobinRom", help="Lean ROM definition name")
    ap.add_argument("--manifest", type=Path, help="JSON ROM manifest (`emit_kernel_roms` or single ROM)")
    ap.add_argument("--rom-key", default="round_robin", help="Key in manifest `roms` map")
    ap.add_argument("--core-bin", type=Path, help="Pre-built Verilator `core_turn` binary")
    ap.add_argument("--seed", type=int, default=DEFAULT_SEED)
    ap.add_argument("--pairs", type=int, help="Number of random pairs (default: 20 for t1a, 1000 for t1b)")
    ap.add_argument("--turns", type=int, default=DEFAULT_TARGET_TURNS, help="Target total U-mode turns per run")
    ap.add_argument("--max-cycles", type=int, default=DEFAULT_MAX_CYCLES)
    ap.add_argument("--quantum", type=int, default=RR_QUANTUM, help="Turn quantum/period hint for boundary generator")
    ap.add_argument("--period", type=int, help="Expected fixed turn period S (for strict c0+k*S checks in t1b/t1c/t5)")
    ap.add_argument("--t1c-manifest", type=Path, help="JSON mapping T1c mistake names to mutated ROM word lists")
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--no-fast", action="store_true", help="Disable fast MULDIV/HALTED skip in Python simulator")
    ap.add_argument("--watch-run", help="Emit `[WATCH|turn|...]` lines with this run id (e.g. turn-test-01)")
    ap.add_argument("--watch-plan", default="0000000", help="Commit hex id of the plan for watch lines")
    ap.add_argument("--json-out", type=Path, help="Write structured computed results JSON to path")
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    rom_words, consts, rom_label = _load_rom_from_args(args)
    watch = make_watch(args.watch_run, args.watch_plan) if args.watch_run else None
    fast = not args.no_fast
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

    if args.mode == "t1a":
        n_rand = args.pairs if args.pairs is not None else DEFAULT_T1A_PAIRS
        pairs = canonical_t1a_pairs(quantum=args.quantum) + generate_random_pairs(
            seed=args.seed, count=n_rand, quantum=args.quantum
        )
        comps, _ = evaluate_pairs(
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
        )
        clean_ctrl = next(c for c in comps if c.name == "clean-control-identical")
        leaks = [c for c in comps if c.name != "clean-control-identical" and (c.max_abs_diff > 0 or c.b_count_mismatch)]
        max_leak = max(comps, key=lambda c: c.max_abs_diff)
        print(f"T1a [{rom_label}] ({engine_note}), {len(comps)} pairs, {time.monotonic() - t0:.2f}s:")
        print(f"  clean control ({clean_ctrl.name}): B1={clean_ctrl.b_starts_1}, B2={clean_ctrl.b_starts_2}, max_diff={clean_ctrl.max_abs_diff}")
        for c in comps:
            if c.pair_id < 0 or c.max_abs_diff > 0:
                print(
                    f"  [{c.name:36s}] boot={c.boot_tick_1} B1={list(c.b_starts_1)} B2={list(c.b_starts_2)} "
                    f"diffs={list(c.b_diffs)} max_abs={c.max_abs_diff}"
                )
        print(
            f"SUMMARY T1a: leaking_pairs={len(leaks)}/{len(comps) - 1}, "
            f"largest_abs_diff={max_leak.max_abs_diff} cycles ({max_leak.name}), "
            f"clean_control_diff={clean_ctrl.max_abs_diff}"
        )
        ok = (clean_ctrl.max_abs_diff == 0) and clean_ctrl.b_ran and (len(leaks) > 0)
        if watch is not None:
            watch.end(
                "done" if ok else "failed",
                part="t1a old kernel",
                done=len(comps),
                of=len(comps),
                num={"pairs_done": len(comps), "max_diff_cycles": max_leak.max_abs_diff, "nonzero_pairs": len(leaks)},
            )
        if args.json_out:
            payload = {
                "mode": "t1a",
                "engine": args.engine,
                "computed_not_proved": True,
                "rom_label": rom_label,
                "rom_sha256": rom_sha256(rom_words),
                "seed": args.seed,
                "target_turns": args.turns,
                "clean_control_diff": clean_ctrl.max_abs_diff,
                "leaking_pairs": len(leaks),
                "total_non_control_pairs": len(comps) - 1,
                "largest_abs_diff": max_leak.max_abs_diff,
                "largest_leak_pair": max_leak.name,
                "pairs": [asdict(c) for c in comps],
            }
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        return 0 if ok else 1

    if args.mode == "t1b":
        n_rand = args.pairs if args.pairs is not None else DEFAULT_T1B_PAIRS
        pairs = generate_random_pairs(seed=args.seed, count=n_rand, quantum=args.quantum)
        comps, _ = evaluate_pairs(
            engine=args.engine,
            rom_words=rom_words,
            pairs=pairs,
            consts=consts,
            max_cycles=args.max_cycles,
            target_turns=args.turns,
            core_bin=args.core_bin,
            workers=args.workers,
            fast=fast,
            expected_period=args.period,
            watch=watch,
            watch_part="t1b random pairs",
        )
        failures = [
            c for c in comps if (not c.b_ran) or c.max_abs_diff != 0 or c.b_count_mismatch or (c.schedule_error is not None)
        ]
        max_diff = max((c.max_abs_diff for c in comps), default=0)
        print(
            f"T1b [{rom_label}] ({engine_note}): {len(comps)} pairs (seed={args.seed}), "
            f"max_diff={max_diff} cycles, failures={len(failures)}, {time.monotonic() - t0:.2f}s"
        )
        for c in failures[:10]:
            print(
                f"  DIFF [{c.name}]: b_ran={c.b_ran} B1={list(c.b_starts_1)} B2={list(c.b_starts_2)} "
                f"diffs={list(c.b_diffs)} sched={c.schedule_error}"
            )
        ok = len(failures) == 0
        if watch is not None:
            watch.end(
                "done" if ok else "failed",
                part="t1b random pairs",
                done=len(comps),
                of=len(comps),
                num={"pairs_done": len(comps), "max_diff_cycles": max_diff, "nonzero_pairs": len(failures)},
            )
        if args.json_out:
            payload = {
                "mode": "t1b",
                "engine": args.engine,
                "computed_not_proved": True,
                "rom_label": rom_label,
                "rom_sha256": rom_sha256(rom_words),
                "seed": args.seed,
                "pairs_tested": len(comps),
                "max_abs_diff": max_diff,
                "failures": len(failures),
                "period": args.period,
                "sample_failures": [asdict(c) for c in failures[:20]],
            }
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        return 0 if ok else 1

    if args.mode == "t1c":
        probes = t1c_probe_pairs(quantum=args.quantum)
        mutated_roms: dict[str, list[int]] = {}
        if args.t1c_manifest:
            raw = json.loads(args.t1c_manifest.read_text(encoding="utf-8"))
            for m_name, raw_ws in raw.items():
                mutated_roms[m_name] = [int(w, 0) & 0xFFFF_FFFF if isinstance(w, str) else int(w) & 0xFFFF_FFFF for w in raw_ws]
        else:
            for m_name in ("no_waiting", "s_too_small"):
                try:
                    mutated_roms[m_name] = mutate_fixed_turn_rom(rom_words, m_name)
                except ValueError as exc:
                    print(f"  skip auto-mutation {m_name}: {exc}")

        if not mutated_roms:
            print("ERROR: no T1c mutated ROMs available (pass --t1c-manifest JSON for custom layouts)", file=sys.stderr)
            return 2

        report_rows: list[dict[str, object]] = []
        detected_n = 0
        for idx, (m_name, m_rom) in enumerate(mutated_roms.items(), start=1):
            comps, _ = evaluate_pairs(
                engine=args.engine,
                rom_words=m_rom,
                pairs=probes,
                consts=consts,
                max_cycles=args.max_cycles,
                target_turns=args.turns,
                core_bin=args.core_bin,
                workers=args.workers,
                fast=fast,
                expected_period=args.period,
            )
            caught, diff, witness = check_mistake_detected(comps)
            if caught:
                detected_n += 1
            report_rows.append({"mistake": m_name, "detected": caught, "max_abs_diff": diff, "witness": witness})
            print(f"  T1c [{m_name:20s}] detected={caught} max_abs_diff={diff} witness={witness!r}")
            if watch is not None:
                watch.tick("t1c planted mistakes", idx, len(mutated_roms), num={"found": detected_n, "checked": idx})
        ok = detected_n == len(mutated_roms)
        print(f"SUMMARY T1c ({engine_note}): {detected_n}/{len(mutated_roms)} planted mistakes caught")
        if watch is not None:
            watch.end("done" if ok else "failed", part="t1c planted mistakes", done=len(mutated_roms), of=len(mutated_roms), num={"found": detected_n})
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps({"mode": "t1c", "engine": args.engine, "computed_not_proved": True, "rows": report_rows}, indent=2) + "\n", encoding="utf-8")
        return 0 if ok else 1

    # mode == "t5"
    specs = t5_benchmark_specs(max_cycles=max(args.max_cycles, 300_000), target_turns=args.turns)
    results = run_batch(
        engine=args.engine,
        rom_words=rom_words,
        specs=specs,
        consts=consts,
        core_bin=args.core_bin,
        workers=args.workers,
        fast=fast,
    )
    rows = []
    print(f"T5 wait-cycle share [{rom_label}] ({engine_note}):")
    for sp in specs:
        r = results[sp.name]
        row = {
            "name": r.name,
            "end": r.end,
            "boot_tick": r.boot_tick,
            "total_cycles": r.total_cycles,
            "post_boot_cycles": r.post_boot_cycles,
            "wait_cycles": r.wait_cycles,
            "wait_share_post_boot": round(r.wait_share_post_boot, 6),
            "wait_share_total": round(r.wait_share_total, 6),
            "turns": len(r.turns),
            "mti_irqs": r.mti_irqs,
        }
        rows.append(row)
        print(
            f"  [{r.name:22s}] end={r.end:5s} total={r.total_cycles:7d} post_boot={r.post_boot_cycles:7d} "
            f"wait={r.wait_cycles:6d} share_post={100.0 * r.wait_share_post_boot:6.2f}% "
            f"share_total={100.0 * r.wait_share_total:6.2f}%"
        )
    if args.period and args.quantum:
        worst_case = max(0.0, (args.period - args.quantum) / args.period)
        print(f"  theoretical worst-case active wait bound from (S={args.period}, Q={args.quantum}): <= {100.0 * worst_case:.2f}% (100% on idle turns)")
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps({"mode": "t5", "engine": args.engine, "computed_not_proved": True, "rom_label": rom_label, "rows": rows}, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
