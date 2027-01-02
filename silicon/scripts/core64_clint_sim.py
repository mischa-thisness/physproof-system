#!/usr/bin/env python3
"""Clean-room, zero-dependency, cycle-accurate Python simulator of `PhysProofSoC.Core64Clint.coreClint`
(`silicon/rtl/pp_rv64im_clint_core.v`).

Faithfully implements every register, combinational wire, phase transition (`FETCH`, `DECODE`, `EXEC`,
`MEM`, `MULDIV`, `HALTED`, `TRAP`, `WALK`, `ENTRY`), 3-level Sv39 walk, 8-entry priority PMP, CSR,
CLINT (`tick`, `tick_held`, `msip`, `mtimecmp`, `offset`, `mtip`), `wfi` wake (even with `MIE=0`),
and UART TX output from `pp_rv64im_clint_core.v`.

Numbers produced by this simulator are computed, not proved; Verilator and Lean remain the formal
and RTL checks.
"""
from __future__ import annotations

from dataclasses import dataclass

MASK64 = (1 << 64) - 1
MASK56 = (1 << 56) - 1
MASK32 = (1 << 32) - 1
MASK16 = (1 << 16) - 1

DRAM_BASE = 0x8000_0000
DRAM_SIZE = 0x10000  # 64 KiB (8 banks x 8192 bytes)
UART_BASE = 0x1000_0000

MSIP_ADDR = 0x0200_0000
MTIMECMP_ADDR = 0x0200_4000
MTIME_ADDR = 0x0200_BFF8

PHASE_FETCH = 0
PHASE_DECODE = 1
PHASE_EXEC = 2
PHASE_MEM = 3
PHASE_MULDIV = 4
PHASE_HALTED = 5
PHASE_TRAP = 6
PHASE_WALK = 7
PHASE_ENTRY = 8

PHASE_NAMES = (
    "FETCH",
    "DECODE",
    "EXEC",
    "MEM",
    "MULDIV",
    "HALTED",
    "TRAP",
    "WALK",
    "ENTRY",
)

PRIV_U = 0
PRIV_S = 1
PRIV_M = 3

MISA_VALUE = 0x8000_0000_0014_1100
RESET_MSTATUS = 0x0000_000A_0000_1800


def _sext(val: int, bits: int) -> int:
    sign = 1 << (bits - 1)
    return ((val & ((1 << bits) - 1)) ^ sign) - sign


def _sext64(val: int, bits: int) -> int:
    return _sext(val, bits) & MASK64


def _s64(val: int) -> int:
    return val - (1 << 64) if (val & (1 << 63)) else val


def _s32(val: int) -> int:
    v = val & MASK32
    return v - (1 << 32) if (v & (1 << 31)) else v


def _csr_exists(csr_no: int) -> bool:
    return (
        (0x300 <= csr_no <= 0x306)
        or (0x340 <= csr_no <= 0x344)
        or (0x3B0 <= csr_no <= 0x3BF)
        or csr_no in (0x3A0, 0x3A2, 0x180, 0x100, 0x10A, 0x30A, 0xB00, 0x320)
        or (0x104 <= csr_no <= 0x106)
        or (0x140 <= csr_no <= 0x144)
        or (0xB02 <= csr_no <= 0xB1F)
        or (0x323 <= csr_no <= 0x33F)
        or (0xF11 <= csr_no <= 0xF15)
    )


@dataclass(frozen=True)
class StepResult:
    """Summary of one architectural step (from `begins_o` / `HALTED` to the next)."""

    start_pc: int
    start_priv: int
    start_tick: int
    end_tick: int
    cycles: int
    kind: str  # "insn", "irq", "idle", "wake"
    ir: int
    irq_code: int
    trap_cause: int | None
    trap_tval: int | None
    uart_bytes: bytes


class ExtLine:
    """External interrupt line PRNG matching `core_clint_tb.cpp` and `core_turn_tb.cpp` bit-for-bit."""

    __slots__ = ("up", "down", "state", "now")

    def __init__(self, up: int = 0, down: int = 0, name: str = "") -> None:
        self.up = up
        self.down = down
        self.state = 1
        self.now = 0
        if name:
            self.seed(name)

    def seed(self, name: str) -> None:
        self.now = 0
        state = 14695981039346656037
        for b in name.encode("utf-8"):
            state = ((state ^ b) * 1099511628211) & MASK64
        self.state = state

    def next(self) -> int:
        if self.up == 0 and self.down == 0:
            return 0
        s = self.state
        s = (s ^ ((s << 13) & MASK64)) & MASK64
        s = (s ^ (s >> 7)) & MASK64
        s = (s ^ ((s << 17) & MASK64)) & MASK64
        self.state = s
        dice = ((s * 0x2545F4914F6CDD1D) & MASK64) >> 54
        if (dice < self.down) if self.now else (dice < self.up):
            self.now ^= 1
        return self.now


class Core64ClintSim:
    """Cycle-accurate state machine matching `silicon/rtl/pp_rv64im_clint_core.v`."""

    __slots__ = (
        "phase",
        "pc",
        "ir",
        "a",
        "b",
        "hi",
        "cnt",
        "neg",
        "q_word",
        "load_off",
        "physical",
        "pa",
        "level",
        "data",
        "cause",
        "tval",
        "priv",
        "mstatus",
        "mtvec",
        "mepc",
        "mcause",
        "mtval",
        "pmpcfg0",
        "pmpaddr",
        "satp",
        "mscratch",
        "menvcfg",
        "senvcfg",
        "stvec",
        "sscratch",
        "sepc",
        "scause",
        "stval",
        "mcycle",
        "minstret",
        "irq_lines_unused",
        "held",
        "mie",
        "mip_soft",
        "ext",
        "tick",
        "tick_held",
        "msip",
        "mtimecmp",
        "offset",
        "regs",
        "mem",
        "uart_tx",
        "last_store",
        "_pmp_cache_key",
        "_pmp_entries",
    )

    def __init__(self, image: bytes | bytearray | None = None, regs: list[int] | None = None) -> None:
        self.mem = bytearray(DRAM_SIZE)
        self.regs = [0] * 32
        self.pmpaddr = [0] * 8
        self.uart_tx = bytearray()
        self.last_store: tuple[int, int] | None = None
        self._pmp_cache_key: tuple[int, ...] | None = None
        self._pmp_entries: tuple[tuple[int, int, int, int, int, bool], ...] = ()
        self.reset(image=image, regs=regs)

    def reset(self, image: bytes | bytearray | None = None, regs: list[int] | None = None) -> None:
        """Reset all architectural and microarchitectural registers identically to `if (rst)`."""
        if image is not None:
            if len(image) != DRAM_SIZE:
                raise ValueError(f"DRAM image must be {DRAM_SIZE} bytes, got {len(image)}")
            self.mem[:] = image
        else:
            self.mem[:] = bytes(DRAM_SIZE)

        if regs is not None:
            if len(regs) != 32:
                raise ValueError(f"regs must have 32 entries, got {len(regs)}")
            self.regs[:] = [r & MASK64 for r in regs]
        else:
            self.regs[:] = [0] * 32

        self.phase = PHASE_FETCH
        self.pc = DRAM_BASE
        self.ir = 0
        self.a = 0
        self.b = 0
        self.hi = 0
        self.cnt = 0
        self.neg = 0
        self.q_word = 0
        self.load_off = 0
        self.physical = 0
        self.pa = 0
        self.level = 0
        self.data = 0
        self.cause = 0
        self.tval = 0
        self.priv = PRIV_M
        self.mstatus = RESET_MSTATUS
        self.mtvec = 0
        self.mepc = 0
        self.mcause = 0
        self.mtval = 0
        self.pmpcfg0 = 0
        self.pmpaddr[:] = [0] * 8
        self.satp = 0
        self.mscratch = 0
        self.menvcfg = 0
        self.senvcfg = 0
        self.stvec = 0
        self.sscratch = 0
        self.sepc = 0
        self.scause = 0
        self.stval = 0
        self.mcycle = 0
        self.minstret = 0
        self.irq_lines_unused = 0
        self.held = 0
        self.mie = 0
        self.mip_soft = 0
        self.ext = 0
        self.tick = 0
        self.tick_held = 0
        self.msip = 0
        self.mtimecmp = MASK64
        self.offset = 0
        self.uart_tx.clear()
        self.last_store = None
        self._pmp_cache_key = None

    def load_words(self, words: dict[int, int]) -> None:
        """Load sparse 32-bit little-endian words at physical DRAM addresses (`0x8000_0000..0x8000_FFFF`)."""
        mem = self.mem
        for addr, word in words.items():
            off = addr - DRAM_BASE
            if off < 0 or off + 4 > DRAM_SIZE:
                raise ValueError(f"address {addr:#x} outside 64 KiB DRAM")
            w = word & MASK32
            mem[off] = w & 0xFF
            mem[off + 1] = (w >> 8) & 0xFF
            mem[off + 2] = (w >> 16) & 0xFF
            mem[off + 3] = (w >> 24) & 0xFF

    def read_u8(self, addr: int) -> int:
        return self.mem[addr - DRAM_BASE]

    def read_u32(self, addr: int) -> int:
        off = addr - DRAM_BASE
        m = self.mem
        return m[off] | (m[off + 1] << 8) | (m[off + 2] << 16) | (m[off + 3] << 24)

    def read_u64(self, addr: int) -> int:
        off = addr - DRAM_BASE
        return int.from_bytes(self.mem[off : off + 8], "little")

    def read_bytes(self, addr: int, length: int) -> bytes:
        off = addr - DRAM_BASE
        return bytes(self.mem[off : off + length])

    def _read_q_word(self, addr16: int) -> int:
        """Exact equivalent of latching `bank0..7[row0..7[15:3]]` and rotating by `load_off = addr[2:0]`."""
        m = self.mem
        base = addr16 & MASK16
        if base <= DRAM_SIZE - 8:
            return int.from_bytes(m[base : base + 8], "little")
        val = 0
        for j in range(8):
            val |= m[(base + j) & MASK16] << (8 * j)
        return val

    def _refresh_pmp_cache(self) -> tuple[tuple[int, int, int, int, int, bool], ...]:
        key = (self.pmpcfg0, *self.pmpaddr)
        if self._pmp_cache_key == key:
            return self._pmp_entries
        entries = []
        pmpcfg0 = self.pmpcfg0
        pmpaddr = self.pmpaddr
        for i in range(8):
            cfg = (pmpcfg0 >> (8 * i)) & 0xFF
            pa_i = pmpaddr[i]
            top = (pa_i << 2) & MASK64
            a_bit4 = (cfg >> 4) & 1
            a_bit3 = (cfg >> 3) & 1
            if a_bit3:
                keep = (~(((pa_i ^ ((pa_i + 1) & MASK64)) << 2) | 3)) & MASK64
            else:
                keep = (~3) & MASK64
            all_ones = bool(a_bit3 and ((pa_i & 0x001F_FFFF_FFFF_FFFF) == 0x001F_FFFF_FFFF_FFFF))
            entries.append((cfg, a_bit4, a_bit3, top, keep, all_ones))
        self._pmp_entries = tuple(entries)
        self._pmp_cache_key = key
        return self._pmp_entries

    def _pmp_check_at(self, at: int, acc_priv: int, in_fetch: bool, exec_store: bool) -> tuple[int, bool]:
        entries = self._refresh_pmp_cache()
        prev_below = False
        for i, (cfg, a_bit4, a_bit3, top, keep, all_ones) in enumerate(entries):
            below = at < top
            if a_bit4:
                matched = all_ones or (((at ^ top) & keep) == 0)
            else:
                matched = bool(a_bit3) and (not prev_below) and below
            if matched:
                if acc_priv == PRIV_M and (cfg & 0x80) == 0:
                    return i, True
                if in_fetch:
                    return i, bool(cfg & 4)
                if exec_store:
                    return i, bool(cfg & 2)
                return i, bool(cfg & 1)
            prev_below = below
        return 8, acc_priv == PRIV_M

    def _pmp_eval(
        self,
        addr: int,
        size: int,
        acc_priv: int,
        in_fetch: bool,
        exec_store: bool,
        crosses: bool,
        need_walk: bool,
    ) -> tuple[bool, bool, bool, bool, int, int, int]:
        pmp_span = size + (addr & 3)
        pmp_at0 = addr & ~3
        pmp_at1 = (pmp_at0 + 4) & MASK64
        pmp_at2 = (pmp_at0 + 8) & MASK64
        pmp_first0, pmp_ok0 = self._pmp_check_at(pmp_at0, acc_priv, in_fetch, exec_store)
        aligned = ((addr & 7) & size) == 0
        if pmp_span >= 4 or (aligned and size == 7):
            pmp_first1, pmp_ok1 = self._pmp_check_at(pmp_at1, acc_priv, in_fetch, exec_store)
        else:
            pmp_first1, pmp_ok1 = pmp_first0, True
        if pmp_span >= 8:
            _, pmp_ok2 = self._pmp_check_at(pmp_at2, acc_priv, in_fetch, exec_store)
        else:
            pmp_ok2 = True
        permitted = (
            pmp_ok0
            and ((pmp_span < 4) or pmp_ok1)
            and ((pmp_span < 8) or pmp_ok2)
            and (not (aligned and size == 7 and (pmp_first0 != pmp_first1)))
            and (not (crosses or need_walk))
        )
        return permitted, pmp_ok0, pmp_ok1, pmp_ok2, pmp_span, pmp_at1, pmp_at2

    # --- Combinational outputs matching `pp_rv64im_clint_core.v` ports ---

    @property
    def phase_o(self) -> int:
        return self.phase

    @property
    def begins_o(self) -> bool:
        return self.phase == PHASE_FETCH and not self.physical

    @property
    def pc_o(self) -> int:
        return self.pc

    @property
    def cause_o(self) -> int:
        return self.cause

    @property
    def tval_o(self) -> int:
        return self.tval

    @property
    def tick_o(self) -> int:
        return self.tick

    @property
    def mtime_o(self) -> int:
        return (self.tick + self.offset) & MASK64

    @property
    def mtimecmp_o(self) -> int:
        return self.mtimecmp

    @property
    def msip_o(self) -> int:
        return self.msip

    @property
    def offset_o(self) -> int:
        return self.offset

    @property
    def ext_o(self) -> int:
        return self.ext

    @property
    def lines_o(self) -> int:
        clint_mtip = 0 if self.mtime_o < self.mtimecmp else 1
        return (self.ext << 2) | (clint_mtip << 1) | self.msip

    @property
    def mie_o(self) -> int:
        return self.mie

    @property
    def mip_o(self) -> int:
        lines = self.lines_o
        return self.mip_soft | ((lines & 4) << 9) | ((lines & 2) << 6) | ((lines & 1) << 3)

    @property
    def irq_pend_o(self) -> int:
        return self.mip_o & self.mie

    @property
    def irq_take_o(self) -> bool:
        irq_some = self.irq_pend_o != 0
        irq_on = (self.priv != PRIV_M) or bool(self.mstatus & 8)
        return self.begins_o and irq_on and irq_some

    @property
    def irq_wake_o(self) -> bool:
        return self.phase == PHASE_HALTED and self.irq_pend_o != 0

    @property
    def irq_code_o(self) -> int:
        p = self.irq_pend_o
        if p & (1 << 11):
            return 11
        if p & (1 << 3):
            return 3
        if p & (1 << 7):
            return 7
        if p & (1 << 9):
            return 9
        if p & (1 << 1):
            return 1
        return 5

    def snapshot(self) -> dict[str, object]:
        """Full architectural + microarchitectural state snapshot for exact equivalence checks."""
        return {
            "phase": self.phase,
            "pc": self.pc,
            "ir": self.ir,
            "a": self.a,
            "b": self.b,
            "hi": self.hi,
            "cnt": self.cnt,
            "neg": self.neg,
            "q_word": self.q_word,
            "load_off": self.load_off,
            "physical": self.physical,
            "pa": self.pa,
            "level": self.level,
            "data": self.data,
            "cause": self.cause,
            "tval": self.tval,
            "priv": self.priv,
            "mstatus": self.mstatus,
            "mtvec": self.mtvec,
            "mepc": self.mepc,
            "mcause": self.mcause,
            "mtval": self.mtval,
            "pmpcfg0": self.pmpcfg0,
            "pmpaddr": tuple(self.pmpaddr),
            "satp": self.satp,
            "mscratch": self.mscratch,
            "menvcfg": self.menvcfg,
            "senvcfg": self.senvcfg,
            "stvec": self.stvec,
            "sscratch": self.sscratch,
            "sepc": self.sepc,
            "scause": self.scause,
            "stval": self.stval,
            "mcycle": self.mcycle,
            "minstret": self.minstret,
            "held": self.held,
            "mie": self.mie,
            "mip_soft": self.mip_soft,
            "ext": self.ext,
            "tick": self.tick,
            "tick_held": self.tick_held,
            "msip": self.msip,
            "mtimecmp": self.mtimecmp,
            "offset": self.offset,
            "regs": tuple(self.regs),
            "uart_tx": bytes(self.uart_tx),
        }

    def step_cycle(self, irq_ext: int = 0) -> tuple[bool, int]:
        """Advance the circuit by exactly one rising clock edge.

        Phase-dispatched exact transcription of `pp_rv64im_clint_core.v`.
        Returns `(uart_valid, uart_byte)` asserted during this cycle.
        """
        self.last_store = None
        phase = self.phase
        pc = self.pc
        tick = self.tick
        offset = self.offset
        clint_mtime = (tick + offset) & MASK64
        clint_mtip = 0 if clint_mtime < self.mtimecmp else 1
        lines = (self.ext << 2) | (clint_mtip << 1) | self.msip

        # --- Fast exact phase: DECODE (phase == 1) ---
        if phase == PHASE_DECODE:
            word = self.q_word & MASK32
            w_rs1 = (word >> 15) & 0x1F
            w_rs2 = (word >> 20) & 0x1F
            regs = self.regs
            addr = self.pa if self.physical else pc
            self.phase = PHASE_EXEC
            self.ir = word
            self.a = 0 if w_rs1 == 0 else regs[w_rs1]
            self.b = 0 if w_rs2 == 0 else regs[w_rs2]
            self.hi = 0
            self.cnt = 0x40
            self.q_word = self._read_q_word(addr & MASK16)
            self.load_off = addr & 7
            self.physical = 0
            self.pa = (((self.satp & 0xFFF_FFFF_FFFF) << 12) | (((pc >> 30) & 0x1FF) << 3)) & MASK56
            self.level = 2
            self.data = 0
            self.cause = 1
            self.tval = pc
            self.irq_lines_unused = lines
            self.ext = irq_ext & 1
            self.tick = (tick + 1) & MASK64
            return False, 0

        # --- Fast exact phase: FETCH (phase == 0) ---
        if phase == PHASE_FETCH:
            physical = self.physical
            begins = physical == 0
            priv = self.priv
            mstatus = self.mstatus
            satp = self.satp
            mip = self.mip_soft | ((lines & 4) << 9) | ((lines & 2) << 6) | ((lines & 1) << 3)
            irq_pend = mip & self.mie
            irq_take = begins and ((priv != PRIV_M) or bool(mstatus & 8)) and (irq_pend != 0)
            need_walk = begins and bool((satp >> 63) & 1) and (priv != PRIV_M)
            va_hi = pc >> 38
            start_walk = need_walk and (va_hi == 0 or va_hi == 0x3FF_FFFF)

            addr = self.pa if physical else pc
            last = (addr + 3) & MASK64
            crosses = bool(physical) and bool(((addr >> 12) ^ (last >> 12)) & 1)
            in_ram = ((addr >> 16) == 0x8000) and ((last >> 16) == 0x8000)

            if irq_take:
                if irq_pend & (1 << 11):
                    irq_code = 11
                elif irq_pend & (1 << 3):
                    irq_code = 3
                elif irq_pend & (1 << 7):
                    irq_code = 7
                elif irq_pend & (1 << 9):
                    irq_code = 9
                elif irq_pend & (1 << 1):
                    irq_code = 1
                else:
                    irq_code = 5
                mtvec = self.mtvec
                self.phase = PHASE_FETCH
                self.pc = ((mtvec & ~3) + ((irq_code << 2) if (mtvec & 1) else 0)) & MASK64
                self.priv = PRIV_M
                self.mstatus = (mstatus & 0xFFFF_FFFF_FFFF_E777) | (priv << 11) | ((mstatus & 8) << 4)
                self.mepc = pc
                self.mcause = (1 << 63) | irq_code
                self.mtval = 0
                self.physical = 0
            else:
                if start_walk:
                    self.phase = PHASE_WALK
                    self.physical = 1
                    acc_cause = 0xC
                else:
                    permitted, pmp_ok0, _, _, _, _, _ = self._pmp_eval(addr, 3, priv, True, False, crosses, need_walk)
                    self.phase = PHASE_DECODE if (permitted and in_ram) else PHASE_TRAP
                    self.physical = 0
                    if need_walk:
                        acc_cause = 0xC
                    elif crosses and pmp_ok0:
                        acc_cause = 4
                    else:
                        acc_cause = 1
                self.cause = acc_cause
                if begins:
                    self.mcycle = (self.mcycle + 1) & MASK64
                    self.minstret = (self.minstret + 1) & MASK64
                    self.held = lines
                    self.tick_held = tick

            if irq_take:
                self.cause = 0xC if need_walk else 1
                self.held = lines
                self.tick_held = tick

            self.hi = 0
            self.cnt = 0x40
            self.q_word = self._read_q_word(addr & MASK16)
            self.load_off = addr & 7
            self.pa = (((satp & 0xFFF_FFFF_FFFF) << 12) | (((pc >> 30) & 0x1FF) << 3)) & MASK56
            self.level = 2
            self.data = 0
            self.tval = pc
            self.irq_lines_unused = lines
            self.ext = irq_ext & 1
            self.tick = (tick + 1) & MASK64
            return False, 0

        # --- Fast exact phase: MEM (phase == 3) ---
        if phase == PHASE_MEM:
            ir = self.ir
            f3 = (ir >> 12) & 7
            rd = (ir >> 7) & 0x1F
            q_word = self.q_word
            if rd != 0:
                if f3 == 0:
                    loaded = _sext64(q_word & 0xFF, 8)
                elif f3 == 1:
                    loaded = _sext64(q_word & 0xFFFF, 16)
                elif f3 == 2:
                    loaded = _sext64(q_word & MASK32, 32)
                elif f3 == 3:
                    loaded = q_word
                elif f3 == 4:
                    loaded = q_word & 0xFF
                elif f3 == 5:
                    loaded = q_word & 0xFFFF
                elif f3 == 6:
                    loaded = q_word & MASK32
                else:
                    loaded = q_word
                self.regs[rd] = loaded
            addr = self.pa if self.physical else pc
            self.phase = PHASE_FETCH
            self.pc = (pc + 4) & MASK64
            self.hi = 0
            self.cnt = 0x40
            self.q_word = self._read_q_word(addr & MASK16)
            self.load_off = addr & 7
            self.physical = 0
            self.pa = (((self.satp & 0xFFF_FFFF_FFFF) << 12) | (((pc >> 30) & 0x1FF) << 3)) & MASK56
            self.level = 2
            self.data = 0
            self.cause = 1
            self.tval = pc
            self.irq_lines_unused = lines
            self.ext = irq_ext & 1
            self.tick = (tick + 1) & MASK64
            return False, 0

        # --- Fast exact phase: MULDIV (phase == 4) ---
        if phase == PHASE_MULDIV:
            ir = self.ir
            op3 = bool((ir >> 3) & 1)
            f3 = (ir >> 12) & 7
            rd = (ir >> 7) & 0x1F
            a = self.a
            b = self.b
            hi = self.hi
            cnt = self.cnt
            md_done = cnt == 0
            if f3 & 4:
                md_rest = (hi << 1) | ((a >> 63) & 1)
                md_fits = md_rest >= b
                next_a = ((a << 1) | (1 if md_fits else 0)) & MASK64
                next_hi = ((md_rest - b) if md_fits else md_rest) & MASK64
            else:
                md_sum = hi + (b if (a & 1) else 0)
                next_a = ((md_sum & 1) << 63) | (a >> 1)
                next_hi = (md_sum >> 1) & MASK64
            if md_done:
                if rd != 0:
                    md_sel = a if f3 in (0, 4, 5) else hi
                    md_carry = bool(f3 & 4) or (a == 0)
                    md_signed = (((~md_sel & MASK64) + (1 if md_carry else 0)) & MASK64) if self.neg else md_sel
                    self.regs[rd] = _sext64(md_signed & MASK32, 32) if op3 else md_signed
                self.phase = PHASE_FETCH
                self.pc = (pc + 4) & MASK64
            addr = self.pa if self.physical else pc
            self.a = next_a
            self.hi = next_hi
            self.cnt = (cnt - 1) & 0x7F
            self.q_word = self._read_q_word(addr & MASK16)
            self.load_off = addr & 7
            self.physical = 0
            self.pa = (((self.satp & 0xFFF_FFFF_FFFF) << 12) | (((pc >> 30) & 0x1FF) << 3)) & MASK56
            self.level = 2
            self.data = 0
            self.cause = 1
            self.tval = pc
            self.irq_lines_unused = lines
            self.ext = irq_ext & 1
            self.tick = (tick + 1) & MASK64
            return False, 0

        # --- Fast exact phase: HALTED (phase == 5) ---
        if phase == PHASE_HALTED:
            mip = self.mip_soft | ((lines & 4) << 9) | ((lines & 2) << 6) | ((lines & 1) << 3)
            irq_wake = (mip & self.mie) != 0
            addr = self.pa if self.physical else pc
            if irq_wake:
                self.phase = PHASE_FETCH
            self.hi = 0
            self.cnt = 0x40
            self.q_word = self._read_q_word(addr & MASK16)
            self.load_off = addr & 7
            self.physical = 0
            self.pa = (((self.satp & 0xFFF_FFFF_FFFF) << 12) | (((pc >> 30) & 0x1FF) << 3)) & MASK56
            self.level = 2
            self.data = 0
            self.cause = 1
            self.tval = pc
            self.irq_lines_unused = lines
            self.ext = irq_ext & 1
            self.tick = (tick + 1) & MASK64
            return False, 0

        # --- Fast exact phase: TRAP (phase == 6) ---
        if phase == PHASE_TRAP:
            mstatus = self.mstatus
            priv = self.priv
            addr = self.pa if self.physical else pc
            self.phase = PHASE_FETCH
            self.pc = self.mtvec & ~3
            self.priv = PRIV_M
            self.mstatus = (mstatus & 0xFFFF_FFFF_FFFF_E777) | (priv << 11) | ((mstatus & 8) << 4)
            self.mepc = pc
            self.mcause = self.cause
            self.mtval = self.tval
            self.minstret = (self.minstret - 1) & MASK64
            self.hi = 0
            self.cnt = 0x40
            self.q_word = self._read_q_word(addr & MASK16)
            self.load_off = addr & 7
            self.physical = 0
            self.pa = (((self.satp & 0xFFF_FFFF_FFFF) << 12) | (((pc >> 30) & 0x1FF) << 3)) & MASK56
            self.level = 2
            self.data = 0
            self.cause = 1
            self.tval = pc
            self.irq_lines_unused = lines
            self.ext = irq_ext & 1
            self.tick = (tick + 1) & MASK64
            return False, 0

        # --- Fast exact phases: WALK (7) and ENTRY (8) ---
        if phase == PHASE_WALK or phase == PHASE_ENTRY:
            data = self.data
            data_side = data != 0
            if data_side:
                ir = self.ir
                is_store = (ir & 0x7F) == 0x23 and (((ir >> 12) & 7) in (0, 1, 2, 3))
                if is_store:
                    imm = _sext64(((ir >> 20) & 0xFE0) | ((ir >> 7) & 0x1F), 12)
                else:
                    imm = _sext64((ir >> 20) & 0xFFF, 12)
                vaddr = (self.a + imm) & MASK64
            else:
                is_store = False
                vaddr = pc

            physical = self.physical
            addr = self.pa if physical else vaddr
            level = self.level

            if phase == PHASE_WALK:
                last = (addr + 7) & MASK64
                crosses = bool(physical) and bool(((addr >> 12) ^ (last >> 12)) & 1)
                in_ram = ((addr >> 16) == 0x8000) and ((last >> 16) == 0x8000)
                permitted, pmp_ok0, _, _, _, _, _ = self._pmp_eval(addr, 7, PRIV_S, False, False, crosses, False)
                self.phase = PHASE_ENTRY if (permitted and in_ram) else PHASE_TRAP
                if crosses and pmp_ok0:
                    acc_cause = 0x4 | ((1 if is_store else 0) << 1)
                elif data_side:
                    acc_cause = 0x5 | ((1 if is_store else 0) << 1)
                else:
                    acc_cause = 1
                self.pa = (((self.satp & 0xFFF_FFFF_FFFF) << 12) | (((vaddr >> 30) & 0x1FF) << 3)) & MASK56
                self.level = level
                self.cause = acc_cause
            else:
                # PHASE_ENTRY
                pte = self.q_word
                pte_leaf = bool(((pte >> 1) & 1) | ((pte >> 3) & 1))
                mstatus = self.mstatus
                priv = self.priv
                acc_priv = (
                    (((mstatus >> 11) & 3) if (priv == PRIV_M and bool((mstatus >> 17) & 1)) else priv)
                    if data_side
                    else priv
                )
                if data_side:
                    rw_ok = bool(((pte >> 2) & 1) and ((pte >> 7) & 1)) if is_store else bool(
                        ((pte >> 1) & 1) or (((mstatus >> 19) & 1) and ((pte >> 3) & 1))
                    )
                else:
                    rw_ok = bool((pte >> 3) & 1)
                u_bit = bool((pte >> 4) & 1)
                u_ok = u_bit if (acc_priv == PRIV_U) else ((not u_bit) or (data_side and bool((mstatus >> 18) & 1)))
                pte_allows = bool((pte >> 6) & 1) and rw_ok and u_ok
                bad_hdr = (not bool(pte & 1)) or ((not bool((pte >> 1) & 1)) and bool((pte >> 2) & 1)) or ((pte >> 54) != 0)
                if pte_leaf:
                    pte_fault = (
                        bad_hdr
                        or (not pte_allows)
                        or ((level != 0) and (((pte >> 10) & 0x1FF) != 0))
                        or (bool((level >> 1) & 1) and (((pte >> 19) & 0x1FF) != 0))
                    )
                else:
                    pte_fault = bad_hdr or (level == 0) or u_bit or bool((pte >> 6) & 1) or bool((pte >> 7) & 1)

                if pte_fault:
                    self.phase = PHASE_TRAP
                elif pte_leaf:
                    self.phase = PHASE_EXEC if data else PHASE_FETCH
                else:
                    self.phase = PHASE_WALK

                ppn2 = (pte >> 28) & 0x3FF_FFFF
                ppn1 = ((vaddr >> 21) & 0x1FF) if (pte_leaf and bool((level >> 1) & 1)) else ((pte >> 19) & 0x1FF)
                ppn0 = ((vaddr >> 12) & 0x1FF) if (pte_leaf and (level != 0)) else ((pte >> 10) & 0x1FF)
                low12 = (
                    (vaddr & 0xFFF)
                    if pte_leaf
                    else ((((vaddr >> 21) & 0x1FF) if bool((level >> 1) & 1) else ((vaddr >> 12) & 0x1FF)) << 3)
                )
                self.pa = ((ppn2 << 30) | (ppn1 << 21) | (ppn0 << 12) | low12) & MASK56
                self.level = (level - 1) & 3
                self.cause = 0xC | ((1 if (data_side and is_store) else 0) << 1) | (1 if data_side else 0)

            self.hi = 0
            self.cnt = 0x40
            self.q_word = self._read_q_word(addr & MASK16)
            self.load_off = addr & 7
            self.physical = 1
            self.data = 1 if data_side else 0
            self.tval = vaddr
            self.irq_lines_unused = lines
            self.ext = irq_ext & 1
            self.tick = (tick + 1) & MASK64
            return False, 0

        # --- Full EXEC phase (phase == 2) ---
        ir = self.ir
        a = self.a
        b = self.b
        physical = self.physical
        priv = self.priv
        mstatus = self.mstatus
        satp = self.satp
        pmpcfg0 = self.pmpcfg0

        op = ir & 0x7F
        f3 = (ir >> 12) & 7
        f7 = (ir >> 25) & 0x7F
        rd = (ir >> 7) & 0x1F
        rs1 = (ir >> 15) & 0x1F
        csr_no = (ir >> 20) & 0xFFF

        imm_i = (ir >> 20) & 0xFFF
        imm_s = ((ir >> 20) & 0xFE0) | ((ir >> 7) & 0x1F)
        imm_b = (
            (((ir >> 31) & 1) << 12)
            | (((ir >> 7) & 1) << 11)
            | (((ir >> 25) & 0x3F) << 5)
            | (((ir >> 8) & 0xF) << 1)
        )
        imm_j = (
            (((ir >> 31) & 1) << 20)
            | (((ir >> 12) & 0xFF) << 12)
            | (((ir >> 20) & 1) << 11)
            | (((ir >> 21) & 0x3FF) << 1)
        )
        imm_u = ir & 0xFFFF_F000

        imm_ix = _sext64(imm_i, 12)
        imm_sx = _sext64(imm_s, 12)
        imm_bx = _sext64(imm_b, 13)
        imm_jx = _sext64(imm_j, 21)
        imm_ux = _sext64(imm_u, 32)
        imm_iw = _sext(imm_i, 12) & MASK32

        is_lui = op == 0x37
        is_auipc = op == 0x17
        is_jal = op == 0x6F
        is_jalr = op == 0x67 and f3 == 0
        is_branch = op == 0x63 and f3 in (0, 1, 4, 5, 6, 7)
        is_load = op == 0x03 and f3 in (0, 1, 2, 3, 4, 5, 6)
        is_store = op == 0x23 and f3 in (0, 1, 2, 3)
        ir_hi6 = (ir >> 26) & 0x3F
        is_imm = op == 0x13 and (
            f3 in (0, 2, 3, 4, 6, 7)
            or (f3 == 1 and ir_hi6 == 0)
            or (f3 == 5 and ir_hi6 in (0, 0x10))
        )
        is_reg = op == 0x33 and (f7 == 0 or (f7 == 0x20 and f3 in (0, 5)))
        is_imm_w = op == 0x1B and (f3 == 0 or (f3 == 1 and f7 == 0) or (f3 == 5 and f7 in (0, 0x20)))
        is_reg_w = op == 0x3B and ((f7 == 0 and f3 in (0, 1, 5)) or (f7 == 0x20 and f3 in (0, 5)))
        is_fence = (op == 0x0F and f3 in (0, 1)) or (
            op == 0x73
            and f3 == 0
            and f7 == 0x09
            and rd == 0
            and not (priv == PRIV_U or (priv == PRIV_S and bool((mstatus >> 20) & 1)))
        )
        is_ecall = ir == 0x0000_0073
        is_ebreak = ir == 0x0010_0073
        is_wfi = (ir == 0x1050_0073) and not (priv == PRIV_U or (priv == PRIV_S and bool((mstatus >> 21) & 1)))
        is_mul_div = (f7 == 1) and (op == 0x33 or (op == 0x3B and f3 in (0, 4, 5, 6, 7)))

        csr_writes = ((f3 & 3) == 1) or (rs1 != 0)
        csr_min_priv = PRIV_M if (csr_no == 0x180 and bool((mstatus >> 20) & 1)) else ((csr_no >> 8) & 3)
        csr_ok = (priv >= csr_min_priv) and (not (csr_writes and ((csr_no >> 10) & 3) == 3)) and _csr_exists(csr_no)
        is_csr = (op == 0x73) and (f3 in (1, 2, 3, 5, 6, 7)) and csr_ok
        is_mret = (ir == 0x3020_0073) and (priv == PRIV_M)
        is_sret = (ir == 0x1020_0073) and not (priv == PRIV_U or (priv == PRIV_S and bool((mstatus >> 22) & 1)))
        illegal = not (
            is_lui
            or is_auipc
            or is_jal
            or is_jalr
            or is_branch
            or is_load
            or is_store
            or is_imm
            or is_reg
            or is_imm_w
            or is_reg_w
            or is_fence
            or is_ecall
            or is_ebreak
            or is_wfi
            or is_mul_div
            or is_csr
            or is_mret
            or is_sret
        )

        # Memory / PMP / Sv39 checks (only meaningful for load/store, except `addr` feeds `q_word` unconditionally)
        vaddr = (a + (imm_sx if is_store else imm_ix)) & MASK64
        acc_priv = ((mstatus >> 11) & 3) if (priv == PRIV_M and bool((mstatus >> 17) & 1)) else priv
        need_walk = (is_load or is_store) and (physical == 0) and bool((satp >> 63) & 1) and (acc_priv != PRIV_M)
        va_hi = vaddr >> 38
        start_walk = need_walk and (va_hi == 0 or va_hi == 0x3FF_FFFF)

        size = (((f3 & 1) & ((f3 >> 1) & 1)) << 2) | (((f3 >> 1) & 1) << 1) | ((f3 & 1) | ((f3 >> 1) & 1))
        addr = self.pa if physical else vaddr
        last = (addr + size) & MASK64
        crosses = bool(physical) and bool(((addr >> 12) ^ (last >> 12)) & 1)
        in_ram = ((addr >> 16) == 0x8000) and ((last >> 16) == 0x8000)
        is_uart = (addr >> 3) == 0x0200_0000
        aligned = ((addr & 7) & size) == 0

        if is_load or is_store:
            permitted, pmp_ok0, pmp_ok1, pmp_ok2, pmp_span, pmp_at1, pmp_at2 = self._pmp_eval(
                addr, size, acc_priv, False, is_store, crosses, need_walk
            )
            if crosses or need_walk or (not in_ram) or aligned or (not pmp_ok0):
                fault_addr = addr
            elif (pmp_span >= 4) and (not pmp_ok1):
                fault_addr = pmp_at1
            elif (pmp_span >= 8) and (not pmp_ok2):
                fault_addr = pmp_at2
            else:
                fault_addr = addr
            fault_va = ((vaddr & ~0xFFF) | (fault_addr & 0xFFF)) if physical else fault_addr
            if need_walk:
                acc_cause = 0xD | ((1 if is_store else 0) << 1)
            elif crosses and pmp_ok0:
                acc_cause = 0x4 | ((1 if is_store else 0) << 1)
            else:
                acc_cause = 0x5 | ((1 if is_store else 0) << 1)
        else:
            permitted = False
            fault_va = vaddr
            acc_cause = 5

        is_byte = (f3 & 3) == 0
        load_uart = is_load and is_byte and is_uart
        store_uart = is_store and is_byte and permitted and is_uart
        mem_fault = (is_load or is_store) and not (permitted and (in_ram or (is_byte and is_uart)))
        start_load = is_load and permitted and in_ram
        store = is_store and permitted and in_ram

        # CLINT decode
        clint_at_msip = (addr == MSIP_ADDR) and (size == 3)
        clint_at_cmp = ((addr >> 3) == 0x0040_0800) and aligned and bool(size & 2)
        clint_at_time = ((addr >> 3) == 0x0040_17FF) and aligned and bool(size & 2)
        clint_dev = (is_load or is_store) and permitted and (clint_at_msip or clint_at_cmp or clint_at_time)
        clint_put = clint_dev and is_store
        clint_loaded = 0
        clint_new = 0
        if clint_dev:
            if clint_at_msip:
                clint_old = self.msip
            elif clint_at_cmp:
                clint_old = self.mtimecmp
            else:
                clint_old = (self.tick_held + offset) & MASK64
            clint_word = ((clint_old >> 32) if ((addr >> 2) & 1) else clint_old) & MASK32
            if size & 4:
                clint_loaded = clint_old
                clint_new = b
            else:
                clint_loaded = clint_word if (f3 & 4) else _sext64(clint_word, 32)
                if (addr >> 2) & 1:
                    clint_new = ((b & MASK32) << 32) | (clint_old & MASK32)
                else:
                    clint_new = (clint_old & 0xFFFF_FFFF_0000_0000) | (b & MASK32)

        # CSR read/write
        csr_rd = 0
        csr_new = 0
        csr_we = is_csr and csr_writes
        irq_access = is_csr and (csr_no in (0x304, 0x344))
        irq_old = 0
        irq_new = 0
        irq_we = False
        if is_csr:
            if csr_no == 0x300:
                csr_rd = mstatus
            elif csr_no == 0x301:
                csr_rd = MISA_VALUE
            elif csr_no == 0x305:
                csr_rd = self.mtvec
            elif csr_no == 0x341:
                csr_rd = self.mepc
            elif csr_no == 0x342:
                csr_rd = self.mcause
            elif csr_no == 0x343:
                csr_rd = self.mtval
            elif csr_no == 0x3A0:
                csr_rd = pmpcfg0
            elif 0x3B0 <= csr_no <= 0x3B7:
                csr_rd = self.pmpaddr[csr_no - 0x3B0]
            elif csr_no == 0x180:
                csr_rd = satp
            elif csr_no == 0xB00:
                csr_rd = self.mcycle
            elif csr_no == 0xB02:
                csr_rd = self.minstret
            elif csr_no == 0x100:
                csr_rd = mstatus & 0x0000_0002_000D_E122
            elif csr_no == 0x340:
                csr_rd = self.mscratch
            elif csr_no == 0x30A:
                csr_rd = self.menvcfg
            elif csr_no == 0x10A:
                csr_rd = self.senvcfg
            elif csr_no == 0x105:
                csr_rd = self.stvec
            elif csr_no == 0x140:
                csr_rd = self.sscratch
            elif csr_no == 0x141:
                csr_rd = self.sepc
            elif csr_no == 0x142:
                csr_rd = self.scause
            elif csr_no == 0x143:
                csr_rd = self.stval

            csr_src = rs1 if (f3 & 4) else a
            if f3 & 2:
                csr_new = (csr_rd & (~csr_src & MASK64)) if (f3 & 1) else (csr_rd | csr_src)
            else:
                csr_new = csr_src

            if irq_access:
                held = self.held
                mip_held = self.mip_soft | ((held & 4) << 9) | ((held & 2) << 6) | ((held & 1) << 3)
                irq_old = self.mie if csr_no == 0x304 else mip_held
                if f3 & 2:
                    irq_new = (irq_old & (~csr_src & MASK64)) if (f3 & 1) else (irq_old | csr_src)
                else:
                    irq_new = csr_src
                irq_we = csr_writes

        returns = is_mret or is_sret

        # Branch / Jump
        pc4 = (pc + 4) & MASK64
        target = ((a + imm_ix) & ~1 & MASK64) if is_jalr else ((pc + (imm_jx if is_jal else imm_bx)) & MASK64)
        if is_branch:
            if f3 & 4:
                cmp_res = (a < b) if (f3 & 2) else (_s64(a) < _s64(b))
            else:
                cmp_res = a == b
            taken = cmp_res ^ bool(f3 & 1)
        else:
            taken = False
        jump = is_jal or is_jalr or taken
        misaligned = jump and ((target & 3) != 0)
        npc = (((self.mepc if is_mret else self.sepc) & ~3) & MASK64) if returns else (target if jump else pc4)

        trap = illegal or is_ecall or is_ebreak or misaligned or mem_fault
        md_start = is_mul_div

        # MULDIV prep (`neg` updates in every EXEC cycle in Verilog)
        aw = a & MASK32
        bw = b & MASK32
        op3 = bool((op >> 3) & 1)
        md_a = (_sext64(aw, 32) if f3 in (1, 2, 4, 6) else aw) if op3 else a
        md_b = (_sext64(bw, 32) if f3 in (1, 4, 6) else bw) if op3 else b
        md_neg_a = (f3 in (1, 2, 4, 6)) and bool((md_a >> 63) & 1)
        md_neg_b = (f3 in (1, 4, 6)) and bool((md_b >> 63) & 1)
        if f3 & 4:
            md_neg = md_neg_a if (f3 & 2) else ((md_neg_a ^ md_neg_b) and (md_b != 0))
        else:
            md_neg = md_neg_a ^ md_neg_b

        write_rd = (
            (rd != 0)
            and (not trap)
            and (
                is_lui
                or is_auipc
                or is_jal
                or is_jalr
                or is_imm
                or is_reg
                or is_imm_w
                or is_reg_w
                or load_uart
                or is_csr
            )
        )
        result = 0
        if write_rd:
            if is_csr:
                result = csr_rd
            elif is_lui:
                result = imm_ux
            elif is_auipc:
                result = (pc + imm_ux) & MASK64
            elif is_jal or is_jalr:
                result = pc4
            elif is_imm_w or is_reg_w:
                op_bw = bw if is_reg_w else imm_iw
                shamtw = (b & 0x1F) if is_reg_w else ((ir >> 20) & 0x1F)
                if f3 == 0:
                    alu_w = ((aw - op_bw) if (is_reg_w and bool((ir >> 30) & 1)) else (aw + op_bw)) & MASK32
                elif f3 == 1:
                    alu_w = (aw << shamtw) & MASK32
                else:
                    alu_w = ((_s32(aw) >> shamtw) & MASK32) if bool((ir >> 30) & 1) else (aw >> shamtw)
                result = _sext64(alu_w, 32)
            elif is_load:
                result = 0x60 if ((addr & 7) == 5) else 0
            else:
                op_b = b if is_reg else imm_ix
                shamt = (b & 0x3F) if is_reg else ((ir >> 20) & 0x3F)
                if f3 == 0:
                    result = ((a - op_b) if (is_reg and bool((ir >> 30) & 1)) else (a + op_b)) & MASK64
                elif f3 == 1:
                    result = (a << shamt) & MASK64
                elif f3 == 2:
                    result = 1 if (_s64(a) < _s64(op_b)) else 0
                elif f3 == 3:
                    result = 1 if (a < op_b) else 0
                elif f3 == 4:
                    result = a ^ op_b
                elif f3 == 5:
                    result = ((_s64(a) >> shamt) & MASK64) if bool((ir >> 30) & 1) else (a >> shamt)
                elif f3 == 6:
                    result = a | op_b
                else:
                    result = a & op_b

        uart_we = store_uart and ((addr & 7) == 0)
        uart_data = b & 0xFF

        # Next phase & PC
        if clint_dev:
            self.phase = PHASE_FETCH
            self.pc = pc4
        elif start_walk:
            self.phase = PHASE_WALK
        elif trap:
            self.phase = PHASE_TRAP
        elif is_wfi:
            self.phase = PHASE_HALTED
            self.pc = npc
        elif start_load:
            self.phase = PHASE_MEM
        elif md_start:
            self.phase = PHASE_MULDIV
        else:
            self.phase = PHASE_FETCH
            self.pc = npc

        if md_start:
            self.a = (-md_a) & MASK64 if md_neg_a else md_a
            self.b = (-md_b) & MASK64 if md_neg_b else md_b

        self.hi = 0
        self.cnt = 0x40
        self.neg = 1 if md_neg else 0
        self.q_word = self._read_q_word(addr & MASK16)
        self.load_off = addr & 7
        self.physical = 1 if start_walk else 0
        self.pa = (((satp & 0xFFF_FFFF_FFFF) << 12) | (((vaddr >> 30) & 0x1FF) << 3)) & MASK56
        self.level = 2
        self.data = 1

        if is_ecall:
            self.cause = 8 if priv == PRIV_U else (9 if priv == PRIV_S else 11)
            self.tval = 0
        elif is_ebreak:
            self.cause = 3
            self.tval = 0
        elif illegal:
            self.cause = 2
            self.tval = ir
        elif jump:
            self.cause = 0
            self.tval = target
        else:
            self.cause = acc_cause
            self.tval = fault_va

        if is_mret:
            self.priv = (mstatus >> 11) & 3
        elif is_sret:
            self.priv = PRIV_S if bool((mstatus >> 8) & 1) else PRIV_U

        if csr_we:
            if csr_no in (0x300, 0x100):
                mstatus_in = (
                    csr_new
                    if csr_no == 0x300
                    else ((mstatus & 0xFFFF_FFFD_FFF2_1EDD) | (csr_new & 0x0000_0002_000D_E122))
                )
                mstatus_new = (mstatus & 0xFFFF_FFFF_FF81_E655) | (mstatus_in & 0x0000_0000_007E_19AA)
                self.mstatus = (mstatus_new & 0xFFFF_FFFF_FFFF_E7FF) if (((mstatus_new >> 11) & 3) == 2) else mstatus_new
            elif csr_no == 0x305:
                self.mtvec = ((csr_new & ~3) | (self.mtvec & 3)) if (csr_new & 2) else csr_new
            elif csr_no == 0x341:
                self.mepc = csr_new & ~3
            elif csr_no == 0x342:
                self.mcause = csr_new
            elif csr_no == 0x343:
                self.mtval = csr_new
            elif csr_no == 0x3A0:
                new_cfg = 0
                for i in range(8):
                    old_b = (pmpcfg0 >> (8 * i)) & 0xFF
                    if old_b & 0x80:
                        nb = old_b
                    else:
                        cb = (csr_new >> (8 * i)) & 0xFF
                        nb = (cb & 0x98) if ((cb & 3) == 2) else (cb & 0x9F)
                    new_cfg |= nb << (8 * i)
                self.pmpcfg0 = new_cfg
                self._pmp_cache_key = None
            elif 0x3B0 <= csr_no <= 0x3B7:
                idx = csr_no - 0x3B0
                cur_b = (pmpcfg0 >> (8 * idx)) & 0xFF
                nxt_b = ((pmpcfg0 >> (8 * (idx + 1))) & 0xFF) if idx < 7 else 0
                locked = bool(cur_b & 0x80) or ((nxt_b & 0x98) == 0x88)
                if not locked:
                    self.pmpaddr[idx] = csr_new & 0x003F_FFFF_FFFF_FFFF
                    self._pmp_cache_key = None
            elif csr_no == 0x180:
                if (csr_new >> 60) in (0, 8):
                    self.satp = csr_new
            elif csr_no == 0x340:
                self.mscratch = csr_new
            elif csr_no == 0x30A:
                self.menvcfg = csr_new & 1
            elif csr_no == 0x10A:
                self.senvcfg = csr_new & 1
            elif csr_no == 0x105:
                self.stvec = ((csr_new & ~3) | (self.stvec & 3)) if (csr_new & 2) else csr_new
            elif csr_no == 0x140:
                self.sscratch = csr_new
            elif csr_no == 0x141:
                self.sepc = csr_new & ~3
            elif csr_no == 0x142:
                self.scause = csr_new
            elif csr_no == 0x143:
                self.stval = csr_new
            elif csr_no == 0xB00:
                self.mcycle = csr_new
            elif csr_no == 0xB02:
                self.minstret = (csr_new - 1) & MASK64
        elif returns:
            if is_mret:
                base_m = (mstatus & 0xFFFF_FFFF_FFFF_E777) | 0x80 | ((mstatus & 0x80) >> 4)
                self.mstatus = base_m if (((mstatus >> 11) & 3) == PRIV_M) else (base_m & 0xFFFF_FFFF_FFFD_FFFF)
            else:
                self.mstatus = (mstatus & 0xFFFF_FFFF_FFFD_FEDD) | 0x20 | ((mstatus & 0x20) >> 4)

        self.irq_lines_unused = lines
        if irq_we:
            if csr_no == 0x304:
                self.mie = irq_new & 0xAAA
            elif csr_no == 0x344:
                self.mip_soft = irq_new & 0x222
        self.ext = irq_ext & 1
        self.tick = (tick + 1) & MASK64
        if clint_put:
            if clint_at_msip:
                self.msip = b & 1
            if clint_at_cmp:
                self.mtimecmp = clint_new
            if clint_at_time:
                self.offset = (clint_new - self.tick_held) & MASK64

        if write_rd or (clint_dev and is_load and rd != 0):
            self.regs[rd] = clint_loaded if clint_dev else (irq_old if irq_access else result)

        if store:
            mem = self.mem
            base_off = addr & MASK16
            for j in range(size + 1):
                mem[(base_off + j) & MASK16] = (b >> (8 * j)) & 0xFF
            self.last_store = (addr, last)

        if uart_we:
            self.uart_tx.append(uart_data)

        return uart_we, uart_data

    def fast_skip_muldiv(self) -> int:
        """Fast-forward inner `MULDIV` iterations (`cnt = 64..1`) when `irq_ext == 0` and `ext == 0`.

        Produces bit-for-bit identical architectural and microarchitectural state to calling
        `step_cycle(0)` `cnt` times, leaving the machine at `phase == MULDIV, cnt == 0` so the
        final writeback cycle executes normally via `step_cycle(0)`.
        """
        if self.phase != PHASE_MULDIV or self.cnt == 0 or self.ext != 0:
            return 0
        steps = self.cnt
        f3 = (self.ir >> 12) & 7
        a = self.a
        b = self.b
        hi = self.hi
        if f3 & 4:
            for _ in range(steps):
                rest = (hi << 1) | ((a >> 63) & 1)
                if rest >= b:
                    hi = (rest - b) & MASK64
                    a = ((a << 1) | 1) & MASK64
                else:
                    hi = rest & MASK64
                    a = (a << 1) & MASK64
        else:
            for _ in range(steps):
                s = hi + (b if (a & 1) else 0)
                a = ((s & 1) << 63) | (a >> 1)
                hi = (s >> 1) & MASK64
        self.a = a
        self.hi = hi
        self.cnt = 0
        self.tick = (self.tick + steps) & MASK64
        self.q_word = self._read_q_word(self.pc & MASK16)
        self.load_off = self.pc & 7
        self.pa = (((self.satp & 0xFFF_FFFF_FFFF) << 12) | (((self.pc >> 30) & 0x1FF) << 3)) & MASK56
        self.level = 2
        self.data = 0
        self.cause = 1
        self.tval = self.pc
        clint_mtip = 0 if ((self.tick - 1 + self.offset) & MASK64) < self.mtimecmp else 1
        self.irq_lines_unused = (clint_mtip << 1) | self.msip
        return steps

    def fast_skip_halted(self, max_cycles: int) -> int:
        """Fast-forward idle `HALTED` (`wfi`) cycles when `irq_ext == 0` and `ext == 0`.

        Leaves the machine either at the exact wake cycle (`irq_wake_o == True`) or after
        consuming `max_cycles` idle cycles. Bit-for-bit identical to calling `step_cycle(0)`.
        """
        if self.phase != PHASE_HALTED or self.ext != 0 or max_cycles <= 1:
            return 0
        if self.irq_wake_o:
            return 0
        self.step_cycle(0)
        consumed = 1
        rem = max_cycles - 1
        if rem <= 0 or self.phase != PHASE_HALTED or self.irq_wake_o:
            return consumed
        if self.mie & (1 << 7):
            mtime = self.mtime_o
            dist = (self.mtimecmp - mtime) & MASK64
            skip = min(rem, dist)
        else:
            skip = rem
        if skip > 0:
            self.tick = (self.tick + skip) & MASK64
            clint_mtip = 0 if ((self.tick - 1 + self.offset) & MASK64) < self.mtimecmp else 1
            self.irq_lines_unused = (clint_mtip << 1) | self.msip
            consumed += skip
        return consumed

    def step_instruction(self, irq_ext: int = 0, fast: bool = False) -> StepResult:
        """Run one architectural step from `begins_o` / `HALTED` to the next `begins_o` / `HALTED`."""
        start_pc = self.pc
        start_priv = self.priv
        start_tick = self.tick
        uart = bytearray()

        if self.phase == PHASE_HALTED:
            wake = self.irq_wake_o
            uv, ub = self.step_cycle(irq_ext)
            if uv:
                uart.append(ub)
            return StepResult(
                start_pc=start_pc,
                start_priv=start_priv,
                start_tick=start_tick,
                end_tick=self.tick,
                cycles=1,
                kind="wake" if wake else "idle",
                ir=0,
                irq_code=self.irq_code_o if wake else 0,
                trap_cause=None,
                trap_tval=None,
                uart_bytes=bytes(uart),
            )

        if self.irq_take_o:
            code = self.irq_code_o
            uv, ub = self.step_cycle(irq_ext)
            if uv:
                uart.append(ub)
            return StepResult(
                start_pc=start_pc,
                start_priv=start_priv,
                start_tick=start_tick,
                end_tick=self.tick,
                cycles=1,
                kind="irq",
                ir=0,
                irq_code=code,
                trap_cause=None,
                trap_tval=None,
                uart_bytes=bytes(uart),
            )

        fetched_ir = 0
        trap_cause: int | None = None
        trap_tval: int | None = None
        cycles = 0
        while True:
            if fast and irq_ext == 0 and self.phase == PHASE_MULDIV and self.cnt > 0 and self.ext == 0:
                cycles += self.fast_skip_muldiv()
                continue
            if self.phase == PHASE_EXEC:
                fetched_ir = self.ir
            if self.phase == PHASE_TRAP:
                trap_cause = self.cause
                trap_tval = self.tval
            uv, ub = self.step_cycle(irq_ext)
            cycles += 1
            if uv:
                uart.append(ub)
            if self.begins_o or self.phase == PHASE_HALTED:
                break
            if cycles > 80:
                raise RuntimeError(f"step_instruction exceeded 80 cycles at pc={start_pc:#x}, phase={self.phase}")

        return StepResult(
            start_pc=start_pc,
            start_priv=start_priv,
            start_tick=start_tick,
            end_tick=self.tick,
            cycles=cycles,
            kind="insn",
            ir=fetched_ir,
            irq_code=0,
            trap_cause=trap_cause,
            trap_tval=trap_tval,
            uart_bytes=bytes(uart),
        )
