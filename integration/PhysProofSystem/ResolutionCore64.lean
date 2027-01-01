import PhysProofSoC.Core64Correct
import PhysProofSystem.ResolutionChecker64

/-!
# PhysProofSystem.ResolutionCore64 — RV64I Resolution Proof Checker on the `Core64` Processor Model

Concrete 76-instruction RV64I (+ privileged `wfi`) machine-code resolution proof checker (`resolutionCheckerProg`)
running from reset on `PhysProofSoC.Core64.core`, a processor model that is proved to follow our RISC-V model,
connected end-to-end to `PhysProofSystem.ResolutionChecker64.checkResolution64_sound`.

Memory map inside `Core64`'s 64 KiB physical DRAM (`0x8000_0000..0x8000_FFFF`) + memory-mapped UART0 strobe (`0x1000_0000`):
- `PROG_BASE    = 0x8000_0000` (`0x8000_0000..0x8000_0FFF`,  4 KiB): `resolutionCheckerProg` (read-only)
- `HEADER_BASE  = 0x8000_1000` (`0x8000_1000..0x8000_1FFF`,  4 KiB): `numClauses` (`+0`), `numSteps` (`+8`) (read-only)
- `FORMULA_BASE = 0x8000_2000` (`0x8000_2000..0x8000_3FFF`,  8 KiB): up to `512` × 16-byte `Clause64` records (read-only)
- `WORK_BASE    = 0x8000_4000` (`0x8000_4000..0x8000_7FFF`, 16 KiB): up to `1024` × 16-byte derived clauses (the ONLY writable DRAM)
- `PROOF_BASE   = 0x8000_8000` (`0x8000_8000..0x8000_DFFF`, 24 KiB): up to `1024` × 24-byte `ResStep64` records (read-only)
- `UART_TX_ADDR = 0x1000_0000` (`UART0_BASE`): emits `0x52` (`'R'`, refuted) or `0x46` (`'F'`, rejected) and halts (`wfi`).

Before reading any clause or shifting by pivot `v`, the machine-code checker validates
`1 ≤ numClauses ≤ 512`, `numSteps ≤ 1024`, `v < 64`, `i < tableSize`, `j < tableSize`, and both
pivot polarities (`(c1.pos &&& (1 <<< v)) ≠ 0` and `(c2.neg &&& (1 <<< v)) ≠ 0`), then appends
the resolvent strictly inside `WORK_BASE` without ever modifying `PROG_BASE`, `HEADER_BASE`,
`FORMULA_BASE`, `PROOF_BASE`, or spare DRAM.

Showpiece benchmark: combinatorial 9-quadruple table on indices `0..17` matching the
Cabello–Estebaranz–García-Alcaine (1996) 18-vector Kochen–Specker set (`63` CNF clauses,
`135`-step binary resolution refutation, plus a 1-bit-spoiled final-pivot negative control,
SAT non-refutability, and bounds-check / read-only-RAM guard controls; zero `ℝ⁴` linear algebra
is imported here).

What this module does NOT claim:
- Formulas with more than 64 boolean variables, more than `512` input clauses, or proofs longer
  than `1024` resolution steps (for `numSteps ≤ 1024`, bad clause headers halt with `'F'`; for
  arbitrary `numSteps`, `'R'` is never emitted on out-of-capacity headers).
- Physical silicon chips, below-cycle timing, or Verilog printing beyond `PhysProofSoC.Core64`.
- Completeness of binary resolution or any SAT solver; only hardware soundness and exact
  correspondence between `Core64` execution of `resolutionCheckerProg` and `checkResolution64`.
-/

namespace PhysProofSystem.ResolutionCore64

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Stage3Isa
open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R M core ramByte sent)
open PhysProofSystem.ResolutionChecker64

/-! ### Part 1: Strictly Disjoint Physical Memory Map & UART Verdict Bytes -/

/-- Base physical address of the 76-instruction RV64I checker program (`0x8000_0000`, 4 KiB). -/
def PROG_BASE           : BitVec 64 := RESET_PC
/-- Base physical address of the 16-byte header (`0x8000_1000`, 4 KiB). -/
def HEADER_BASE         : BitVec 64 := 0x80001000#64
/-- Physical address of the 64-bit unsigned formula clause count `numClauses`. -/
def NUM_CLAUSES_ADDR    : BitVec 64 := 0x80001000#64
/-- Physical address of the 64-bit unsigned proof step count `numSteps`. -/
def NUM_STEPS_ADDR      : BitVec 64 := 0x80001008#64
/-- Base physical address of the read-only input formula (`0x8000_2000..0x8000_3FFF`, 8 KiB). -/
def FORMULA_BASE        : BitVec 64 := 0x80002000#64
/-- Base physical address of the append-only derived-clause work area (`0x8000_4000..0x8000_7FFF`, 16 KiB). -/
def WORK_BASE           : BitVec 64 := 0x80004000#64
/-- Base physical address of the read-only resolution proof steps (`0x8000_8000..0x8000_DFFF`, 24 KiB). -/
def PROOF_BASE          : BitVec 64 := 0x80008000#64
/-- NS16550A UART0 transmit holding register physical address (`0x1000_0000`). -/
def UART_TX_ADDR        : BitVec 64 := UART0_BASE

/-- Maximum number of input formula clauses fitting in the 8 KiB `FORMULA_BASE` region (`512 × 16 B`). -/
def MAX_FORMULA_CLAUSES : Nat := 512
/-- Maximum number of resolution steps fitting in `WORK_BASE` (`1024 × 16 B`) and `PROOF_BASE` (`1024 × 24 B`). -/
def MAX_STEPS           : Nat := 1024

/-- UART byte emitted iff the proof validly derives the empty clause `□` (`0x52` = ASCII `'R'`). -/
def UART_REFUTED_BYTE   : BitVec 8 := 0x52#8
/-- UART byte emitted iff the header, any resolution step, or final clause is invalid (`0x46` = ASCII `'F'`). -/
def UART_REJECTED_BYTE  : BitVec 8 := 0x46#8

def inProgRegion    (a : BitVec 64) : Bool := 0x80000000#64 ≤ a && a < 0x80001000#64
def inHeaderRegion  (a : BitVec 64) : Bool := 0x80001000#64 ≤ a && a < 0x80002000#64
def inFormulaRegion (a : BitVec 64) : Bool := 0x80002000#64 ≤ a && a < 0x80004000#64
def inWorkRegion    (a : BitVec 64) : Bool := 0x80004000#64 ≤ a && a < 0x80008000#64
def inProofRegion   (a : BitVec 64) : Bool := 0x80008000#64 ≤ a && a < 0x8000E000#64

/-! ### Part 2: Concrete 76-Instruction RV64I Machine-Code Program (`resolutionCheckerProg`) -/

private def rX0       : BitVec 5 := 0#5
private def rI        : BitVec 5 := 5#5
private def rJ        : BitVec 5 := 6#5
private def rV        : BitVec 5 := 7#5
private def rFormBase : BitVec 5 := 8#5
private def rWorkBase : BitVec 5 := 9#5
private def rPtr      : BitVec 5 := 10#5
private def rP1       : BitVec 5 := 11#5
private def rN1       : BitVec 5 := 12#5
private def rP2       : BitVec 5 := 13#5
private def rN2       : BitVec 5 := 14#5
private def rMask     : BitVec 5 := 15#5
private def rTmp      : BitVec 5 := 16#5
private def rProofPtr : BitVec 5 := 18#5
private def rWorkPtr  : BitVec 5 := 19#5
private def rNumC     : BitVec 5 := 20#5
private def rTotal    : BitVec 5 := 21#5
private def rRem      : BitVec 5 := 22#5
private def rLastPos  : BitVec 5 := 23#5
private def rLastNeg  : BitVec 5 := 24#5
private def rLimit64  : BitVec 5 := 25#5
private def rUart     : BitVec 5 := 26#5

private def bOff (src dst : Nat) : BitVec 13 :=
  BitVec.ofInt 13 (4 * ((dst : Int) - (src : Int)))

private def jOff (src dst : Nat) : BitVec 21 :=
  BitVec.ofInt 21 (4 * ((dst : Int) - (src : Int)))

/-- Concrete 76-instruction (304-byte) pure-RV64I resolution proof checker loaded at `PROG_BASE`.
    Initializes every register it reads before use (independent of arbitrary post-reset GPRs),
    checks `1 ≤ numClauses ≤ 512` and `numSteps ≤ 1024`, validates every step `(i, j, v)` against
    `v < 64`, `i < total`, `j < total`, `(c1.pos &&& mask) ≠ 0`, and `(c2.neg &&& mask) ≠ 0`
    before computing and appending the resolvent exclusively inside `WORK_BASE`, and finally emits
    `'R'` (`0x52`) iff the final clause is `(0, 0)` or `'F'` (`0x46`) otherwise, then halts (`wfi`). -/
def resolutionCheckerProg : List (BitVec 32) :=
  [ -- 00..18: Materialize disjoint base addresses, load header `(numClauses, numSteps)`, bounds-check
    encAuipc rTmp      0#20                      -- 00 (0x000): rTmp      = 0x8000_0000
  , encLui   rPtr      1#20                      -- 01 (0x004): rPtr      = 0x0000_1000
  , encAdd   rPtr      rTmp rPtr                 -- 02 (0x008): rPtr      = 0x8000_1000 (HEADER_BASE)
  , encLui   rFormBase 2#20                      -- 03 (0x00C): rFormBase = 0x0000_2000
  , encAdd   rFormBase rTmp rFormBase            -- 04 (0x010): rFormBase = 0x8000_2000 (FORMULA_BASE)
  , encLui   rWorkBase 4#20                      -- 05 (0x014): rWorkBase = 0x0000_4000
  , encAdd   rWorkBase rTmp rWorkBase            -- 06 (0x018): rWorkBase = 0x8000_4000 (WORK_BASE)
  , encLui   rProofPtr 8#20                      -- 07 (0x01C): rProofPtr = 0x0000_8000
  , encAdd   rProofPtr rTmp rProofPtr            -- 08 (0x020): rProofPtr = 0x8000_8000 (PROOF_BASE)
  , encAddi  rWorkPtr  rWorkBase 0#12            -- 09 (0x024): rWorkPtr  = WORK_BASE
  , encLui   rUart     0x10000#20                -- 10 (0x028): rUart     = 0x1000_0000 (UART_TX_ADDR)
  , encAddi  rLimit64  rX0 64#12                 -- 11 (0x02C): rLimit64  = 64
  , encLd    rNumC     rPtr 0#12                 -- 12 (0x030): rNumC     = numClauses
  , encLd    rRem      rPtr 8#12                 -- 13 (0x034): rRem      = numSteps
  , encBeq   rNumC     rX0 (bOff 14 73)          -- 14 (0x038): if numClauses == 0 -> REJECT (73)
  , encAddi  rTmp      rX0 512#12                -- 15 (0x03C): rTmp      = 512
  , encBltu  rTmp      rNumC (bOff 16 73)        -- 16 (0x040): if 512 < numClauses -> REJECT (73)
  , encAddi  rTmp      rX0 1024#12               -- 17 (0x044): rTmp      = 1024
  , encBltu  rTmp      rRem (bOff 18 73)         -- 18 (0x048): if 1024 < numSteps -> REJECT (73)
    -- 19..24: Initialize `rTotal = numClauses` and `(rLastPos, rLastNeg) = formula[numClauses - 1]`
  , encAddi  rTotal    rNumC 0#12                -- 19 (0x04C): rTotal    = numClauses
  , encAddi  rTmp      rNumC 0xFFF#12            -- 20 (0x050): rTmp      = numClauses - 1
  , encSlli  rTmp      rTmp 4#6                  -- 21 (0x054): rTmp      = 16 * (numClauses - 1)
  , encAdd   rPtr      rFormBase rTmp            -- 22 (0x058): rPtr      = FORMULA_BASE + 16 * (numClauses - 1)
  , encLd    rLastPos  rPtr 0#12                 -- 23 (0x05C): rLastPos  = formula[numClauses - 1].pos
  , encLd    rLastNeg  rPtr 8#12                 -- 24 (0x060): rLastNeg  = formula[numClauses - 1].neg
    -- 25..31: LOOP_HEAD — check remaining steps, load `(i, j, v)`, bounds-check `v < 64`, `i, j < total`
  , encBeq   rRem      rX0 (bOff 25 68)          -- 25 (0x064): if rRem == 0 -> CHECK_EMPTY (68)
  , encLd    rI        rProofPtr 0#12            -- 26 (0x068): rI        = step.i
  , encLd    rJ        rProofPtr 8#12            -- 27 (0x06C): rJ        = step.j
  , encLd    rV        rProofPtr 16#12           -- 28 (0x070): rV        = step.v
  , encBgeu  rV        rLimit64 (bOff 29 73)     -- 29 (0x074): if v >= 64 -> REJECT (73)
  , encBgeu  rI        rTotal (bOff 30 73)       -- 30 (0x078): if i >= total -> REJECT (73)
  , encBgeu  rJ        rTotal (bOff 31 73)       -- 31 (0x07C): if j >= total -> REJECT (73)
    -- 32..40: Load clause `c1 = table[i]` from `FORMULA_BASE` (if `i < numClauses`) or `WORK_BASE`
  , encBltu  rI        rNumC (bOff 32 37)        -- 32 (0x080): if i < numClauses -> C1_FORM (37)
  , encSub   rTmp      rI rNumC                  -- 33 (0x084): rTmp      = i - numClauses
  , encSlli  rTmp      rTmp 4#6                  -- 34 (0x088): rTmp      = 16 * (i - numClauses)
  , encAdd   rPtr      rWorkBase rTmp            -- 35 (0x08C): rPtr      = WORK_BASE + 16 * (i - numClauses)
  , encJal   rX0       (jOff 36 39)              -- 36 (0x090): jump -> C1_LOAD (39)
  , encSlli  rTmp      rI 4#6                    -- 37 (0x094): C1_FORM: rTmp = 16 * i
  , encAdd   rPtr      rFormBase rTmp            -- 38 (0x098): rPtr      = FORMULA_BASE + 16 * i
  , encLd    rP1       rPtr 0#12                 -- 39 (0x09C): C1_LOAD: rP1 = c1.pos
  , encLd    rN1       rPtr 8#12                 -- 40 (0x0A0): rN1       = c1.neg
    -- 41..49: Load clause `c2 = table[j]` from `FORMULA_BASE` (if `j < numClauses`) or `WORK_BASE`
  , encBltu  rJ        rNumC (bOff 41 46)        -- 41 (0x0A4): if j < numClauses -> C2_FORM (46)
  , encSub   rTmp      rJ rNumC                  -- 42 (0x0A8): rTmp      = j - numClauses
  , encSlli  rTmp      rTmp 4#6                  -- 43 (0x0AC): rTmp      = 16 * (j - numClauses)
  , encAdd   rPtr      rWorkBase rTmp            -- 44 (0x0B0): rPtr      = WORK_BASE + 16 * (j - numClauses)
  , encJal   rX0       (jOff 45 48)              -- 45 (0x0B4): jump -> C2_LOAD (48)
  , encSlli  rTmp      rJ 4#6                    -- 46 (0x0B8): C2_FORM: rTmp = 16 * j
  , encAdd   rPtr      rFormBase rTmp            -- 47 (0x0BC): rPtr      = FORMULA_BASE + 16 * j
  , encLd    rP2       rPtr 0#12                 -- 48 (0x0C0): C2_LOAD: rP2 = c2.pos
  , encLd    rN2       rPtr 8#12                 -- 49 (0x0C4): rN2       = c2.neg
    -- 50..55: Construct `mask = 1 <<< v` and verify `+x_v ∈ c1` and `¬x_v ∈ c2`
  , encAddi  rMask     rX0 1#12                  -- 50 (0x0C8): rMask     = 1
  , encSll   rMask     rMask rV                  -- 51 (0x0CC): rMask     = 1 <<< v
  , encAnd   rTmp      rP1 rMask                 -- 52 (0x0D0): rTmp      = c1.pos & mask
  , encBeq   rTmp      rX0 (bOff 53 73)          -- 53 (0x0D4): if (c1.pos & mask) == 0 -> REJECT (73)
  , encAnd   rTmp      rN2 rMask                 -- 54 (0x0D8): rTmp      = c2.neg & mask
  , encBeq   rTmp      rX0 (bOff 55 73)          -- 55 (0x0DC): if (c2.neg & mask) == 0 -> REJECT (73)
    -- 56..67: Compute bitwise resolvent, append into `WORK_BASE`, advance counters, loop
  , encXori  rMask     rMask 0xFFF#12            -- 56 (0x0E0): rMask     = ~~~(1 <<< v)
  , encAnd   rP1       rP1 rMask                 -- 57 (0x0E4): rP1       = c1.pos & ~~~mask
  , encOr    rLastPos  rP1 rP2                   -- 58 (0x0E8): rLastPos  = (c1.pos & ~~~mask) | c2.pos
  , encAnd   rN2       rN2 rMask                 -- 59 (0x0EC): rN2       = c2.neg & ~~~mask
  , encOr    rLastNeg  rN1 rN2                   -- 60 (0x0F0): rLastNeg  = c1.neg | (c2.neg & ~~~mask)
  , encSd    rWorkPtr  rLastPos 0#12             -- 61 (0x0F4): mem[rWorkPtr + 0] := rLastPos
  , encSd    rWorkPtr  rLastNeg 8#12             -- 62 (0x0F8): mem[rWorkPtr + 8] := rLastNeg
  , encAddi  rWorkPtr  rWorkPtr 16#12            -- 63 (0x0FC): rWorkPtr  += 16
  , encAddi  rProofPtr rProofPtr 24#12           -- 64 (0x100): rProofPtr += 24
  , encAddi  rTotal    rTotal 1#12               -- 65 (0x104): rTotal    += 1
  , encAddi  rRem      rRem 0xFFF#12             -- 66 (0x108): rRem      -= 1
  , encJal   rX0       (jOff 67 25)              -- 67 (0x10C): jump -> LOOP_HEAD (25)
    -- 68..72: CHECK_EMPTY & ACCEPT — verify final clause is `(0, 0)`, emit `'R'` (0x52), halt
  , encOr    rTmp      rLastPos rLastNeg         -- 68 (0x110): rTmp      = last.pos | last.neg
  , encBne   rTmp      rX0 (bOff 69 73)          -- 69 (0x114): if rTmp != 0 -> REJECT (73)
  , encAddi  rTmp      rX0 0x052#12              -- 70 (0x118): ACCEPT: rTmp = 'R' (0x52)
  , encSb    rUart     rTmp 0#12                 -- 71 (0x11C): UART0_TX := 'R'
  , encWfi                                       -- 72 (0x120): halt
    -- 73..75: REJECT — emit `'F'` (0x46) and halt
  , encAddi  rTmp      rX0 0x046#12              -- 73 (0x124): REJECT: rTmp = 'F' (0x46)
  , encSb    rUart     rTmp 0#12                 -- 74 (0x128): UART0_TX := 'F'
  , encWfi                                       -- 75 (0x12C): halt
  ]

/-! ### Part 3: Memory Decoders, Reset Predicate & Concrete RAM Image Builders -/

/-- Little-endian 32-bit instruction list `ws` stands in physical memory `mem` starting at `base`. -/
def ProgLoaded (mem : BitVec 64 → BitVec 8) (base : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (hi : i < ws.length), readU32 mem (base + BitVec.ofNat 64 (4 * i)) = ws[i]

/-- Reset state of `PhysProofSoC.Core64.core` with `resolutionCheckerProg` loaded at `PROG_BASE`.
    All 32 initial GPRs (`s.mem .regs`) and all remaining 64 KiB DRAM bytes (header, formula,
    proof, work buffer, and spare DRAM) are completely unconstrained. -/
structure Core64ResolutionReset (s : State R M) : Prop where
  reset : ∀ {w} (r : R w), s.reg r = core.init r
  prog  : ProgLoaded (ramByte s) PROG_BASE resolutionCheckerProg

/-- Read one 16-byte little-endian `Clause64` `(pos, neg)` from physical memory at `addr`. -/
def readClause64 (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) : Clause64 :=
  { pos := readU64 mem addr, neg := readU64 mem (addr + 8#64) }

/-- Read one 24-byte little-endian `ResStep64` `(i, j, v)` from physical memory at `addr`. -/
def readResStep64 (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) : ResStep64 :=
  { i := (readU64 mem addr).toNat
    j := (readU64 mem (addr + 8#64)).toNat
    v := (readU64 mem (addr + 16#64)).toNat }

/-- Decode the CNF formula directly from `Core64`'s physical RAM (`NUM_CLAUSES_ADDR` and
    `FORMULA_BASE`). When `numClauses > MAX_FORMULA_CLAUSES`, returns the satisfiable empty
    formula `#[]` (fail-closed: the hardware checker also rejects `numClauses > 512`). -/
def decodeFormula64FromMem (mem : BitVec 64 → BitVec 8) : Array Clause64 :=
  let n := (readU64 mem NUM_CLAUSES_ADDR).toNat
  if n ≤ MAX_FORMULA_CLAUSES then
    Array.ofFn fun (idx : Fin n) => readClause64 mem (FORMULA_BASE + BitVec.ofNat 64 (16 * idx.val))
  else
    #[]

/-- Decode the resolution step list directly from `Core64`'s physical RAM (`NUM_STEPS_ADDR` and
    `PROOF_BASE`). When `numSteps > MAX_STEPS`, returns `[]` (the hardware checker also rejects
    `numSteps > 1024`). -/
def decodeProof64FromMem (mem : BitVec 64 → BitVec 8) : List ResStep64 :=
  let n := (readU64 mem NUM_STEPS_ADDR).toNat
  if n ≤ MAX_STEPS then
    (List.range n).map fun k => readResStep64 mem (PROOF_BASE + BitVec.ofNat 64 (24 * k))
  else
    []

/-- Direct little-endian byte lookup for the 16-byte header `(numClauses, numSteps)` at `HEADER_BASE`. -/
def loadHeaderByte (numClauses numSteps : BitVec 64) (addr : BitVec 64) : Option (BitVec 8) :=
  if addr < HEADER_BASE then none
  else
    let delta := (addr - HEADER_BASE).toNat
    if delta < 8 then some (numClauses.extractLsb' (delta * 8) 8)
    else if delta < 16 then some (numSteps.extractLsb' ((delta - 8) * 8) 8)
    else none

/-- Direct little-endian byte lookup for a formula `Array Clause64` placed at `FORMULA_BASE`. -/
def loadFormulaByte (formula : Array Clause64) (addr : BitVec 64) : Option (BitVec 8) :=
  if addr < FORMULA_BASE then none
  else
    let delta := (addr - FORMULA_BASE).toNat
    let idx := delta / 16
    if h : idx < formula.size then
      let c := formula[idx]
      let rem := delta % 16
      let w := if rem < 8 then c.pos else c.neg
      some (w.extractLsb' ((rem % 8) * 8) 8)
    else
      none

/-- Direct little-endian byte lookup for a proof `Array ResStep64` placed at `PROOF_BASE`. -/
def loadProofByte (steps : Array ResStep64) (addr : BitVec 64) : Option (BitVec 8) :=
  if addr < PROOF_BASE then none
  else
    let delta := (addr - PROOF_BASE).toNat
    let idx := delta / 24
    if h : idx < steps.size then
      let s := steps[idx]
      let rem := delta % 24
      let w : BitVec 64 :=
        if rem < 8 then BitVec.ofNat 64 s.i
        else if rem < 16 then BitVec.ofNat 64 s.j
        else BitVec.ofNat 64 s.v
      some (w.extractLsb' ((rem % 8) * 8) 8)
    else
      none

/-- Concrete 64 KiB DRAM image loading `resolutionCheckerProg` at `PROG_BASE`,
    `(numClauses, numSteps)` at `HEADER_BASE`, `formula` at `FORMULA_BASE`, and `steps` at
    `PROOF_BASE`, leaving `WORK_BASE` and all unused bytes equal to `bg`. -/
def initResolutionMem (formula : Array Clause64) (steps : List ResStep64)
    (bg : BitVec 64 → BitVec 8 := fun _ => 0#8)
    (numClauses : BitVec 64 := BitVec.ofNat 64 formula.size)
    (numSteps : BitVec 64 := BitVec.ofNat 64 steps.length) : BitVec 64 → BitVec 8 :=
  let stepArr := steps.toArray
  fun addr =>
    match loadWordListByte PROG_BASE resolutionCheckerProg addr with
    | some b => b
    | none =>
      match loadHeaderByte numClauses numSteps addr with
      | some b => b
      | none =>
        match loadFormulaByte formula addr with
        | some b => b
        | none =>
          match loadProofByte stepArr addr with
          | some b => b
          | none => bg addr

/-- Construct a concrete reset `Core64` RTL state whose 8 byte-wide DRAM banks hold `mem` and
    whose initial register file holds `r0`. -/
def mkResolutionCore64State (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) : State R M where
  reg := fun r => core.init r
  mem := fun {_ _} m => match m with
    | .regs => r0
    | .bank i => fun row => mem (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val))

/-! ### Part 4: Concrete 18-Vector Kochen–Specker Formula (63 Clauses), 135-Step Proof & 1-Bit Control -/

/-- The nine orthogonal tetrads of the Cabello–Estebaranz–García-Alcaine (1996) 18-vector
    Kochen–Specker set in `ℝ⁴`, using the same ray numbering `0..17` as
    `PhysProof.Quantum.Contextuality.Cabello18.tetrad` in the repository PhysProof. -/
def ks18Tetrads : List (Nat × Nat × Nat × Nat) :=
  [ (0, 1, 2, 3)
  , (0, 4, 5, 6)
  , (7, 8, 2, 9)
  , (7, 10, 6, 11)
  , (1, 4, 12, 13)
  , (8, 10, 13, 14)
  , (15, 16, 3, 9)
  , (15, 17, 5, 11)
  , (16, 17, 12, 14)
  ]

/-- The 7 CNF clauses enforcing "exactly one of `{a, b, c, d}` is true":
    1 at-least-one clause `(x_a ∨ x_b ∨ x_c ∨ x_d)` plus 6 at-most-one pairwise clauses. -/
def exactlyOneOf4Clauses (t : Nat × Nat × Nat × Nat) : List Clause64 :=
  let (a, b, c, d) := t
  [ { pos := varMask a ||| varMask b ||| varMask c ||| varMask d, neg := 0#64 }
  , { pos := 0#64, neg := varMask a ||| varMask b }
  , { pos := 0#64, neg := varMask a ||| varMask c }
  , { pos := 0#64, neg := varMask a ||| varMask d }
  , { pos := 0#64, neg := varMask b ||| varMask c }
  , { pos := 0#64, neg := varMask b ||| varMask d }
  , { pos := 0#64, neg := varMask c ||| varMask d }
  ]

/-- The 63-clause CNF encoding of the 18-vector Cabello–Estebaranz–García-Alcaine Kochen–Specker
    coloring problem (`9` tetrads × `7` clauses = `63` clauses on variables `0..17`). -/
def ks18Formula : Array Clause64 :=
  (ks18Tetrads.flatMap exactlyOneOf4Clauses).toArray

/-- Exact noncontextual 0/1 coloring condition for the 18-vector Kochen–Specker set:
    truth assignment `α : BitVec 64` assigns `true` to exactly one ray in every tetrad. -/
def IsKs18Coloring (α : BitVec 64) : Prop :=
  ∀ t ∈ ks18Tetrads,
    let (a, b, c, d) := t
    (if α.getLsbD a then 1 else 0) +
    (if α.getLsbD b then 1 else 0) +
    (if α.getLsbD c then 1 else 0) +
    (if α.getLsbD d then 1 else 0) = 1

/-- Concrete 135-step binary resolution refutation of `ks18Formula`, ending in `□ = (0, 0)`. -/
def ks18Proof : List ResStep64 :=
  [ ⟨7, 29, 4⟩, ⟨63, 1, 0⟩, ⟨28, 62, 12⟩, ⟨65, 41, 13⟩, ⟨56, 34, 12⟩
  , ⟨35, 67, 13⟩, ⟨68, 66, 14⟩, ⟨69, 8, 4⟩, ⟨0, 70, 0⟩, ⟨71, 64, 1⟩
  , ⟨72, 55, 5⟩, ⟨73, 54, 17⟩, ⟨74, 27, 6⟩, ⟨75, 26, 10⟩, ⟨35, 31, 13⟩
  , ⟨77, 25, 10⟩, ⟨0, 78, 1⟩, ⟨79, 10, 0⟩, ⟨28, 8, 4⟩, ⟨0, 81, 0⟩
  , ⟨82, 64, 1⟩, ⟨83, 39, 13⟩, ⟨21, 84, 10⟩, ⟨85, 80, 6⟩, ⟨86, 61, 14⟩
  , ⟨87, 60, 12⟩, ⟨88, 53, 5⟩, ⟨56, 40, 14⟩, ⟨90, 30, 12⟩, ⟨21, 91, 10⟩
  , ⟨92, 13, 6⟩, ⟨0, 93, 1⟩, ⟨94, 9, 0⟩, ⟨49, 95, 5⟩, ⟨96, 89, 17⟩
  , ⟨97, 76, 11⟩, ⟨98, 48, 3⟩, ⟨99, 47, 16⟩, ⟨100, 45, 15⟩, ⟨101, 20, 2⟩
  , ⟨102, 19, 8⟩, ⟨103, 17, 7⟩, ⟨56, 38, 14⟩, ⟨105, 30, 12⟩, ⟨14, 106, 8⟩
  , ⟨107, 4, 2⟩, ⟨69, 18, 8⟩, ⟨0, 109, 2⟩, ⟨110, 108, 1⟩, ⟨111, 25, 10⟩
  , ⟨112, 23, 7⟩, ⟨113, 12, 4⟩, ⟨114, 10, 0⟩, ⟨71, 16, 2⟩, ⟨21, 116, 7⟩
  , ⟨117, 40, 10⟩, ⟨118, 38, 8⟩, ⟨35, 22, 10⟩, ⟨120, 15, 8⟩, ⟨21, 36, 10⟩
  , ⟨14, 122, 8⟩, ⟨123, 121, 7⟩, ⟨124, 34, 13⟩, ⟨125, 2, 2⟩, ⟨7, 126, 0⟩
  , ⟨127, 32, 4⟩, ⟨56, 128, 12⟩, ⟨129, 119, 14⟩, ⟨130, 64, 1⟩, ⟨131, 115, 6⟩
  , ⟨132, 52, 11⟩, ⟨133, 51, 5⟩, ⟨134, 50, 17⟩, ⟨135, 44, 3⟩, ⟨136, 43, 16⟩
  , ⟨56, 32, 12⟩, ⟨7, 138, 4⟩, ⟨139, 55, 5⟩, ⟨140, 54, 17⟩, ⟨141, 38, 14⟩
  , ⟨142, 27, 6⟩, ⟨14, 143, 8⟩, ⟨144, 24, 7⟩, ⟨28, 37, 13⟩, ⟨14, 146, 8⟩
  , ⟨147, 23, 7⟩, ⟨148, 12, 4⟩, ⟨124, 33, 13⟩, ⟨7, 150, 4⟩, ⟨151, 149, 6⟩
  , ⟨152, 61, 14⟩, ⟨153, 60, 12⟩, ⟨154, 53, 5⟩, ⟨56, 125, 12⟩, ⟨156, 66, 14⟩
  , ⟨157, 13, 6⟩, ⟨158, 11, 4⟩, ⟨49, 159, 5⟩, ⟨160, 155, 17⟩, ⟨161, 145, 11⟩
  , ⟨162, 46, 16⟩, ⟨163, 6, 2⟩, ⟨164, 5, 1⟩, ⟨165, 3, 0⟩, ⟨35, 33, 13⟩
  , ⟨167, 18, 8⟩, ⟨0, 168, 2⟩, ⟨169, 8, 0⟩, ⟨147, 2, 2⟩, ⟨7, 171, 0⟩
  , ⟨172, 170, 4⟩, ⟨173, 64, 1⟩, ⟨174, 55, 5⟩, ⟨175, 27, 6⟩, ⟨176, 26, 10⟩
  , ⟨177, 24, 7⟩, ⟨124, 31, 13⟩, ⟨179, 4, 2⟩, ⟨28, 39, 13⟩, ⟨21, 181, 10⟩
  , ⟨182, 16, 7⟩, ⟨0, 183, 2⟩, ⟨184, 180, 1⟩, ⟨185, 13, 6⟩, ⟨186, 11, 4⟩
  , ⟨187, 9, 0⟩, ⟨49, 188, 5⟩, ⟨189, 178, 11⟩, ⟨190, 59, 14⟩, ⟨191, 58, 12⟩
  , ⟨192, 57, 17⟩, ⟨42, 193, 16⟩, ⟨194, 166, 3⟩, ⟨195, 137, 15⟩, ⟨196, 104, 9⟩
  ]

/-- 1-bit-spoiled negative control on `ks18Proof`: identical on steps `0..133`, with ONLY bit 0 of
    the final step's pivot flipped (`9` → `8`), breaking resolution validity. -/
def ks18ProofSpoiled : List ResStep64 :=
  ks18Proof.dropLast ++ [{ i := 196, j := 104, v := 8 }]

/-! ### Part 4.5: Private Proof Infrastructure -/

private theorem ks18Formula_size_eq : ks18Formula.size = 63 := by decide +kernel
private theorem ks18Proof_length_eq : ks18Proof.length = 135 := by decide +kernel
private theorem ks18ProofSpoiled_length_eq : ks18ProofSpoiled.length = 135 := by decide +kernel

private inductive CTree where
  | leaf (c : Clause64)
  | node (l r : CTree)
  deriving DecidableEq

private def CTree.full : Nat → CTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.full d ∧ r.full d
  | _, _ => False

private def CTree.empty : Nat → CTree
  | 0 => .leaf Clause64.empty
  | d + 1 => .node (CTree.empty d) (CTree.empty d)

private theorem CTree.empty_full : ∀ d, (CTree.empty d).full d
  | 0 => trivial
  | d + 1 => ⟨CTree.empty_full d, CTree.empty_full d⟩

private def CTree.get : Nat → CTree → Nat → Clause64
  | 0, .leaf c, _ => c
  | d + 1, .node l r, n => if n % 2 == 0 then l.get d (n / 2) else r.get d (n / 2)
  | _, _, _ => Clause64.empty

private def CTree.set : Nat → CTree → Nat → Clause64 → CTree
  | 0, _, _, v => .leaf v
  | d + 1, .node l r, n, v =>
    if n % 2 == 0 then .node (l.set d (n / 2) v) r else .node l (r.set d (n / 2) v)
  | _, t, _, _ => t

private theorem CTree.set_full : ∀ (d : Nat) (t : CTree) (n : Nat) (v : Clause64),
    t.full d → (t.set d n v).full d
  | 0, _, _, _, _ => trivial
  | d + 1, .node l r, n, v, ⟨hl, hr⟩ => by
    unfold CTree.set
    split
    · exact ⟨CTree.set_full d l _ v hl, hr⟩
    · exact ⟨hl, CTree.set_full d r _ v hr⟩
  | _ + 1, .leaf _, _, _, h => False.elim h

private theorem CTree.get_set_same : ∀ (d : Nat) (t : CTree) (n : Nat) (v : Clause64),
    t.full d → (t.set d n v).get d n = v
  | 0, _, _, _, _ => rfl
  | d + 1, .node l r, n, v, ⟨hl, hr⟩ => by
    unfold CTree.set
    cases h : (n % 2 == 0)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, CTree.get]
      exact CTree.get_set_same d r (n / 2) v hr
    · simp only [h, ↓reduceIte, CTree.get]
      exact CTree.get_set_same d l (n / 2) v hl
  | _ + 1, .leaf _, _, _, h => False.elim h

private theorem CTree.get_set_ne : ∀ (d : Nat) (t : CTree) (n k : Nat) (v : Clause64),
    t.full d → n < 2 ^ d → k < 2 ^ d → k ≠ n →
    (t.set d n v).get d k = t.get d k
  | 0, .leaf _, n, k, _, _, hn, hk, hne => by omega
  | 0, .node _ _, _, _, _, h, _, _, _ => False.elim h
  | d + 1, .leaf _, _, _, _, h, _, _, _ => False.elim h
  | d + 1, .node l r, n, k, v, ⟨hl, hr⟩, hn, hk, hne => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    unfold CTree.set
    cases hn2 : (n % 2 == 0) <;> cases hk2 : (k % 2 == 0)
    · simp only [hk2, Bool.false_eq_true, ↓reduceIte, CTree.get]
      have hdiv : k / 2 ≠ n / 2 := by
        simp only [beq_eq_false_iff_ne] at hn2 hk2; omega
      exact CTree.get_set_ne d r (n / 2) (k / 2) v hr (by omega) (by omega) hdiv
    · simp only [hk2, Bool.false_eq_true, ↓reduceIte, CTree.get]
    · simp only [hk2, Bool.false_eq_true, ↓reduceIte, CTree.get]
    · simp only [hk2, ↓reduceIte, CTree.get]
      have hdiv : k / 2 ≠ n / 2 := by
        simp only [beq_iff_eq] at hn2 hk2; omega
      exact CTree.get_set_ne d l (n / 2) (k / 2) v hl (by omega) (by omega) hdiv

private def CTree.loadList (d : Nat) (t : CTree) (idx : Nat) : List Clause64 → CTree
  | [] => t
  | c :: cs => CTree.loadList d (t.set d idx c) (idx + 1) cs

private theorem CTree.loadList_spec (d : Nat) :
    ∀ (cs : List Clause64) (t : CTree) (idx : Nat),
      t.full d → idx + cs.length ≤ 2 ^ d →
      (CTree.loadList d t idx cs).full d ∧
      (∀ k, k < idx → (CTree.loadList d t idx cs).get d k = t.get d k) ∧
      (∀ (k : Nat) (hk : k < cs.length), (CTree.loadList d t idx cs).get d (idx + k) = cs[k])
  | [], t, idx, hf, _ => ⟨hf, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | c :: cs, t, idx, hf, hle => by
    have hf1 := CTree.set_full d t idx c hf
    have hpow : idx + 1 + cs.length ≤ 2 ^ d := by simp only [List.length_cons] at hle; omega
    obtain ⟨hf2, hpre, hrest⟩ := CTree.loadList_spec d cs (t.set d idx c) (idx + 1) hf1 hpow
    refine ⟨hf2, fun k hk => ?_, fun k hk => ?_⟩
    · dsimp only [CTree.loadList]
      rw [hpre k (by omega), CTree.get_set_ne d t idx k c hf (by omega) (by omega) (by omega)]
    · dsimp only [CTree.loadList]
      cases k with
      | zero =>
        change (CTree.loadList d (t.set d idx c) (idx + 1) cs).get d idx = c
        rw [hpre idx (by omega), CTree.get_set_same d t idx c hf]
      | succ k =>
        have hk' : k < cs.length := Nat.lt_of_succ_lt_succ hk
        rw [show idx + (k + 1) = (idx + 1) + k by omega, hrest k hk']; rfl

private def stepResTree (t : CTree) (sz : Nat) (s : ResStep64) : Option (CTree × Nat × Clause64) :=
  if s.v < 64 && s.i < sz && s.j < sz then
    let c1 := t.get 8 s.i
    let c2 := t.get 8 s.j
    let mask := varMask s.v
    if ((c1.pos &&& mask) != 0#64) && ((c2.neg &&& mask) != 0#64) then
      let res := resolveClause64 c1 c2 s.v
      some (t.set 8 sz res, sz + 1, res)
    else none
  else none

private def runResTree (t : CTree) (sz : Nat) (last : Clause64) :
    List ResStep64 → Option (CTree × Nat × Clause64)
  | [] => some (t, sz, last)
  | s :: rest =>
    match stepResTree t sz s with
    | none => none
    | some (t', sz', res) => runResTree t' sz' res rest

private theorem runResTree_equiv :
    ∀ (steps : List ResStep64) (table : Array Clause64) (t : CTree) (last : Clause64),
      t.full 8 →
      table.size + steps.length ≤ 256 →
      (∀ (k : Nat) (hk : k < table.size), t.get 8 k = table[k]) →
      (∀ h : 0 < table.size, last = table[table.size - 1]'(Nat.sub_lt h Nat.zero_lt_one)) →
      (runResTree t table.size last steps = none → runResolution64 table steps = none) ∧
      (∀ t' sz' last', runResTree t table.size last steps = some (t', sz', last') →
        ∃ table', runResolution64 table steps = some table' ∧
          sz' = table'.size ∧
          (∀ h : 0 < table'.size, last' = table'[table'.size - 1]'(Nat.sub_lt h Nat.zero_lt_one)))
  | [], table, t, last, _, _, _, hLast =>
    ⟨(fun h => nomatch h), fun t' sz' last' h => by
      cases h
      exact ⟨table, rfl, rfl, hLast⟩⟩
  | s :: rest, table, t, last, hf, hle, hAg, _ => by
    simp only [runResTree, runResolution64, stepResTree, stepResolution64]
    by_cases hv : s.v < 64
    · by_cases hi : s.i < table.size
      · by_cases hj : s.j < table.size
        · simp only [hv, hi, hj, decide_true, Bool.and_self, ↓reduceIte, ↓reduceDIte]
          rw [hAg s.i hi, hAg s.j hj]
          by_cases hp : (((table[s.i].pos &&& varMask s.v) != 0#64) &&
              ((table[s.j].neg &&& varMask s.v) != 0#64)) = true
          · simp only [hp, ↓reduceIte]
            let res := resolveClause64 table[s.i] table[s.j] s.v
            have hf' := CTree.set_full 8 t table.size res hf
            have hle' : (table.push res).size + rest.length ≤ 256 := by
              simp only [Array.size_push, List.length_cons] at hle ⊢; omega
            have hSzLt : table.size < 256 := by simp only [List.length_cons] at hle; omega
            have hAg' : ∀ (k : Nat) (hk : k < (table.push res).size),
                (t.set 8 table.size res).get 8 k = (table.push res)[k] := by
              intro k hk
              rw [Array.size_push] at hk
              by_cases hlt : k < table.size
              · rw [CTree.get_set_ne 8 t table.size k res hf (by omega) (by omega) (by omega),
                    hAg k hlt, Array.getElem_push_lt hlt]
              · have heq : k = table.size := by omega
                subst heq
                rw [CTree.get_set_same 8 t table.size res hf, Array.getElem_push_eq]
            have hLast' : ∀ h : 0 < (table.push res).size,
                res = (table.push res)[(table.push res).size - 1]'(Nat.sub_lt h Nat.zero_lt_one) := by
              intro _
              simp only [Array.size_push, Nat.add_sub_cancel]
              exact (Array.getElem_push_eq (xs := table) (x := res)).symm
            simpa [Array.size_push] using
              runResTree_equiv rest (table.push res) (t.set 8 table.size res) res hf' hle' hAg' hLast'
          · have hpf : (((table[s.i].pos &&& varMask s.v) != 0#64) &&
                ((table[s.j].neg &&& varMask s.v) != 0#64)) = false := Bool.eq_false_iff.mpr hp
            simp only [hpf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun _ => trivial, fun _ _ _ h => nomatch h⟩
        · simp only [hv, hi, hj, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, ↓reduceDIte]
          exact ⟨fun _ => trivial, fun _ _ _ h => nomatch h⟩
      · simp only [hv, hi, decide_true, decide_false, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        exact ⟨fun _ => trivial, fun _ _ _ h => nomatch h⟩
    · simp only [hv, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      exact ⟨fun _ => trivial, fun _ _ _ h => nomatch h⟩

private def ks18InitTree : CTree :=
  CTree.loadList 8 (CTree.empty 8) 0 ks18Formula.toList

private theorem ks18_tree_check :
    (match runResTree ks18InitTree 63 Clause64.empty ks18Proof with
     | some (_, sz, last) => sz == 198 && last.isEmpty
     | none => false) = true := by
  decide +kernel

private theorem ks18_tree_spoiled :
    runResTree ks18InitTree 63 Clause64.empty ks18ProofSpoiled = none := by
  decide +kernel

private theorem runResTree_last_irrel (t : CTree) (sz : Nat) (l1 l2 : Clause64)
    (steps : List ResStep64) (hne : steps ≠ []) :
    runResTree t sz l1 steps = runResTree t sz l2 steps := by
  cases steps with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem ks18InitTree_spec :
    ks18InitTree.full 8 ∧
    ∀ (k : Nat) (hk : k < ks18Formula.size), ks18InitTree.get 8 k = ks18Formula[k] := by
  have hspec := CTree.loadList_spec 8 ks18Formula.toList (CTree.empty 8) 0 (CTree.empty_full 8)
    (by rw [Array.length_toList, ks18Formula_size_eq]; decide)
  have ht : CTree.loadList 8 (CTree.empty 8) 0 ks18Formula.toList = ks18InitTree := rfl
  rw [ht] at hspec
  refine ⟨hspec.1, fun k hk => ?_⟩
  have h1 := hspec.2.2 k hk
  rw [Nat.zero_add] at h1
  exact h1

private theorem ks18_check_ok : checkResolution64 ks18Formula ks18Proof = true := by
  obtain ⟨hf, hAg⟩ := ks18InitTree_spec
  let last0 := ks18Formula[ks18Formula.size - 1]'(by rw [ks18Formula_size_eq]; omega)
  have hEq := (runResTree_equiv ks18Proof ks18Formula ks18InitTree last0 hf
    (by rw [ks18Formula_size_eq, ks18Proof_length_eq]; omega) hAg (fun _ => rfl)).2
  have hRunEq : runResTree ks18InitTree ks18Formula.size last0 ks18Proof =
      runResTree ks18InitTree 63 Clause64.empty ks18Proof := by
    rw [ks18Formula_size_eq]
    exact runResTree_last_irrel _ _ _ _ _ (by intro h; have hl := ks18Proof_length_eq; rw [h] at hl; cases hl)
  have htc := ks18_tree_check
  cases hT : runResTree ks18InitTree 63 Clause64.empty ks18Proof with
  | none => rw [hT] at htc; cases htc
  | some r =>
    rcases r with ⟨t', sz', last'⟩
    rw [hT] at htc
    simp only [Bool.and_eq_true, beq_iff_eq] at htc
    obtain ⟨tbl, hRun, hsz, hlast⟩ := hEq t' sz' last' (hRunEq.trans hT)
    unfold checkResolution64
    rw [hRun]
    have hpos : 0 < tbl.size := by omega
    simp only [hpos, ↓reduceDIte]
    rw [← hlast hpos]
    exact htc.2

private theorem ks18_spoiled_none : runResolution64 ks18Formula ks18ProofSpoiled = none := by
  obtain ⟨hf, hAg⟩ := ks18InitTree_spec
  let last0 := ks18Formula[ks18Formula.size - 1]'(by rw [ks18Formula_size_eq]; omega)
  have hEq := (runResTree_equiv ks18ProofSpoiled ks18Formula ks18InitTree last0 hf
    (by rw [ks18Formula_size_eq, ks18ProofSpoiled_length_eq]; omega) hAg (fun _ => rfl)).1
  have hRunEq : runResTree ks18InitTree ks18Formula.size last0 ks18ProofSpoiled =
      runResTree ks18InitTree 63 Clause64.empty ks18ProofSpoiled := by
    rw [ks18Formula_size_eq]
    exact runResTree_last_irrel _ _ _ _ _ (by intro h; have hl := ks18ProofSpoiled_length_eq; rw [h] at hl; cases hl)
  exact hEq (hRunEq.trans ks18_tree_spoiled)

private theorem core64_stays {s : State R M} {st : Stage3State}
    (h : PhysProofSoC.Core64.Sync s st) (hh : st.halted = true) (n : Nat) :
    PhysProofSoC.Core64.Sync (core.run n s) st ∧ sent n s = [] := by
  induction n generalizing s with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := PhysProofSoC.Core64.stopped_stays (by rw [h.phase, hh]; rfl) h.rel
    obtain ⟨d, e⟩ := ih ⟨b, by rw [hh]; exact a, fun x => (by rw [hh] at x; cases x), h.legal, h.pc⟩
    exact ⟨d, by rw [PhysProofSoC.Core64.sent, c, e]; rfl⟩

private theorem core64_runs_window (n : Nat) {s : State R M} {st : Stage3State}
    (h : PhysProofSoC.Core64.Sync s st)
    (hRO : ∀ j : Nat, j ≤ n → ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
      (runStage3 j st).mem a = st.mem a) :
    ∃ c, n ≤ c ∧ c ≤ 75 * n ∧
      PhysProofSoC.Core64.Sync (core.run c s) (runStage3 n st) ∧
      (runStage3 n st).uartTx = st.uartTx ++ sent c s ∧
      (∀ d : Nat, d ≤ c → ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        ramByte (core.run d s) a = ramByte s a) := by
  induction n generalizing s st with
  | zero =>
    refine ⟨0, Nat.le_refl _, Nat.le_refl _, h, (List.append_nil _).symm, fun d hd a _ _ => ?_⟩
    obtain rfl := Nat.le_zero.mp hd
    rfl
  | succ n ih =>
    obtain ⟨c1, hc1Lo, hc1Hi, hSync1, hUart1, ⟨j0, hj0, hCalm, hAfter⟩⟩ :=
      PhysProofSoC.Core64.core_window h
    have hMemStep : ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        (stepStage3 st).mem a = st.mem a :=
      fun a ha hw => hRO 1 (Nat.succ_le_succ (Nat.zero_le n)) a ha hw
    have hMem1 : ∀ d : Nat, d ≤ c1 → ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        ramByte (core.run d s) a = ramByte s a := by
      intro d hd a ha hw
      by_cases hdj : d ≤ j0
      · exact hCalm d hdj a
      · rw [hAfter d (by omega) hd a, hSync1.rel.ram a ha, hMemStep a ha hw, h.rel.ram a ha]
    have hRO2 : ∀ j : Nat, j ≤ n → ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        (runStage3 j (stepStage3 st)).mem a = (stepStage3 st).mem a := by
      intro j hj a ha hw
      have h1 := hRO (j + 1) (Nat.succ_le_succ hj) a ha hw
      exact h1.trans (hMemStep a ha hw).symm
    obtain ⟨c2, hc2Lo, hc2Hi, hSync2, hUart2, hMem2⟩ := ih hSync1 hRO2
    refine ⟨c1 + c2, by omega, by omega,
      by rw [PhysProofSoC.Core64.run_add]; exact hSync2,
      by rw [PhysProofSoC.Core64.sent_add, ← List.append_assoc, ← hUart1]; exact hUart2,
      fun d hd a ha hw => ?_⟩
    by_cases hdc1 : d ≤ c1
    · exact hMem1 d hdc1 a ha hw
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show c1 ≤ d by omega)
      rw [PhysProofSoC.Core64.run_add, hMem2 k (by omega) a ha hw, hMem1 c1 (Nat.le_refl _) a ha hw]

/-! ### Part 4.6: DRAM, BitVec, and Bare-Metal M-Mode `Stage3Isa` Step Lemmas (Private) -/

private theorem inDram_of_bounds {a : BitVec 64}
    (hlo : 0x80000000 ≤ a.toNat) (hhi : a.toNat < 0x80010000) : inDram a = true := by
  simp only [inDram, DRAM_BASE, DRAM_SIZE, RESET_PC, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem inDramRange4_of_bounds {a : BitVec 64}
    (hlo : 0x80000000 ≤ a.toNat) (hhi : a.toNat + 4 ≤ 0x80010000) : inDramRange a 4 = true := by
  have hd (k : Nat) (hk : k < 4) : inDram (a + BitVec.ofNat 64 k) = true :=
    inDram_of_bounds
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h0 := hd 0 (by decide); simp only [BitVec.add_zero] at h0
  simp only [inDramRange, h0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide)]; rfl

private theorem inDramRange8_of_bounds {a : BitVec 64}
    (hlo : 0x80000000 ≤ a.toNat) (hhi : a.toNat + 8 ≤ 0x80010000) : inDramRange a 8 = true := by
  have hd (k : Nat) (hk : k < 8) : inDram (a + BitVec.ofNat 64 k) = true :=
    inDram_of_bounds
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h0 := hd 0 (by decide); simp only [BitVec.add_zero] at h0
  simp only [inDramRange, h0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide),
    hd 4 (by decide), hd 5 (by decide), hd 6 (by decide), hd 7 (by decide)]; rfl

private theorem inWorkRegion_false_of {a : BitVec 64}
    (h : a.toNat < 0x80004000 ∨ 0x80008000 ≤ a.toNat) : inWorkRegion a = false := by
  simp only [inWorkRegion, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  omega

private theorem inWorkRegion_true_of {a : BitVec 64}
    (hlo : 0x80004000 ≤ a.toNat) (hhi : a.toNat < 0x80008000) : inWorkRegion a = true := by
  simp only [inWorkRegion, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  omega

private theorem readU32_of_mem_eq {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j : Nat, j < 4 → m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    readU32 m1 a = readU32 m2 a := by
  unfold readU32
  have h0 := h 0 (by decide); simp only [BitVec.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem readU64_of_mem_eq {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j : Nat, j < 8 → m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    readU64 m1 a = readU64 m2 a := by
  unfold readU64
  have h0 := h 0 (by decide); simp only [BitVec.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem writeByte_eq_other (mem : BitVec 64 → BitVec 8) (a k : BitVec 64) (v : BitVec 8)
    (h : k ≠ a) : writeByte mem a v k = mem k := by
  unfold writeByte; rw [beq_eq_false_iff_ne.mpr h]; rfl

private theorem writeU64_eq_other (mem : BitVec 64 → BitVec 8) (a k v : BitVec 64)
    (h : ∀ j : Nat, j < 8 → k ≠ a + BitVec.ofNat 64 j) :
    writeU64 mem a v k = mem k := by
  unfold writeU64
  have h0 := h 0 (by decide); simp only [BitVec.add_zero] at h0
  rw [writeByte_eq_other _ _ _ _ (h 7 (by decide)),
      writeByte_eq_other _ _ _ _ (h 6 (by decide)),
      writeByte_eq_other _ _ _ _ (h 5 (by decide)),
      writeByte_eq_other _ _ _ _ (h 4 (by decide)),
      writeByte_eq_other _ _ _ _ (h 3 (by decide)),
      writeByte_eq_other _ _ _ _ (h 2 (by decide)),
      writeByte_eq_other _ _ _ _ (h 1 (by decide)),
      writeByte_eq_other _ _ _ _ h0]

private theorem add_offset_ne (a : BitVec 64) {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

private theorem readU64_writeU64_same (mem : BitVec 64 → BitVec 8) (a v : BitVec 64) :
    readU64 (writeU64 mem a v) a = v := by
  have hb (k : Nat) (hk : k < 8) :
      writeU64 mem a v (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
    unfold writeU64
    match k with
    | 0 =>
      rw [writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide))]
      simp [writeByte]
    | 1 =>
      rw [writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide))]
      simp [writeByte]
    | 2 =>
      rw [writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide))]
      simp [writeByte]
    | 3 =>
      rw [writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide))]
      simp [writeByte]
    | 4 =>
      rw [writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide))]
      simp [writeByte]
    | 5 =>
      rw [writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide)),
          writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide))]
      simp [writeByte]
    | 6 =>
      rw [writeByte_eq_other _ _ _ _ (add_offset_ne a (by decide) (by decide) (by decide))]
      simp [writeByte]
    | 7 => simp [writeByte]
  unfold readU64
  have h0 := hb 0 (by decide); simp only [BitVec.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  by_cases h1 : i < 16
  · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h2 : i < 24
  · simp [h0, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  by_cases h3 : i < 32
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases h4 : i < 40
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
          show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases h5 : i < 48
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases h6 : i < 56
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
          show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
          show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem readU64_writeU64_disjoint (mem : BitVec 64 → BitVec 8) (a b v : BitVec 64)
    (hA : a.toNat + 8 ≤ 2 ^ 64) (hB : b.toNat + 8 ≤ 2 ^ 64)
    (hDisj : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readU64 (writeU64 mem a v) b = readU64 mem b := by
  apply readU64_of_mem_eq
  intro j hj
  apply writeU64_eq_other
  intro k hk heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

private theorem writeU64_preserves_ro (mem : BitVec 64 → BitVec 8) (base v : BitVec 64)
    (hlo : 0x80004000 ≤ base.toNat) (hhi : base.toNat + 8 ≤ 0x80008000) :
    ∀ a : BitVec 64, inWorkRegion a = false → writeU64 mem base v a = mem a := by
  intro a hro
  apply writeU64_eq_other
  intro j hj heq
  have h1 : inWorkRegion (base + BitVec.ofNat 64 j) = true :=
    inWorkRegion_true_of
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [heq, h1] at hro
  exact Bool.noConfusion hro

private def pcOf (idx : Nat) : BitVec 64 :=
  PROG_BASE + BitVec.ofNat 64 (4 * idx)

private def PreservesRO (m1 m2 : BitVec 64 → BitVec 8) : Prop :=
  ∀ a : BitVec 64, inWorkRegion a = false → m2 a = m1 a

private def RunRO (initMem : BitVec 64 → BitVec 8) (n : Nat) (st : Stage3State) : Prop :=
  ∀ j : Nat, j ≤ n → PreservesRO initMem (runStage3 j st).mem

private theorem runStage3_add (a b : Nat) (st : Stage3State) :
    runStage3 (a + b) st = runStage3 b (runStage3 a st) := by
  induction a generalizing st with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (stepStage3 st)

private theorem RunRO.zero {initMem : BitVec 64 → BitVec 8} {st : Stage3State}
    (h : PreservesRO initMem st.mem) : RunRO initMem 0 st := by
  intro j hj
  obtain rfl := Nat.le_zero.mp hj
  exact h

private theorem RunRO.step {initMem : BitVec 64 → BitVec 8} {st : Stage3State}
    (h0 : PreservesRO initMem st.mem) (h1 : PreservesRO initMem (stepStage3 st).mem) :
    RunRO initMem 1 st := by
  intro j hj
  cases j with
  | zero => exact h0
  | succ j =>
    obtain rfl : j = 0 := by omega
    exact h1

private theorem RunRO.trans {initMem : BitVec 64 → BitVec 8} {a b : Nat} {st : Stage3State}
    (ha : RunRO initMem a st) (hb : RunRO initMem b (runStage3 a st)) :
    RunRO initMem (a + b) st := by
  intro j hj
  by_cases hja : j ≤ a
  · exact ha j hja
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ j by omega)
    rw [runStage3_add]
    exact hb k (by omega)

private structure ExecEnv (st : Stage3State) (initMem : BitVec 64 → BitVec 8) : Prop where
  halted   : st.halted = false
  priv     : st.privMode = PRIV_M
  satp     : st.satp = 0#64
  pmpcfg0  : st.pmpcfg0 = 0#64
  mstatus  : st.mstatus = 0x0000000A00001800#64
  prog     : ProgLoaded initMem PROG_BASE resolutionCheckerProg
  roMem    : PreservesRO initMem st.mem

private theorem prog_len : resolutionCheckerProg.length = 76 := by decide

private theorem pmpAllow8_zero_m (st : Stage3State) (hcfg : st.pmpcfg0 = 0#64)
    (a : BitVec 64) (mask : BitVec 8) : pmpAllow8 st PRIV_M a mask = true := by
  unfold pmpAllow8 pmpAllow8Raw
  rw [hcfg]
  simp only [pmpEntryMatch]
  have h0 : ((BitVec.extractLsb' 0 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h1 : ((BitVec.extractLsb' 8 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h2 : ((BitVec.extractLsb' 16 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h3 : ((BitVec.extractLsb' 24 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h4 : ((BitVec.extractLsb' 32 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h5 : ((BitVec.extractLsb' 40 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h6 : ((BitVec.extractLsb' 48 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h7 : ((BitVec.extractLsb' 56 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true]

private theorem pmpSplitsDword8_zero (st : Stage3State) (hcfg : st.pmpcfg0 = 0#64)
    (a : BitVec 64) : pmpSplitsDword8 st a = false := by
  unfold pmpSplitsDword8 pmpFirstMatch8
  rw [hcfg]
  simp only [pmpEntryMatch]
  have h0 : ((BitVec.extractLsb' 0 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h1 : ((BitVec.extractLsb' 8 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h2 : ((BitVec.extractLsb' 16 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h3 : ((BitVec.extractLsb' 24 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h4 : ((BitVec.extractLsb' 32 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h5 : ((BitVec.extractLsb' 40 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h6 : ((BitVec.extractLsb' 48 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  have h7 : ((BitVec.extractLsb' 56 8 0#64 >>> 3) &&& 3#8 == 0#8) = true := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false,
    Bool.and_false]

private theorem translateStage3_bare_m (st : Stage3State) (hpriv : st.privMode = PRIV_M)
    (hcfg : st.pmpcfg0 = 0#64) (va : BitVec 64) {w : Nat} (hw : w = 1 ∨ w = 4 ∨ w = 8)
    (acc : PhysProofISA.Sv39Mmu.MemAccess) : translateStage3 st va w acc = .ok va := by
  unfold translateStage3 pmpGate crossesPageSv39
  rw [hpriv]
  simp only [beq_self_eq_true, Bool.true_or, bne_self_eq_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  rcases hw with rfl | rfl | rfl
  · simp only [pmpAllow8Range, pmpAllow8_zero_m st hcfg, ↓reduceIte]
  · simp only [pmpAllow8Range, pmpAllow8_zero_m st hcfg, Bool.and_self, ↓reduceIte]
  · simp only [pmpAllow8Range, pmpAllow8_zero_m st hcfg, pmpSplitsDword8_zero st hcfg,
      Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem dataView_bare_m (st : Stage3State) (hpriv : st.privMode = PRIV_M)
    (hms : st.mstatus = 0x0000000A00001800#64) : st.dataView = st := by
  cases st with
  | mk pc regs mem pmpcfg0 pmpaddr0 pmpaddr1 pmpaddr2 pmpaddr3 pmpaddr4 pmpaddr5 pmpaddr6 pmpaddr7
      mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped aux =>
    simp only [Stage3State.dataView] at *
    subst hpriv hms
    rfl

private theorem bumpWalk_m (st : Stage3State) (hpriv : st.privMode = PRIV_M) : bumpWalk st = st := by
  unfold bumpWalk; rw [hpriv]; rfl

private theorem bumpDataWalk_m (st : Stage3State) (hpriv : st.privMode = PRIV_M)
    (hms : st.mstatus = 0x0000000A00001800#64) : bumpDataWalk st = st := by
  unfold bumpDataWalk; rw [hpriv, hms]; rfl

private theorem pcOf_toNat (idx : Nat) (h : idx < 76) : (pcOf idx).toNat = 0x80000000 + 4 * idx := by
  simp only [pcOf, PROG_BASE, RESET_PC, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem pcOf_add4 (idx : Nat) : pcOf idx + 4#64 = pcOf (idx + 1) := by
  unfold pcOf PROG_BASE RESET_PC
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem pcOf_aligned (idx : Nat) (h : idx < 76) : jumpMisaligned (pcOf idx) = false := by
  rw [jumpMisaligned_eq_false_iff, pcOf_toNat idx h]; omega

private theorem pcOf_add_bOff {src dst : Nat} (hs : src < 76) (hd : dst < 76) :
    pcOf src + (bOff src dst).signExtend 64 = pcOf dst := by
  apply BitVec.eq_of_toNat_eq
  have hse : ((bOff src dst).signExtend 64).toInt = 4 * ((dst : Int) - (src : Int)) := by
    rw [BitVec.toInt_signExtend_of_le (by decide : 13 ≤ 64), bOff, BitVec.toInt_ofInt, Int.bmod_def]
    have h1 : ((2 ^ 13 : Nat) : Int) = 8192 := by decide
    rw [h1]
    split <;> omega
  have htoNat := BitVec.toInt_eq_toNat_cond ((bOff src dst).signExtend 64)
  rw [BitVec.toNat_add, pcOf_toNat src hs, pcOf_toNat dst hd]
  split at htoNat <;> omega

private theorem pcOf_add_jOff {src dst : Nat} (hs : src < 76) (hd : dst < 76) :
    pcOf src + (jOff src dst).signExtend 64 = pcOf dst := by
  apply BitVec.eq_of_toNat_eq
  have hse : ((jOff src dst).signExtend 64).toInt = 4 * ((dst : Int) - (src : Int)) := by
    rw [BitVec.toInt_signExtend_of_le (by decide : 21 ≤ 64), jOff, BitVec.toInt_ofInt, Int.bmod_def]
    have h1 : ((2 ^ 21 : Nat) : Int) = 2097152 := by decide
    rw [h1]
    split <;> omega
  have htoNat := BitVec.toInt_eq_toNat_cond ((jOff src dst).signExtend 64)
  rw [BitVec.toNat_add, pcOf_toNat src hs, pcOf_toNat dst hd]
  split at htoNat <;> omega

private theorem readReg3_writeReg3 (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) (r : BitVec 5) :
    readReg3 (writeReg3 st rd v) r = if rd ≠ 0#5 ∧ r = rd then v else readReg3 st r := by
  unfold readReg3 writeReg3
  by_cases hrd : rd = 0#5
  · subst hrd; simp
  · by_cases hr0 : r = 0#5
    · subst hr0; simp [hrd, Ne.symm hrd]
    · by_cases hrr : r = rd
      · subst hrr; simp [hrd]
      · simp [hrd, hr0, hrr]

private theorem step_fetch_base {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx) :
    let stf := { st with mcycle := st.mcycle + 1 }
    st.stopped = false ∧
    bumpWalk stf = stf ∧
    translateStage3 stf st.pc 4 .exec = .ok (pcOf idx) ∧
    inDramRange (pcOf idx) 4 = true ∧
    readU32 stf.mem (pcOf idx) = resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx) ∧
    st.pc + 4#64 = pcOf (idx + 1) := by
  have hstop : st.stopped = false := hEnv.halted
  have hbw : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } :=
    bumpWalk_m _ hEnv.priv
  have htr : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok (pcOf idx) := by
    rw [hPc]; exact translateStage3_bare_m _ hEnv.priv hEnv.pmpcfg0 _ (Or.inr (Or.inl rfl)) .exec
  have hdram : inDramRange (pcOf idx) 4 = true :=
    inDramRange4_of_bounds (by rw [pcOf_toNat idx hIdx]; omega) (by rw [pcOf_toNat idx hIdx]; omega)
  have hro : readU32 st.mem (pcOf idx) = readU32 initMem (pcOf idx) := by
    apply readU32_of_mem_eq
    intro j hj
    apply hEnv.roMem
    apply inWorkRegion_false_of
    left
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, pcOf_toNat idx hIdx]
    omega
  have hword : readU32 st.mem (pcOf idx) = resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx) :=
    hro.trans (hEnv.prog idx (by rw [prog_len]; exact hIdx))
  exact ⟨hstop, hbw, htr, hdram, hword, by rw [hPc, pcOf_add4]⟩

private theorem finish_writeReg {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} {rd : BitVec 5} (hrd : rd ≠ 0#5) (v : BitVec 64)
    (hEq : stepStage3 st = { writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := pcOf (idx + 1) }) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = v ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  have hbeq : (rd == 0#5) = false := beq_eq_false_iff_ne.mpr hrd
  have hwr : writeReg3 { st with mcycle := st.mcycle + 1 } rd v =
      { st with mcycle := st.mcycle + 1, regs := fun k => if k == rd then v else st.regs k } := by
    unfold writeReg3; rw [hbeq]; rfl
  rw [hEq, hwr]
  refine ⟨⟨hEnv.halted, hEnv.priv, hEnv.satp, hEnv.pmpcfg0, hEnv.mstatus, hEnv.prog, hEnv.roMem⟩,
    rfl, rfl, rfl, ?_, fun r hr => ?_⟩
  · unfold readReg3; rw [hbeq]; simp
  · unfold readReg3
    by_cases hr0 : r = 0#5
    · subst hr0; rfl
    · simp [hr0, beq_eq_false_iff_ne.mpr hr]

private theorem finish_branch {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx dst : Nat} (hdst : dst < 76) (take : Bool)
    (hEq : stepStage3 st =
      if take && jumpMisaligned (pcOf dst) then
        trap3 { st with mcycle := st.mcycle + 1 } CAUSE_FETCH_MISALIGNED (pcOf dst)
      else { st with mcycle := st.mcycle + 1, pc := if take then pcOf dst else pcOf (idx + 1) }) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = (if take then pcOf dst else pcOf (idx + 1)) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    (∀ r : BitVec 5, readReg3 (stepStage3 st) r = readReg3 st r) := by
  rw [hEq, pcOf_aligned dst hdst, Bool.and_false, ite_eq_right (fun h => Bool.false_ne_true h)]
  exact ⟨⟨hEnv.halted, hEnv.priv, hEnv.satp, hEnv.pmpcfg0, hEnv.mstatus, hEnv.prog, hEnv.roMem⟩,
    rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_execBody {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {ins : Stage3Instr}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = ins) :
    stepStage3 st = s3ExecBody st { st with mcycle := st.mcycle + 1 }
      (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) ins := by
  obtain ⟨hs, hbw, htr, hdr, hw, _⟩ := step_fetch_base hEnv hIdx hPc
  rw [stepStage3_eq_execBody st _ (pcOf idx) _ hs hbw htr hdr hw, hDec]

private theorem step_auipc {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd : BitVec 5} (hrd : rd ≠ 0#5) {imm20 : BitVec 20}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.auipc rd imm20)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = pcOf idx + (imm20 ++ 0#12).signExtend 64 ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]

private theorem step_lui {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd : BitVec 5} (hrd : rd ≠ 0#5) {imm20 : BitVec 20}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.lui rd imm20)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = (imm20 ++ 0#12).signExtend 64 ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]

private theorem step_addi {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 : BitVec 5} (hrd : rd ≠ 0#5) {imm12 : BitVec 12}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.addi rd rs1 imm12)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readReg3 st rs1 + imm12.signExtend 64 ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]; rfl

private theorem step_xori {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 : BitVec 5} (hrd : rd ≠ 0#5) {imm12 : BitVec 12}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.xori rd rs1 imm12)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readReg3 st rs1 ^^^ imm12.signExtend 64 ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]; rfl

private theorem step_slli {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 : BitVec 5} (hrd : rd ≠ 0#5) {shamt : BitVec 6}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.slli rd rs1 shamt)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readReg3 st rs1 <<< shamt.toNat ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]; rfl

private theorem step_add {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 rs2 : BitVec 5} (hrd : rd ≠ 0#5)
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.add rd rs1 rs2)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readReg3 st rs1 + readReg3 st rs2 ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]; rfl

private theorem step_sub {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 rs2 : BitVec 5} (hrd : rd ≠ 0#5)
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.sub rd rs1 rs2)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readReg3 st rs1 - readReg3 st rs2 ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]; rfl

private theorem step_sll {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 rs2 : BitVec 5} (hrd : rd ≠ 0#5)
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.sll rd rs1 rs2)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readReg3 st rs1 <<< ((readReg3 st rs2).extractLsb' 0 6).toNat ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]; rfl

private theorem step_or {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 rs2 : BitVec 5} (hrd : rd ≠ 0#5)
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.or rd rs1 rs2)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readReg3 st rs1 ||| readReg3 st rs2 ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]; rfl

private theorem step_and {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 rs2 : BitVec 5} (hrd : rd ≠ 0#5)
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.and rd rs1 rs2)) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readReg3 st rs1 &&& readReg3 st rs2 ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]; rfl

private theorem doLoad3_ld_bare_m (st1 : Stage3State) (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64)
    (hpriv : st1.privMode = PRIV_M) (hcfg : st1.pmpcfg0 = 0#64) (hms : st1.mstatus = 0x0000000A00001800#64)
    (hDram : inDramRange va 8 = true) :
    doLoad3 st1 nextPc rd va 8 false = { writeReg3 st1 rd (readU64 st1.mem va) with pc := nextPc } := by
  unfold doLoad3
  simp only [bumpDataWalk_m st1 hpriv hms, dataView_bare_m st1 hpriv hms,
    translateStage3_bare_m st1 hpriv hcfg va (Or.inr (Or.inr rfl)) .read, hDram, ↓reduceIte]

private theorem doStore3_sd_bare_m (st1 : Stage3State) (nextPc va val : BitVec 64)
    (hpriv : st1.privMode = PRIV_M) (hcfg : st1.pmpcfg0 = 0#64) (hms : st1.mstatus = 0x0000000A00001800#64)
    (hDram : inDramRange va 8 = true) :
    doStore3 st1 nextPc va val 8 = { st1 with mem := writeU64 st1.mem va val, pc := nextPc } := by
  unfold doStore3
  simp only [bumpDataWalk_m st1 hpriv hms, dataView_bare_m st1 hpriv hms,
    translateStage3_bare_m st1 hpriv hcfg va (Or.inr (Or.inr rfl)) .write, hDram, ↓reduceIte]

private theorem doStore3_sb_uart_bare_m (st1 : Stage3State) (nextPc val : BitVec 64)
    (hpriv : st1.privMode = PRIV_M) (hcfg : st1.pmpcfg0 = 0#64) (hms : st1.mstatus = 0x0000000A00001800#64) :
    doStore3 st1 nextPc UART_TX_ADDR val 1 =
      { st1 with uartTx := st1.uartTx ++ [val.extractLsb' 0 8], pc := nextPc } := by
  unfold doStore3
  simp only [bumpDataWalk_m st1 hpriv hms, dataView_bare_m st1 hpriv hms,
    translateStage3_bare_m st1 hpriv hcfg UART0_BASE (Or.inl rfl) .write,
    storeBytePhys3, UART_TX_ADDR, beq_self_eq_true, ↓reduceIte]

private theorem step_ld {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rd rs1 : BitVec 5} (hrd : rd ≠ 0#5) {imm12 : BitVec 12}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.ld rd rs1 imm12))
    (hDram : inDramRange (readReg3 st rs1 + imm12.signExtend 64) 8 = true) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    readReg3 (stepStage3 st) rd = readU64 st.mem (readReg3 st rs1 + imm12.signExtend 64) ∧
    (∀ r : BitVec 5, r ≠ rd → readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_writeReg hEnv hrd
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]
  have h1 : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = readReg3 st rs1 := rfl
  rw [h1, doLoad3_ld_bare_m { st with mcycle := st.mcycle + 1 } _ _ _ hEnv.priv hEnv.pmpcfg0 hEnv.mstatus hDram,
      hPc, pcOf_add4]

private theorem step_sd_work {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rs1 rs2 : BitVec 5} {imm12 : BitVec 12}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.sd rs1 rs2 imm12))
    (hlo : 0x80004000 ≤ (readReg3 st rs1 + imm12.signExtend 64).toNat)
    (hhi : (readReg3 st rs1 + imm12.signExtend 64).toNat + 8 ≤ 0x80008000) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = writeU64 st.mem (readReg3 st rs1 + imm12.signExtend 64) (readReg3 st rs2) ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    (∀ r : BitVec 5, readReg3 (stepStage3 st) r = readReg3 st r) := by
  have hDram : inDramRange (readReg3 st rs1 + imm12.signExtend 64) 8 = true :=
    inDramRange8_of_bounds (by omega) (by omega)
  have hEq : stepStage3 st =
      { st with
        mcycle := st.mcycle + 1,
        mem := writeU64 st.mem (readReg3 st rs1 + imm12.signExtend 64) (readReg3 st rs2),
        pc := pcOf (idx + 1) } := by
    rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]
    have hr1 : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = readReg3 st rs1 := rfl
    have hr2 : readReg3 { st with mcycle := st.mcycle + 1 } rs2 = readReg3 st rs2 := rfl
    rw [hr1, hr2, doStore3_sd_bare_m { st with mcycle := st.mcycle + 1 } _ _ _ hEnv.priv hEnv.pmpcfg0 hEnv.mstatus hDram,
        hPc, pcOf_add4]
  rw [hEq]
  refine ⟨⟨hEnv.halted, hEnv.priv, hEnv.satp, hEnv.pmpcfg0, hEnv.mstatus, hEnv.prog,
    fun a ha => (writeU64_preserves_ro st.mem _ _ hlo hhi a ha).trans (hEnv.roMem a ha)⟩,
    rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_sb_uart {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    {rs1 rs2 : BitVec 5} {imm12 : BitVec 12}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base (.sb rs1 rs2 imm12))
    (hAddr : readReg3 st rs1 + imm12.signExtend 64 = UART_TX_ADDR) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf (idx + 1) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ++ [(readReg3 st rs2).extractLsb' 0 8] ∧
    (∀ r : BitVec 5, readReg3 (stepStage3 st) r = readReg3 st r) := by
  have hEq : stepStage3 st =
      { st with
        mcycle := st.mcycle + 1,
        uartTx := st.uartTx ++ [(readReg3 st rs2).extractLsb' 0 8],
        pc := pcOf (idx + 1) } := by
    rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]
    have hr1 : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = readReg3 st rs1 := rfl
    have hr2 : readReg3 { st with mcycle := st.mcycle + 1 } rs2 = readReg3 st rs2 := rfl
    rw [hr1, hr2, hAddr, doStore3_sb_uart_bare_m { st with mcycle := st.mcycle + 1 } _ _ hEnv.priv hEnv.pmpcfg0 hEnv.mstatus,
        hPc, pcOf_add4]
  rw [hEq]
  exact ⟨⟨hEnv.halted, hEnv.priv, hEnv.satp, hEnv.pmpcfg0, hEnv.mstatus, hEnv.prog, hEnv.roMem⟩,
    rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_beq {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx dst : Nat} (hIdx : idx < 76) (hDst : dst < 76)
    (hPc : st.pc = pcOf idx) {rs1 rs2 : BitVec 5}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) =
      .base (.beq rs1 rs2 (bOff idx dst))) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = (if readReg3 st rs1 == readReg3 st rs2 then pcOf dst else pcOf (idx + 1)) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    (∀ r : BitVec 5, readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_branch hEnv hDst
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]
  rw [hPc, pcOf_add4, pcOf_add_bOff hIdx hDst]; rfl

private theorem step_bne {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx dst : Nat} (hIdx : idx < 76) (hDst : dst < 76)
    (hPc : st.pc = pcOf idx) {rs1 rs2 : BitVec 5}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) =
      .base (.bne rs1 rs2 (bOff idx dst))) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = (if readReg3 st rs1 != readReg3 st rs2 then pcOf dst else pcOf (idx + 1)) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    (∀ r : BitVec 5, readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_branch hEnv hDst
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]
  rw [hPc, pcOf_add4, pcOf_add_bOff hIdx hDst]; rfl

private theorem step_bltu {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx dst : Nat} (hIdx : idx < 76) (hDst : dst < 76)
    (hPc : st.pc = pcOf idx) {rs1 rs2 : BitVec 5}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) =
      .base (.bltu rs1 rs2 (bOff idx dst))) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = (if BitVec.ult (readReg3 st rs1) (readReg3 st rs2) then pcOf dst else pcOf (idx + 1)) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    (∀ r : BitVec 5, readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_branch hEnv hDst
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]
  rw [hPc, pcOf_add4, pcOf_add_bOff hIdx hDst]; rfl

private theorem step_bgeu {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx dst : Nat} (hIdx : idx < 76) (hDst : dst < 76)
    (hPc : st.pc = pcOf idx) {rs1 rs2 : BitVec 5}
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) =
      .base (.bgeu rs1 rs2 (bOff idx dst))) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = (if !BitVec.ult (readReg3 st rs1) (readReg3 st rs2) then pcOf dst else pcOf (idx + 1)) ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    (∀ r : BitVec 5, readReg3 (stepStage3 st) r = readReg3 st r) := by
  apply finish_branch hEnv hDst
  rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]
  rw [hPc, pcOf_add4, pcOf_add_bOff hIdx hDst]; rfl

private theorem step_jal_x0 {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx dst : Nat} (hIdx : idx < 76) (hDst : dst < 76)
    (hPc : st.pc = pcOf idx)
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) =
      .base (.jal rX0 (jOff idx dst))) :
    ExecEnv (stepStage3 st) initMem ∧
    (stepStage3 st).pc = pcOf dst ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    (∀ r : BitVec 5, readReg3 (stepStage3 st) r = readReg3 st r) := by
  have hEq : stepStage3 st = { st with mcycle := st.mcycle + 1, pc := pcOf dst } := by
    rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]
    rw [hPc, pcOf_add_jOff hIdx hDst, pcOf_aligned dst hDst]
    simp [writeReg3, rX0]
  rw [hEq]
  exact ⟨⟨hEnv.halted, hEnv.priv, hEnv.satp, hEnv.pmpcfg0, hEnv.mstatus, hEnv.prog, hEnv.roMem⟩,
    rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_wfi {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idx : Nat} (hIdx : idx < 76) (hPc : st.pc = pcOf idx)
    (hDec : decodeStage3 (resolutionCheckerProg[idx]'(by rw [prog_len]; exact hIdx)) = .base .wfi) :
    (stepStage3 st).halted = true ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx := by
  have hEq : stepStage3 st = { st with mcycle := st.mcycle + 1, halted := true, pc := pcOf (idx + 1) } := by
    rw [step_execBody hEnv hIdx hPc hDec]; dsimp only [s3ExecBody]; rw [hPc, pcOf_add4]
    have hwl : wfiIllegal PRIV_M 0x0000000A00001800#64 = false := by decide
    have hp : ({ st with mcycle := st.mcycle + 1 }).privMode = PRIV_M := hEnv.priv
    have hm : ({ st with mcycle := st.mcycle + 1 }).mstatus = 0x0000000A00001800#64 := hEnv.mstatus
    rw [hp, hm, hwl]; rfl
  rw [hEq]
  exact ⟨rfl, rfl, rfl⟩

/-! ### Part 4.7: Symbolic Execution of `resolutionCheckerProg` on `Stage3Isa` (Private) -/

private theorem runStage3_succ (n : Nat) (st : Stage3State) :
    runStage3 (n + 1) st = stepStage3 (runStage3 n st) := by
  rw [runStage3_add n 1]; rfl

private theorem RunRO.snoc {initMem : BitVec 64 → BitVec 8} {n : Nat} {st : Stage3State}
    (h : RunRO initMem n st) (h1 : PreservesRO initMem (stepStage3 (runStage3 n st)).mem) :
    RunRO initMem (n + 1) st := by
  intro j hj
  by_cases hjn : j ≤ n
  · exact h j hjn
  · obtain rfl : j = n + 1 := by omega
    rw [runStage3_succ]; exact h1

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b == 0#64) = ((a == 0#64) && (b == 0#64)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true]
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
      rw [BitVec.getLsbD_zero]; exact h1.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
      rw [BitVec.getLsbD_zero]; exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv64_xor_neg1 (x : BitVec 64) :
    x ^^^ (0xFFF#12).signExtend 64 = ~~~x := by
  have hff : (0xFFF#12).signExtend 64 = BitVec.allOnes 64 := by decide
  rw [hff]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, decide_eq_true hi]
  cases x.getLsbD i <;> rfl

private theorem bv64_add_neg1 {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + (0xFFF#12).signExtend 64 = BitVec.ofNat 64 (n - 1) := by
  have hff : (0xFFF#12).signExtend 64 = BitVec.allOnes 64 := by decide
  rw [hff]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_allOnes, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv64_sub_ofNat {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_slli4 {n : Nat} (_hn : 16 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem bv64_extract6_toNat {v : Nat} (hv : v < 64) :
    ((BitVec.ofNat 64 v).extractLsb' 0 6).toNat = v := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

private theorem bv64_ult_iff (a b : BitVec 64) : BitVec.ult a b = decide (a.toNat < b.toNat) := rfl

private theorem decodeFormula64_size_of_le (initMem : BitVec 64 → BitVec 8)
    (hle : (readU64 initMem NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES) :
    (decodeFormula64FromMem initMem).size = (readU64 initMem NUM_CLAUSES_ADDR).toNat := by
  unfold decodeFormula64FromMem
  simp only [hle, ↓reduceIte, Array.size_ofFn]

private theorem decodeFormula64_getElem_of_le (initMem : BitVec 64 → BitVec 8)
    (hle : (readU64 initMem NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES)
    (idx : Nat) (hidx : idx < (decodeFormula64FromMem initMem).size) :
    (decodeFormula64FromMem initMem)[idx] = readClause64 initMem (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)) := by
  unfold decodeFormula64FromMem
  simp only [hle, ↓reduceIte, Array.getElem_ofFn]

private theorem decodeProof64_length_of_le (initMem : BitVec 64 → BitVec 8)
    (hle : (readU64 initMem NUM_STEPS_ADDR).toNat ≤ MAX_STEPS) :
    (decodeProof64FromMem initMem).length = (readU64 initMem NUM_STEPS_ADDR).toNat := by
  unfold decodeProof64FromMem
  simp only [hle, ↓reduceIte, List.length_map, List.length_range]

private theorem decodeProof64_getElem_of_le (initMem : BitVec 64 → BitVec 8)
    (hle : (readU64 initMem NUM_STEPS_ADDR).toNat ≤ MAX_STEPS)
    (k : Nat) (hk : k < (decodeProof64FromMem initMem).length) :
    (decodeProof64FromMem initMem)[k] = readResStep64 initMem (PROOF_BASE + BitVec.ofNat 64 (24 * k)) := by
  unfold decodeProof64FromMem
  simp only [hle, ↓reduceIte, List.getElem_map, List.getElem_range]

private theorem run_reject {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 73) (hTx : st.uartTx = [])
    (hUart : readReg3 st rUart = UART_TX_ADDR) :
    (runStage3 3 st).halted = true ∧
    (runStage3 3 st).uartTx = [UART_REJECTED_BYTE] ∧
    RunRO initMem 3 st := by
  have h1 := step_addi hEnv (idx := 73) (by decide) hPc (rd := rTmp) (by decide) (rs1 := rX0) (imm12 := 0x046#12) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, _, hT1, hR1, hO1⟩ := h1
  have hU1 : readReg3 s1 rUart = UART_TX_ADDR := (hO1 rUart (by decide)).trans hUart
  have hTmp1 : readReg3 s1 rTmp = 0x46#64 := by
    rw [hR1]; change 0#64 + (0x046#12).signExtend 64 = 0x46#64; decide
  have h2 := step_sb_uart hE1 (idx := 74) (by decide) hP1 (rs1 := rUart) (rs2 := rTmp) (imm12 := 0#12)
    (by decide +kernel) (by rw [hU1]; decide)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, _, hT2, _⟩ := h2
  have h3 := step_wfi hE2 (idx := 75) (by decide) hP2 (by decide +kernel)
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by
    rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2, h3.2.1]; exact hE2.roMem)
  have hRun3 : runStage3 3 st = stepStage3 s2 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2]
  have hByte : (readReg3 s1 rTmp).extractLsb' 0 8 = UART_REJECTED_BYTE := by rw [hTmp1]; decide
  rw [hRun3]
  exact ⟨h3.1, by rw [h3.2.2, hT2, hT1, hTx, hByte]; rfl, hRO3⟩

private theorem run_accept {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 70) (hTx : st.uartTx = [])
    (hUart : readReg3 st rUart = UART_TX_ADDR) :
    (runStage3 3 st).halted = true ∧
    (runStage3 3 st).uartTx = [UART_REFUTED_BYTE] ∧
    RunRO initMem 3 st := by
  have h1 := step_addi hEnv (idx := 70) (by decide) hPc (rd := rTmp) (by decide) (rs1 := rX0) (imm12 := 0x052#12) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, _, hT1, hR1, hO1⟩ := h1
  have hU1 : readReg3 s1 rUart = UART_TX_ADDR := (hO1 rUart (by decide)).trans hUart
  have hTmp1 : readReg3 s1 rTmp = 0x52#64 := by
    rw [hR1]; change 0#64 + (0x052#12).signExtend 64 = 0x52#64; decide
  have h2 := step_sb_uart hE1 (idx := 71) (by decide) hP1 (rs1 := rUart) (rs2 := rTmp) (imm12 := 0#12)
    (by decide +kernel) (by rw [hU1]; decide)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, _, hT2, _⟩ := h2
  have h3 := step_wfi hE2 (idx := 72) (by decide) hP2 (by decide +kernel)
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by
    rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2, h3.2.1]; exact hE2.roMem)
  have hRun3 : runStage3 3 st = stepStage3 s2 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2]
  have hByte : (readReg3 s1 rTmp).extractLsb' 0 8 = UART_REFUTED_BYTE := by rw [hTmp1]; decide
  rw [hRun3]
  exact ⟨h3.1, by rw [h3.2.2, hT2, hT1, hTx, hByte]; rfl, hRO3⟩

private theorem run_check_empty {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 68) (hTx : st.uartTx = [])
    (hUart : readReg3 st rUart = UART_TX_ADDR)
    (c : Clause64) (hLP : readReg3 st rLastPos = c.pos) (hLN : readReg3 st rLastNeg = c.neg) :
    (runStage3 5 st).halted = true ∧
    (runStage3 5 st).uartTx = (if c.isEmpty then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE]) ∧
    RunRO initMem 5 st := by
  have h1 := step_or hEnv (idx := 68) (by decide) hPc (rd := rTmp) (by decide) (rs1 := rLastPos) (rs2 := rLastNeg) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, _, hT1, hR1, hO1⟩ := h1
  have hTmp1 : readReg3 s1 rTmp = c.pos ||| c.neg := by rw [hR1, hLP, hLN]
  have hU1 : readReg3 s1 rUart = UART_TX_ADDR := (hO1 rUart (by decide)).trans hUart
  have h2 := step_bne hE1 (idx := 69) (dst := 73) (by decide) (by decide) hP1 (rs1 := rTmp) (rs2 := rX0) (by decide +kernel)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, _, hT2, hO2⟩ := h2
  have hRun2 : runStage3 2 st = s2 := by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]
  have hU2 : readReg3 s2 rUart = UART_TX_ADDR := (hO2 rUart).trans hU1
  have hTx2 : s2.uartTx = [] := by rw [hT2, hT1, hTx]
  have hCond : (readReg3 s1 rTmp != readReg3 s1 rX0) = !c.isEmpty := by
    rw [hTmp1]; change (!((c.pos ||| c.neg) == 0#64)) = !((c.pos == 0#64) && (c.neg == 0#64))
    rw [bv64_or_eq_zero_iff]
  rw [hCond] at hP2
  rw [show (5 : Nat) = 2 + 3 by decide, runStage3_add 2 3, hRun2]
  cases hEmp : c.isEmpty
  · rw [hEmp] at hP2; simp only [Bool.not_false, ↓reduceIte] at hP2
    obtain ⟨hH, hU, hR⟩ := run_reject hE2 hP2 hTx2 hU2
    exact ⟨hH, by simpa [hEmp] using hU, RunRO.trans hRO2 (by rw [hRun2]; exact hR)⟩
  · rw [hEmp] at hP2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP2
    obtain ⟨hH, hU, hR⟩ := run_accept hE2 hP2 hTx2 hU2
    exact ⟨hH, by simpa [hEmp] using hU, RunRO.trans hRO2 (by rw [hRun2]; exact hR)⟩

private theorem run_load_clause_at {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) {idxLd : Nat} (hLd : idxLd + 1 < 76) (hPc : st.pc = pcOf idxLd)
    {rP rN : BitVec 5} (hrP : rP ≠ 0#5) (hrN : rN ≠ 0#5) (hPN : rP ≠ rN)
    (hPtrNeP : rPtr ≠ rP)
    (hDec0 : decodeStage3 (resolutionCheckerProg[idxLd]'(by rw [prog_len]; omega)) = .base (.ld rP rPtr 0#12))
    (hDec1 : decodeStage3 (resolutionCheckerProg[idxLd + 1]'(by rw [prog_len]; omega)) = .base (.ld rN rPtr 8#12))
    {base : BitVec 64} (hPtr : readReg3 st rPtr = base)
    (hlo : 0x80000000 ≤ base.toNat) (hhi : base.toNat + 16 ≤ 0x80010000) :
    let st' := runStage3 2 st
    ExecEnv st' initMem ∧
    st'.pc = pcOf (idxLd + 2) ∧
    st'.mem = st.mem ∧
    st'.uartTx = st.uartTx ∧
    RunRO initMem 2 st ∧
    readReg3 st' rP = (readClause64 st.mem base).pos ∧
    readReg3 st' rN = (readClause64 st.mem base).neg ∧
    (∀ r : BitVec 5, r ≠ rP → r ≠ rN → readReg3 st' r = readReg3 st r) := by
  have hD0 : inDramRange (readReg3 st rPtr + (0#12).signExtend 64) 8 = true := by
    rw [hPtr, show (0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    exact inDramRange8_of_bounds hlo (by omega)
  have h1 := step_ld hEnv (by omega) hPc hrP hDec0 hD0
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hR1, hO1⟩ := h1
  have hPtr1 : readReg3 s1 rPtr = base := (hO1 rPtr hPtrNeP).trans hPtr
  have hD1 : inDramRange (readReg3 s1 rPtr + (8#12).signExtend 64) 8 = true := by
    rw [hPtr1, show (8#12).signExtend 64 = 8#64 from by decide]
    exact inDramRange8_of_bounds
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h2 := step_ld hE1 (by omega) hP1 hrN hDec1 hD1
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
  have hRun2 : runStage3 2 st = s2 := by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]
  dsimp only; rw [hRun2]
  refine ⟨hE2, hP2, hM2.trans hM1, hT2.trans hT1, hRO2, ?_, ?_, ?_⟩
  · rw [hO2 rP hPN, hR1, hPtr, show (0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]; rfl
  · rw [hR2, hM1, hPtr1, show (8#12).signExtend 64 = 8#64 from by decide]; rfl
  · intro r hr1 hr2; exact (hO2 r hr2).trans (hO1 r hr1)

private theorem run_load_c1 {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    {formula table : Array Clause64} {k idx : Nat}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 32)
    (hFormMax : formula.size ≤ MAX_FORMULA_CLAUSES)
    (hFormEq : formula = decodeFormula64FromMem initMem)
    (hNumCMem : (readU64 initMem NUM_CLAUSES_ADDR).toNat = formula.size)
    (hkMax : k ≤ MAX_STEPS) (hTblSz : table.size = formula.size + k)
    (hIdx : idx < table.size)
    (hTblForm : ∀ j : Nat, (hj : j < formula.size) → table[j]'(by omega) = formula[j])
    (hTblWork : ∀ m : Nat, (hm : m < k) →
      readClause64 st.mem (WORK_BASE + BitVec.ofNat 64 (16 * m)) = table[formula.size + m]'(by omega))
    (hFB : readReg3 st rFormBase = FORMULA_BASE)
    (hWB : readReg3 st rWorkBase = WORK_BASE)
    (hNC : readReg3 st rNumC = BitVec.ofNat 64 formula.size)
    (hI : readReg3 st rI = BitVec.ofNat 64 idx) :
    ∃ n1 : Nat, n1 ≤ 7 ∧
      let st' := runStage3 n1 st
      ExecEnv st' initMem ∧
      st'.pc = pcOf 41 ∧
      st'.mem = st.mem ∧
      st'.uartTx = st.uartTx ∧
      RunRO initMem n1 st ∧
      readReg3 st' rP1 = table[idx].pos ∧
      readReg3 st' rN1 = table[idx].neg ∧
      (∀ r : BitVec 5, r ≠ rTmp → r ≠ rPtr → r ≠ rP1 → r ≠ rN1 → readReg3 st' r = readReg3 st r) := by
  have h1 := step_bltu hEnv (idx := 32) (dst := 37) (by decide) (by decide) hPc (rs1 := rI) (rs2 := rNumC) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hO1⟩ := h1
  have hCond : BitVec.ult (readReg3 st rI) (readReg3 st rNumC) = decide (idx < formula.size) := by
    rw [hI, hNC, bv64_ult_iff]
    simp only [BitVec.toNat_ofNat]
    have h1 : idx < 2 ^ 64 := by unfold MAX_FORMULA_CLAUSES MAX_STEPS at *; omega
    have h2 : formula.size < 2 ^ 64 := by unfold MAX_FORMULA_CLAUSES at *; omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rw [hCond] at hP1
  by_cases hlt : idx < formula.size
  · simp only [hlt, decide_true, ↓reduceIte] at hP1
    have h2 := step_slli hE1 (idx := 37) (by decide) hP1 (rd := rTmp) (by decide) (rs1 := rI) (shamt := 4#6) (by decide +kernel)
    have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
    generalize hs2 : stepStage3 s1 = s2 at h2
    obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
    have hTmp2 : readReg3 s2 rTmp = BitVec.ofNat 64 (16 * idx) := by
      rw [hR2, hO1 rI, hI]; exact bv64_slli4 (by unfold MAX_FORMULA_CLAUSES at *; omega)
    have h3 := step_add hE2 (idx := 38) (by decide) hP2 (rd := rPtr) (by decide) (rs1 := rFormBase) (rs2 := rTmp) (by decide +kernel)
    have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
    generalize hs3 : stepStage3 s2 = s3 at h3
    obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
    have hRun3 : runStage3 3 st = s3 := by rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]
    have hPtr3 : readReg3 s3 rPtr = FORMULA_BASE + BitVec.ofNat 64 (16 * idx) := by
      rw [hR3, hO2 rFormBase (by decide), hO1 rFormBase, hFB, hTmp2]
    have hBaseNat : (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)).toNat = 0x80002000 + 16 * idx := by
      simp only [FORMULA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MAX_FORMULA_CLAUSES at *; omega
    obtain ⟨hE5, hP5, hM5, hT5, hRO45, hRP, hRN, hO5⟩ :=
      run_load_clause_at hE3 (idxLd := 39) (by decide) hP3
        (rP := rP1) (rN := rN1) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hPtr3
        (by rw [hBaseNat]; omega) (by rw [hBaseNat]; unfold MAX_FORMULA_CLAUSES at *; omega)
    have hClEq : readClause64 s3.mem (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)) = table[idx] := by
      have hro : readClause64 s3.mem (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)) =
          readClause64 initMem (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)) := by
        unfold readClause64; congr 1
        · apply readU64_of_mem_eq; intro j hj; apply hE3.roMem; apply inWorkRegion_false_of; left
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBaseNat]; unfold MAX_FORMULA_CLAUSES at *; omega
        · apply readU64_of_mem_eq; intro j hj; apply hE3.roMem; apply inWorkRegion_false_of; left
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBaseNat]; unfold MAX_FORMULA_CLAUSES at *; omega
      rw [hro, hTblForm idx hlt]
      have hle : (readU64 initMem NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES := by omega
      have hget := decodeFormula64_getElem_of_le initMem hle idx (by rw [← hFormEq]; exact hlt)
      simpa [hFormEq] using hget.symm
    refine ⟨5, by decide, ?_⟩
    have hRun5 : runStage3 5 st = runStage3 2 s3 := by rw [← hRun3, ← runStage3_add 3 2]
    dsimp only; rw [hRun5]
    exact ⟨hE5, hP5, hM5.trans (hM3.trans (hM2.trans hM1)), hT5.trans (hT3.trans (hT2.trans hT1)),
      RunRO.trans hRO3 (by rw [hRun3]; exact hRO45),
      by rw [hRP, hClEq], by rw [hRN, hClEq],
      fun r h1 h2 h3 h4 => (hO5 r h3 h4).trans ((hO3 r h2).trans ((hO2 r h1).trans (hO1 r)))⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hP1
    have h2 := step_sub hE1 (idx := 33) (by decide) hP1 (rd := rTmp) (by decide) (rs1 := rI) (rs2 := rNumC) (by decide +kernel)
    have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
    generalize hs2 : stepStage3 s1 = s2 at h2
    obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
    let m := idx - formula.size
    have hmLt : m < k := by omega
    have hTmp2 : readReg3 s2 rTmp = BitVec.ofNat 64 m := by
      rw [hR2, hO1 rI, hO1 rNumC, hI, hNC]
      exact bv64_sub_ofNat (by omega) (by unfold MAX_FORMULA_CLAUSES MAX_STEPS at *; omega)
    have h3 := step_slli hE2 (idx := 34) (by decide) hP2 (rd := rTmp) (by decide) (rs1 := rTmp) (shamt := 4#6) (by decide +kernel)
    have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
    generalize hs3 : stepStage3 s2 = s3 at h3
    obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
    have hTmp3 : readReg3 s3 rTmp = BitVec.ofNat 64 (16 * m) := by
      rw [hR3, hTmp2]; exact bv64_slli4 (by unfold MAX_STEPS at *; omega)
    have h4 := step_add hE3 (idx := 35) (by decide) hP3 (rd := rPtr) (by decide) (rs1 := rWorkBase) (rs2 := rTmp) (by decide +kernel)
    have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
    generalize hs4 : stepStage3 s3 = s4 at h4
    obtain ⟨hE4, hP4, hM4, hT4, hR4, hO4⟩ := h4
    have hPtr4 : readReg3 s4 rPtr = WORK_BASE + BitVec.ofNat 64 (16 * m) := by
      rw [hR4, hO3 rWorkBase (by decide), hO2 rWorkBase (by decide), hO1 rWorkBase, hWB, hTmp3]
    have h5 := step_jal_x0 hE4 (idx := 36) (dst := 39) (by decide) (by decide) hP4 (by decide +kernel)
    have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by
      rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]; exact h5.1.roMem)
    generalize hs5 : stepStage3 s4 = s5 at h5
    obtain ⟨hE5, hP5, hM5, hT5, hO5⟩ := h5
    have hRun5 : runStage3 5 st = s5 := by
      rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5]
    have hPtr5 : readReg3 s5 rPtr = WORK_BASE + BitVec.ofNat 64 (16 * m) := (hO5 rPtr).trans hPtr4
    have hBaseNat : (WORK_BASE + BitVec.ofNat 64 (16 * m)).toNat = 0x80004000 + 16 * m := by
      simp only [WORK_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MAX_STEPS at *; omega
    obtain ⟨hE7, hP7, hM7, hT7, hRO67, hRP, hRN, hO7⟩ :=
      run_load_clause_at hE5 (idxLd := 39) (by decide) hP5
        (rP := rP1) (rN := rN1) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hPtr5
        (by rw [hBaseNat]; omega) (by rw [hBaseNat]; unfold MAX_STEPS at *; omega)
    have hMemEq : s5.mem = st.mem := hM5.trans (hM4.trans (hM3.trans (hM2.trans hM1)))
    have hClEq : readClause64 s5.mem (WORK_BASE + BitVec.ofNat 64 (16 * m)) = table[idx] := by
      rw [hMemEq, hTblWork m hmLt]; congr 1; omega
    refine ⟨7, by decide, ?_⟩
    have hRun7 : runStage3 7 st = runStage3 2 s5 := by rw [← hRun5, ← runStage3_add 5 2]
    dsimp only; rw [hRun7]
    exact ⟨hE7, hP7, hM7.trans hMemEq,
      hT7.trans (hT5.trans (hT4.trans (hT3.trans (hT2.trans hT1)))),
      RunRO.trans hRO5 (by rw [hRun5]; exact hRO67),
      by rw [hRP, hClEq], by rw [hRN, hClEq],
      fun r h1 h2 h3 h4 => (hO7 r h3 h4).trans ((hO5 r).trans ((hO4 r h2).trans ((hO3 r h1).trans ((hO2 r h1).trans (hO1 r)))))⟩

private theorem run_load_c2 {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    {formula table : Array Clause64} {k idx : Nat}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 41)
    (hFormMax : formula.size ≤ MAX_FORMULA_CLAUSES)
    (hFormEq : formula = decodeFormula64FromMem initMem)
    (hNumCMem : (readU64 initMem NUM_CLAUSES_ADDR).toNat = formula.size)
    (hkMax : k ≤ MAX_STEPS) (hTblSz : table.size = formula.size + k)
    (hIdx : idx < table.size)
    (hTblForm : ∀ j : Nat, (hj : j < formula.size) → table[j]'(by omega) = formula[j])
    (hTblWork : ∀ m : Nat, (hm : m < k) →
      readClause64 st.mem (WORK_BASE + BitVec.ofNat 64 (16 * m)) = table[formula.size + m]'(by omega))
    (hFB : readReg3 st rFormBase = FORMULA_BASE)
    (hWB : readReg3 st rWorkBase = WORK_BASE)
    (hNC : readReg3 st rNumC = BitVec.ofNat 64 formula.size)
    (hJ : readReg3 st rJ = BitVec.ofNat 64 idx) :
    ∃ n2 : Nat, n2 ≤ 7 ∧
      let st' := runStage3 n2 st
      ExecEnv st' initMem ∧
      st'.pc = pcOf 50 ∧
      st'.mem = st.mem ∧
      st'.uartTx = st.uartTx ∧
      RunRO initMem n2 st ∧
      readReg3 st' rP2 = table[idx].pos ∧
      readReg3 st' rN2 = table[idx].neg ∧
      (∀ r : BitVec 5, r ≠ rTmp → r ≠ rPtr → r ≠ rP2 → r ≠ rN2 → readReg3 st' r = readReg3 st r) := by
  have h1 := step_bltu hEnv (idx := 41) (dst := 46) (by decide) (by decide) hPc (rs1 := rJ) (rs2 := rNumC) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hO1⟩ := h1
  have hCond : BitVec.ult (readReg3 st rJ) (readReg3 st rNumC) = decide (idx < formula.size) := by
    rw [hJ, hNC, bv64_ult_iff]
    simp only [BitVec.toNat_ofNat]
    have h1 : idx < 2 ^ 64 := by unfold MAX_FORMULA_CLAUSES MAX_STEPS at *; omega
    have h2 : formula.size < 2 ^ 64 := by unfold MAX_FORMULA_CLAUSES at *; omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rw [hCond] at hP1
  by_cases hlt : idx < formula.size
  · simp only [hlt, decide_true, ↓reduceIte] at hP1
    have h2 := step_slli hE1 (idx := 46) (by decide) hP1 (rd := rTmp) (by decide) (rs1 := rJ) (shamt := 4#6) (by decide +kernel)
    have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
    generalize hs2 : stepStage3 s1 = s2 at h2
    obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
    have hTmp2 : readReg3 s2 rTmp = BitVec.ofNat 64 (16 * idx) := by
      rw [hR2, hO1 rJ, hJ]; exact bv64_slli4 (by unfold MAX_FORMULA_CLAUSES at *; omega)
    have h3 := step_add hE2 (idx := 47) (by decide) hP2 (rd := rPtr) (by decide) (rs1 := rFormBase) (rs2 := rTmp) (by decide +kernel)
    have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
    generalize hs3 : stepStage3 s2 = s3 at h3
    obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
    have hRun3 : runStage3 3 st = s3 := by rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]
    have hPtr3 : readReg3 s3 rPtr = FORMULA_BASE + BitVec.ofNat 64 (16 * idx) := by
      rw [hR3, hO2 rFormBase (by decide), hO1 rFormBase, hFB, hTmp2]
    have hBaseNat : (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)).toNat = 0x80002000 + 16 * idx := by
      simp only [FORMULA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MAX_FORMULA_CLAUSES at *; omega
    obtain ⟨hE5, hP5, hM5, hT5, hRO45, hRP, hRN, hO5⟩ :=
      run_load_clause_at hE3 (idxLd := 48) (by decide) hP3
        (rP := rP2) (rN := rN2) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hPtr3
        (by rw [hBaseNat]; omega) (by rw [hBaseNat]; unfold MAX_FORMULA_CLAUSES at *; omega)
    have hClEq : readClause64 s3.mem (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)) = table[idx] := by
      have hro : readClause64 s3.mem (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)) =
          readClause64 initMem (FORMULA_BASE + BitVec.ofNat 64 (16 * idx)) := by
        unfold readClause64; congr 1
        · apply readU64_of_mem_eq; intro j hj; apply hE3.roMem; apply inWorkRegion_false_of; left
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBaseNat]; unfold MAX_FORMULA_CLAUSES at *; omega
        · apply readU64_of_mem_eq; intro j hj; apply hE3.roMem; apply inWorkRegion_false_of; left
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBaseNat]; unfold MAX_FORMULA_CLAUSES at *; omega
      rw [hro, hTblForm idx hlt]
      have hle : (readU64 initMem NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES := by omega
      have hget := decodeFormula64_getElem_of_le initMem hle idx (by rw [← hFormEq]; exact hlt)
      simpa [hFormEq] using hget.symm
    refine ⟨5, by decide, ?_⟩
    have hRun5 : runStage3 5 st = runStage3 2 s3 := by rw [← hRun3, ← runStage3_add 3 2]
    dsimp only; rw [hRun5]
    exact ⟨hE5, hP5, hM5.trans (hM3.trans (hM2.trans hM1)), hT5.trans (hT3.trans (hT2.trans hT1)),
      RunRO.trans hRO3 (by rw [hRun3]; exact hRO45),
      by rw [hRP, hClEq], by rw [hRN, hClEq],
      fun r h1 h2 h3 h4 => (hO5 r h3 h4).trans ((hO3 r h2).trans ((hO2 r h1).trans (hO1 r)))⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hP1
    have h2 := step_sub hE1 (idx := 42) (by decide) hP1 (rd := rTmp) (by decide) (rs1 := rJ) (rs2 := rNumC) (by decide +kernel)
    have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
    generalize hs2 : stepStage3 s1 = s2 at h2
    obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
    let m := idx - formula.size
    have hmLt : m < k := by omega
    have hTmp2 : readReg3 s2 rTmp = BitVec.ofNat 64 m := by
      rw [hR2, hO1 rJ, hO1 rNumC, hJ, hNC]
      exact bv64_sub_ofNat (by omega) (by unfold MAX_FORMULA_CLAUSES MAX_STEPS at *; omega)
    have h3 := step_slli hE2 (idx := 43) (by decide) hP2 (rd := rTmp) (by decide) (rs1 := rTmp) (shamt := 4#6) (by decide +kernel)
    have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
    generalize hs3 : stepStage3 s2 = s3 at h3
    obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
    have hTmp3 : readReg3 s3 rTmp = BitVec.ofNat 64 (16 * m) := by
      rw [hR3, hTmp2]; exact bv64_slli4 (by unfold MAX_STEPS at *; omega)
    have h4 := step_add hE3 (idx := 44) (by decide) hP3 (rd := rPtr) (by decide) (rs1 := rWorkBase) (rs2 := rTmp) (by decide +kernel)
    have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
    generalize hs4 : stepStage3 s3 = s4 at h4
    obtain ⟨hE4, hP4, hM4, hT4, hR4, hO4⟩ := h4
    have hPtr4 : readReg3 s4 rPtr = WORK_BASE + BitVec.ofNat 64 (16 * m) := by
      rw [hR4, hO3 rWorkBase (by decide), hO2 rWorkBase (by decide), hO1 rWorkBase, hWB, hTmp3]
    have h5 := step_jal_x0 hE4 (idx := 45) (dst := 48) (by decide) (by decide) hP4 (by decide +kernel)
    have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by
      rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]; exact h5.1.roMem)
    generalize hs5 : stepStage3 s4 = s5 at h5
    obtain ⟨hE5, hP5, hM5, hT5, hO5⟩ := h5
    have hRun5 : runStage3 5 st = s5 := by
      rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5]
    have hPtr5 : readReg3 s5 rPtr = WORK_BASE + BitVec.ofNat 64 (16 * m) := (hO5 rPtr).trans hPtr4
    have hBaseNat : (WORK_BASE + BitVec.ofNat 64 (16 * m)).toNat = 0x80004000 + 16 * m := by
      simp only [WORK_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MAX_STEPS at *; omega
    obtain ⟨hE7, hP7, hM7, hT7, hRO67, hRP, hRN, hO7⟩ :=
      run_load_clause_at hE5 (idxLd := 48) (by decide) hP5
        (rP := rP2) (rN := rN2) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hPtr5
        (by rw [hBaseNat]; omega) (by rw [hBaseNat]; unfold MAX_STEPS at *; omega)
    have hMemEq : s5.mem = st.mem := hM5.trans (hM4.trans (hM3.trans (hM2.trans hM1)))
    have hClEq : readClause64 s5.mem (WORK_BASE + BitVec.ofNat 64 (16 * m)) = table[idx] := by
      rw [hMemEq, hTblWork m hmLt]; congr 1; omega
    refine ⟨7, by decide, ?_⟩
    have hRun7 : runStage3 7 st = runStage3 2 s5 := by rw [← hRun5, ← runStage3_add 5 2]
    dsimp only; rw [hRun7]
    exact ⟨hE7, hP7, hM7.trans hMemEq,
      hT7.trans (hT5.trans (hT4.trans (hT3.trans (hT2.trans hT1)))),
      RunRO.trans hRO5 (by rw [hRun5]; exact hRO67),
      by rw [hRP, hClEq], by rw [hRN, hClEq],
      fun r h1 h2 h3 h4 => (hO7 r h3 h4).trans ((hO5 r).trans ((hO4 r h2).trans ((hO3 r h1).trans ((hO2 r h1).trans (hO1 r)))))⟩

private theorem toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem toNat_add_ofNat_of_lt {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  have hn : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_of_lt (by omega)
  rw [BitVec.toNat_add, hn, Nat.mod_eq_of_lt h]

private theorem run_load_step {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    {k : Nat} {s : ResStep64} {remLen : Nat}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 25)
    (hkLt : k < MAX_STEPS) (hRemPos : 1 ≤ remLen) (hRemLt : remLen < 2 ^ 64)
    (hRem : readReg3 st rRem = BitVec.ofNat 64 remLen)
    (hPP : readReg3 st rProofPtr = PROOF_BASE + BitVec.ofNat 64 (24 * k))
    (hStep : readResStep64 initMem (PROOF_BASE + BitVec.ofNat 64 (24 * k)) = s) :
    let st' := runStage3 4 st
    ExecEnv st' initMem ∧
    st'.pc = pcOf 29 ∧
    st'.mem = st.mem ∧
    st'.uartTx = st.uartTx ∧
    RunRO initMem 4 st ∧
    (readReg3 st' rI).toNat = s.i ∧
    (readReg3 st' rJ).toNat = s.j ∧
    (readReg3 st' rV).toNat = s.v ∧
    (∀ r : BitVec 5, r ≠ rI → r ≠ rJ → r ≠ rV → readReg3 st' r = readReg3 st r) := by
  have hk1024 : k < 1024 := hkLt
  have h1 := step_beq hEnv (idx := 25) (dst := 68) (by decide) (by decide) hPc (rs1 := rRem) (rs2 := rX0) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hO1⟩ := h1
  have hRemNe : (readReg3 st rRem == readReg3 st rX0) = false := by
    rw [hRem]; change (BitVec.ofNat 64 remLen == 0#64) = false
    rw [beq_eq_false_iff_ne]; intro heq
    have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega
  rw [hRemNe] at hP1; simp only [Bool.false_eq_true, ↓reduceIte] at hP1
  have hPPNat : (PROOF_BASE + BitVec.ofNat 64 (24 * k)).toNat = 0x80008000 + 24 * k := by
    rw [toNat_add_ofNat_of_lt (by rw [show PROOF_BASE.toNat = 0x80008000 from rfl]; omega),
        show PROOF_BASE.toNat = 0x80008000 from rfl]
  have hPPAddNat (off : Nat) (hoff : off ≤ 24) :
      (PROOF_BASE + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 off).toNat = 0x80008000 + 24 * k + off := by
    rw [toNat_add_ofNat_of_lt (by rw [hPPNat]; omega), hPPNat]
  have hPP1 : readReg3 s1 rProofPtr = PROOF_BASE + BitVec.ofNat 64 (24 * k) := (hO1 rProofPtr).trans hPP
  have hD26 : inDramRange (readReg3 s1 rProofPtr + (0#12).signExtend 64) 8 = true := by
    rw [hPP1, show (0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    exact inDramRange8_of_bounds (by rw [hPPNat]; omega) (by rw [hPPNat]; omega)
  have h2 := step_ld hE1 (idx := 26) (by decide) hP1 (rd := rI) (by decide) (rs1 := rProofPtr) (imm12 := 0#12) (by decide +kernel) hD26
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
  have hPP2 : readReg3 s2 rProofPtr = PROOF_BASE + BitVec.ofNat 64 (24 * k) := (hO2 rProofPtr (by decide)).trans hPP1
  have hD27 : inDramRange (readReg3 s2 rProofPtr + (8#12).signExtend 64) 8 = true := by
    rw [hPP2, show (8#12).signExtend 64 = BitVec.ofNat 64 8 from by decide]
    exact inDramRange8_of_bounds (by rw [hPPAddNat 8 (by decide)]; omega) (by rw [hPPAddNat 8 (by decide)]; omega)
  have h3 := step_ld hE2 (idx := 27) (by decide) hP2 (rd := rJ) (by decide) (rs1 := rProofPtr) (imm12 := 8#12) (by decide +kernel) hD27
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
  generalize hs3 : stepStage3 s2 = s3 at h3
  obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
  have hPP3 : readReg3 s3 rProofPtr = PROOF_BASE + BitVec.ofNat 64 (24 * k) := (hO3 rProofPtr (by decide)).trans hPP2
  have hD28 : inDramRange (readReg3 s3 rProofPtr + (16#12).signExtend 64) 8 = true := by
    rw [hPP3, show (16#12).signExtend 64 = BitVec.ofNat 64 16 from by decide]
    exact inDramRange8_of_bounds (by rw [hPPAddNat 16 (by decide)]; omega) (by rw [hPPAddNat 16 (by decide)]; omega)
  have h4 := step_ld hE3 (idx := 28) (by decide) hP3 (rd := rV) (by decide) (rs1 := rProofPtr) (imm12 := 16#12) (by decide +kernel) hD28
  have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
  generalize hs4 : stepStage3 s3 = s4 at h4
  obtain ⟨hE4, hP4, hM4, hT4, hR4, hO4⟩ := h4
  have hRun4 : runStage3 4 st = s4 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]
  have hProofRO (off : Nat) (hoff : off ≤ 16) :
      readU64 st.mem (PROOF_BASE + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 off) =
      readU64 initMem (PROOF_BASE + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 off) := by
    apply readU64_of_mem_eq; intro j hj
    apply hEnv.roMem; apply inWorkRegion_false_of; right
    rw [toNat_add_ofNat_of_lt (by rw [hPPAddNat off (by omega)]; omega), hPPAddNat off (by omega)]
    omega
  dsimp only; rw [hRun4]
  refine ⟨hE4, hP4, hM4.trans (hM3.trans (hM2.trans hM1)), hT4.trans (hT3.trans (hT2.trans hT1)), hRO4, ?_, ?_, ?_, ?_⟩
  · rw [hO4 rI (by decide), hO3 rI (by decide), hR2, hM1, hPP1,
        show (0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    have h0 := hProofRO 0 (by decide); simp only [BitVec.add_zero] at h0
    rw [h0, ← hStep]; rfl
  · rw [hO4 rJ (by decide), hR3, hM2, hM1, hPP2, show (8#12).signExtend 64 = 8#64 from by decide,
        hProofRO 8 (by decide), ← hStep]; rfl
  · rw [hR4, hM3, hM2, hM1, hPP3, show (16#12).signExtend 64 = 16#64 from by decide,
        hProofRO 16 (by decide), ← hStep]; rfl
  · intro r h1 h2 h3; exact (hO4 r h3).trans ((hO3 r h2).trans ((hO2 r h1).trans (hO1 r)))

private theorem run_check_pivots {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    {c1 c2 : Clause64} {v : Nat}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 50) (hTx : st.uartTx = [])
    (hv : v < 64)
    (hV : readReg3 st rV = BitVec.ofNat 64 v)
    (hP1 : readReg3 st rP1 = c1.pos) (hN2 : readReg3 st rN2 = c2.neg)
    (hUart : readReg3 st rUart = UART_TX_ADDR) :
    (((c1.pos &&& varMask v) != 0#64) && ((c2.neg &&& varMask v) != 0#64)) = true ∧
      (let st' := runStage3 6 st
       ExecEnv st' initMem ∧ st'.pc = pcOf 56 ∧ st'.mem = st.mem ∧ st'.uartTx = [] ∧
       RunRO initMem 6 st ∧ readReg3 st' rMask = varMask v ∧
       (∀ r : BitVec 5, r ≠ rMask → r ≠ rTmp → readReg3 st' r = readReg3 st r)) ∨
    (((c1.pos &&& varMask v) != 0#64) && ((c2.neg &&& varMask v) != 0#64)) = false ∧
      (∃ m : Nat, m ≤ 9 ∧ (runStage3 m st).halted = true ∧
       RunRO initMem m st ∧ (runStage3 m st).uartTx = [UART_REJECTED_BYTE]) := by
  have h1 := step_addi hEnv (idx := 50) (by decide) hPc (rd := rMask) (by decide) (rs1 := rX0) (imm12 := 1#12) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1', hM1, hT1, hR1, hO1⟩ := h1
  have hMask1 : readReg3 s1 rMask = 1#64 := by rw [hR1]; change 0#64 + (1#12).signExtend 64 = 1#64; decide
  have h2 := step_sll hE1 (idx := 51) (by decide) hP1' (rd := rMask) (by decide) (rs1 := rMask) (rs2 := rV) (by decide +kernel)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2', hM2, hT2, hR2, hO2⟩ := h2
  have hMask2 : readReg3 s2 rMask = varMask v := by
    rw [hR2, hMask1, hO1 rV (by decide), hV, bv64_extract6_toNat hv]; rfl
  have h3 := step_and hE2 (idx := 52) (by decide) hP2' (rd := rTmp) (by decide) (rs1 := rP1) (rs2 := rMask) (by decide +kernel)
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
  generalize hs3 : stepStage3 s2 = s3 at h3
  obtain ⟨hE3, hP3', hM3, hT3, hR3, hO3⟩ := h3
  have hTmp3 : readReg3 s3 rTmp = c1.pos &&& varMask v := by
    rw [hR3, hO2 rP1 (by decide), hO1 rP1 (by decide), hP1, hMask2]
  have h4 := step_beq hE3 (idx := 53) (dst := 73) (by decide) (by decide) hP3' (rs1 := rTmp) (rs2 := rX0) (by decide +kernel)
  have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
  generalize hs4 : stepStage3 s3 = s4 at h4
  obtain ⟨hE4, hP4', hM4, hT4, hO4⟩ := h4
  have hRun4 : runStage3 4 st = s4 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]
  have hTx4 : s4.uartTx = [] := hT4.trans (hT3.trans (hT2.trans (hT1.trans hTx)))
  have hReg4 (r : BitVec 5) (hm : r ≠ rMask) (ht : r ≠ rTmp) : readReg3 s4 r = readReg3 st r :=
    (hO4 r).trans ((hO3 r ht).trans ((hO2 r hm).trans (hO1 r hm)))
  rw [hTmp3] at hP4'
  change s4.pc = if (c1.pos &&& varMask v == 0#64) then pcOf 73 else pcOf 54 at hP4'
  cases hp1 : (c1.pos &&& varMask v == 0#64)
  · rw [hp1] at hP4'; simp only [Bool.false_eq_true, ↓reduceIte] at hP4'
    have hMask4 : readReg3 s4 rMask = varMask v := (hO4 rMask).trans ((hO3 rMask (by decide)).trans hMask2)
    have h5 := step_and hE4 (idx := 54) (by decide) hP4' (rd := rTmp) (by decide) (rs1 := rN2) (rs2 := rMask) (by decide +kernel)
    have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by rw [hRun4]; exact h5.1.roMem)
    generalize hs5 : stepStage3 s4 = s5 at h5
    obtain ⟨hE5, hP5', hM5, hT5, hR5, hO5⟩ := h5
    have hTmp5 : readReg3 s5 rTmp = c2.neg &&& varMask v := by
      rw [hR5, hReg4 rN2 (by decide) (by decide), hN2, hMask4]
    have h6 := step_beq hE5 (idx := 55) (dst := 73) (by decide) (by decide) hP5' (rs1 := rTmp) (rs2 := rX0) (by decide +kernel)
    have hRO6 : RunRO initMem 6 st := RunRO.snoc hRO5 (by rw [runStage3_succ 4, hRun4, hs5]; exact h6.1.roMem)
    generalize hs6 : stepStage3 s5 = s6 at h6
    obtain ⟨hE6, hP6', hM6, hT6, hO6⟩ := h6
    have hRun6 : runStage3 6 st = s6 := by rw [runStage3_succ 5, runStage3_succ 4, hRun4, hs5, hs6]
    have hTx6 : s6.uartTx = [] := hT6.trans (hT5.trans hTx4)
    have hReg6 (r : BitVec 5) (hm : r ≠ rMask) (ht : r ≠ rTmp) : readReg3 s6 r = readReg3 st r :=
      (hO6 r).trans ((hO5 r ht).trans (hReg4 r hm ht))
    rw [hTmp5] at hP6'
    change s6.pc = if (c2.neg &&& varMask v == 0#64) then pcOf 73 else pcOf 56 at hP6'
    cases hp2 : (c2.neg &&& varMask v == 0#64)
    · rw [hp2] at hP6'; simp only [Bool.false_eq_true, ↓reduceIte] at hP6'
      left
      have hBoth : (((c1.pos &&& varMask v) != 0#64) && ((c2.neg &&& varMask v) != 0#64)) = true := by
        change (!(c1.pos &&& varMask v == 0#64) && !(c2.neg &&& varMask v == 0#64)) = true
        rw [hp1, hp2]; rfl
      refine ⟨hBoth, ?_⟩
      dsimp only; rw [hRun6]
      exact ⟨hE6, hP6', hM6.trans (hM5.trans (hM4.trans (hM3.trans (hM2.trans hM1)))), hTx6, hRO6,
        (hO6 rMask).trans ((hO5 rMask (by decide)).trans hMask4), hReg6⟩
    · rw [hp2] at hP6'; simp only [↓reduceIte] at hP6'
      right
      have hFail : (((c1.pos &&& varMask v) != 0#64) && ((c2.neg &&& varMask v) != 0#64)) = false := by
        change (!(c1.pos &&& varMask v == 0#64) && !(c2.neg &&& varMask v == 0#64)) = false
        rw [hp1, hp2]; rfl
      obtain ⟨hH, hU, hR⟩ := run_reject hE6 hP6' hTx6 ((hReg6 rUart (by decide) (by decide)).trans hUart)
      refine ⟨hFail, 9, by decide, ?_, ?_, ?_⟩
      · have h9 : runStage3 9 st = runStage3 3 s6 := by rw [← hRun6, ← runStage3_add 6 3]
        rw [h9]; exact hH
      · exact RunRO.trans hRO6 (by rw [hRun6]; exact hR)
      · have h9 : runStage3 9 st = runStage3 3 s6 := by rw [← hRun6, ← runStage3_add 6 3]
        rw [h9]; exact hU
  · rw [hp1] at hP4'; simp only [↓reduceIte] at hP4'
    right
    have hFail : (((c1.pos &&& varMask v) != 0#64) && ((c2.neg &&& varMask v) != 0#64)) = false := by
      change (!(c1.pos &&& varMask v == 0#64) && !(c2.neg &&& varMask v == 0#64)) = false
      rw [hp1]; rfl
    obtain ⟨hH, hU, hR⟩ := run_reject hE4 hP4' hTx4 ((hReg4 rUart (by decide) (by decide)).trans hUart)
    refine ⟨hFail, 7, by decide, ?_, ?_, ?_⟩
    · have h7 : runStage3 7 st = runStage3 3 s4 := by rw [← hRun4, ← runStage3_add 4 3]
      rw [h7]; exact hH
    · exact RunRO.trans hRO4 (by rw [hRun4]; exact hR)
    · have h7 : runStage3 7 st = runStage3 3 s4 := by rw [← hRun4, ← runStage3_add 4 3]
      rw [h7]; exact hU

private theorem run_compute_res {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    {c1 c2 : Clause64} {v : Nat}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 56)
    (hMask : readReg3 st rMask = varMask v)
    (hP1 : readReg3 st rP1 = c1.pos) (hN1 : readReg3 st rN1 = c1.neg)
    (hP2 : readReg3 st rP2 = c2.pos) (hN2 : readReg3 st rN2 = c2.neg) :
    let st' := runStage3 5 st
    let res := resolveClause64 c1 c2 v
    ExecEnv st' initMem ∧ st'.pc = pcOf 61 ∧ st'.mem = st.mem ∧ st'.uartTx = st.uartTx ∧
    RunRO initMem 5 st ∧ readReg3 st' rLastPos = res.pos ∧ readReg3 st' rLastNeg = res.neg ∧
    (∀ r : BitVec 5, r ≠ rMask → r ≠ rP1 → r ≠ rN2 → r ≠ rLastPos → r ≠ rLastNeg →
      readReg3 st' r = readReg3 st r) := by
  have h1 := step_xori hEnv (idx := 56) (by decide) hPc (rd := rMask) (by decide) (rs1 := rMask) (imm12 := 0xFFF#12) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1', hM1, hT1, hR1, hO1⟩ := h1
  have hMask1 : readReg3 s1 rMask = ~~~varMask v := by rw [hR1, hMask, bv64_xor_neg1]
  have h2 := step_and hE1 (idx := 57) (by decide) hP1' (rd := rP1) (by decide) (rs1 := rP1) (rs2 := rMask) (by decide +kernel)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2', hM2, hT2, hR2, hO2⟩ := h2
  have hP1_2 : readReg3 s2 rP1 = c1.pos &&& ~~~varMask v := by rw [hR2, hO1 rP1 (by decide), hP1, hMask1]
  have h3 := step_or hE2 (idx := 58) (by decide) hP2' (rd := rLastPos) (by decide) (rs1 := rP1) (rs2 := rP2) (by decide +kernel)
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
  generalize hs3 : stepStage3 s2 = s3 at h3
  obtain ⟨hE3, hP3', hM3, hT3, hR3, hO3⟩ := h3
  have hLP3 : readReg3 s3 rLastPos = (resolveClause64 c1 c2 v).pos := by
    rw [hR3, hP1_2, hO2 rP2 (by decide), hO1 rP2 (by decide), hP2]; rfl
  have h4 := step_and hE3 (idx := 59) (by decide) hP3' (rd := rN2) (by decide) (rs1 := rN2) (rs2 := rMask) (by decide +kernel)
  have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
  generalize hs4 : stepStage3 s3 = s4 at h4
  obtain ⟨hE4, hP4', hM4, hT4, hR4, hO4⟩ := h4
  have hN2_4 : readReg3 s4 rN2 = c2.neg &&& ~~~varMask v := by
    rw [hR4, hO3 rN2 (by decide), hO2 rN2 (by decide), hO1 rN2 (by decide), hN2,
        hO3 rMask (by decide), hO2 rMask (by decide), hMask1]
  have h5 := step_or hE4 (idx := 60) (by decide) hP4' (rd := rLastNeg) (by decide) (rs1 := rN1) (rs2 := rN2) (by decide +kernel)
  have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]; exact h5.1.roMem)
  generalize hs5 : stepStage3 s4 = s5 at h5
  obtain ⟨hE5, hP5', hM5, hT5, hR5, hO5⟩ := h5
  have hRun5 : runStage3 5 st = s5 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5]
  dsimp only; rw [hRun5]
  refine ⟨hE5, hP5', hM5.trans (hM4.trans (hM3.trans (hM2.trans hM1))),
    hT5.trans (hT4.trans (hT3.trans (hT2.trans hT1))), hRO5,
    (hO5 rLastPos (by decide)).trans ((hO4 rLastPos (by decide)).trans hLP3), ?_, ?_⟩
  · rw [hR5, hO4 rN1 (by decide), hO3 rN1 (by decide), hO2 rN1 (by decide), hO1 rN1 (by decide), hN1, hN2_4]; rfl
  · intro r h1 h2 h3 h4 h5
    exact (hO5 r h5).trans ((hO4 r h3).trans ((hO3 r h4).trans ((hO2 r h2).trans (hO1 r h1))))

private theorem run_store_advance {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    {res : Clause64} {k tblSz remLen : Nat}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 61)
    (hkLt : k < MAX_STEPS) (_hTblLt : tblSz + 1 < 2 ^ 64) (hRem1 : 1 ≤ remLen) (hRemLt : remLen < 2 ^ 64)
    (hLP : readReg3 st rLastPos = res.pos) (hLN : readReg3 st rLastNeg = res.neg)
    (hWP : readReg3 st rWorkPtr = WORK_BASE + BitVec.ofNat 64 (16 * k))
    (hPP : readReg3 st rProofPtr = PROOF_BASE + BitVec.ofNat 64 (24 * k))
    (hTot : readReg3 st rTotal = BitVec.ofNat 64 tblSz)
    (hRem : readReg3 st rRem = BitVec.ofNat 64 remLen) :
    let st' := runStage3 7 st
    ExecEnv st' initMem ∧ st'.pc = pcOf 25 ∧ st'.uartTx = st.uartTx ∧ RunRO initMem 7 st ∧
    st'.mem = writeU64 (writeU64 st.mem (WORK_BASE + BitVec.ofNat 64 (16 * k)) res.pos)
      (WORK_BASE + BitVec.ofNat 64 (16 * k) + 8#64) res.neg ∧
    readReg3 st' rWorkPtr = WORK_BASE + BitVec.ofNat 64 (16 * (k + 1)) ∧
    readReg3 st' rProofPtr = PROOF_BASE + BitVec.ofNat 64 (24 * (k + 1)) ∧
    readReg3 st' rTotal = BitVec.ofNat 64 (tblSz + 1) ∧
    readReg3 st' rRem = BitVec.ofNat 64 (remLen - 1) ∧
    (∀ r : BitVec 5, r ≠ rWorkPtr → r ≠ rProofPtr → r ≠ rTotal → r ≠ rRem →
      readReg3 st' r = readReg3 st r) := by
  have hWPNat : (WORK_BASE + BitVec.ofNat 64 (16 * k)).toNat = 0x80004000 + 16 * k := by
    simp only [WORK_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MAX_STEPS at *; omega
  have h1 := step_sd_work hEnv (idx := 61) (by decide) hPc (rs1 := rWorkPtr) (rs2 := rLastPos) (imm12 := 0#12)
    (by decide +kernel)
    (by rw [hWP, show (0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero, hWPNat]; omega)
    (by rw [hWP, show (0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero, hWPNat]; unfold MAX_STEPS at *; omega)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hO1⟩ := h1
  have hWP1 : readReg3 s1 rWorkPtr = WORK_BASE + BitVec.ofNat 64 (16 * k) := (hO1 rWorkPtr).trans hWP
  have h2 := step_sd_work hE1 (idx := 62) (by decide) hP1 (rs1 := rWorkPtr) (rs2 := rLastNeg) (imm12 := 8#12)
    (by decide +kernel)
    (by rw [hWP1, show (8#12).signExtend 64 = 8#64 from by decide]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hWPNat]; omega)
    (by rw [hWP1, show (8#12).signExtend 64 = 8#64 from by decide]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hWPNat]; unfold MAX_STEPS at *; omega)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, hM2, hT2, hO2⟩ := h2
  have h3 := step_addi hE2 (idx := 63) (by decide) hP2 (rd := rWorkPtr) (by decide) (rs1 := rWorkPtr) (imm12 := 16#12) (by decide +kernel)
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
  generalize hs3 : stepStage3 s2 = s3 at h3
  obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
  have h4 := step_addi hE3 (idx := 64) (by decide) hP3 (rd := rProofPtr) (by decide) (rs1 := rProofPtr) (imm12 := 24#12) (by decide +kernel)
  have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
  generalize hs4 : stepStage3 s3 = s4 at h4
  obtain ⟨hE4, hP4, hM4, hT4, hR4, hO4⟩ := h4
  have h5 := step_addi hE4 (idx := 65) (by decide) hP4 (rd := rTotal) (by decide) (rs1 := rTotal) (imm12 := 1#12) (by decide +kernel)
  have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]; exact h5.1.roMem)
  generalize hs5 : stepStage3 s4 = s5 at h5
  obtain ⟨hE5, hP5, hM5, hT5, hR5, hO5⟩ := h5
  have h6 := step_addi hE5 (idx := 66) (by decide) hP5 (rd := rRem) (by decide) (rs1 := rRem) (imm12 := 0xFFF#12) (by decide +kernel)
  have hRO6 : RunRO initMem 6 st := RunRO.snoc hRO5 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5]; exact h6.1.roMem)
  generalize hs6 : stepStage3 s5 = s6 at h6
  obtain ⟨hE6, hP6, hM6, hT6, hR6, hO6⟩ := h6
  have h7 := step_jal_x0 hE6 (idx := 67) (dst := 25) (by decide) (by decide) hP6 (by decide +kernel)
  have hRO7 : RunRO initMem 7 st := RunRO.snoc hRO6 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ,
        runStage3, hs1, hs2, hs3, hs4, hs5, hs6]; exact h7.1.roMem)
  generalize hs7 : stepStage3 s6 = s7 at h7
  obtain ⟨hE7, hP7, hM7, hT7, hO7⟩ := h7
  have hRun7 : runStage3 7 st = s7 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ,
        runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  dsimp only; rw [hRun7]
  refine ⟨hE7, hP7, hT7.trans (hT6.trans (hT5.trans (hT4.trans (hT3.trans (hT2.trans hT1))))), hRO7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM7, hM6, hM5, hM4, hM3, hM2, hM1, hWP1, hWP, hO1 rLastNeg, hLN, hLP,
        show (0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero,
        show (8#12).signExtend 64 = 8#64 from by decide]
  · rw [hO7 rWorkPtr, hO6 rWorkPtr (by decide), hO5 rWorkPtr (by decide), hO4 rWorkPtr (by decide),
        hR3, hO2 rWorkPtr, hWP1, show (16#12).signExtend 64 = 16#64 from by decide]
    apply BitVec.eq_of_toNat_eq; simp only [WORK_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MAX_STEPS at *; omega
  · rw [hO7 rProofPtr, hO6 rProofPtr (by decide), hO5 rProofPtr (by decide), hR4,
        hO3 rProofPtr (by decide), hO2 rProofPtr, hO1 rProofPtr, hPP, show (24#12).signExtend 64 = 24#64 from by decide]
    apply BitVec.eq_of_toNat_eq; simp only [PROOF_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold MAX_STEPS at *; omega
  · rw [hO7 rTotal, hO6 rTotal (by decide), hR5, hO4 rTotal (by decide), hO3 rTotal (by decide),
        hO2 rTotal, hO1 rTotal, hTot, show (1#12).signExtend 64 = 1#64 from by decide]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [hO7 rRem, hR6, hO5 rRem (by decide), hO4 rRem (by decide), hO3 rRem (by decide),
        hO2 rRem, hO1 rRem, hRem]
    exact bv64_add_neg1 hRem1 hRemLt
  · intro r h1 h2 h3 h4
    exact (hO7 r).trans ((hO6 r h4).trans ((hO5 r h3).trans ((hO4 r h2).trans ((hO3 r h1).trans ((hO2 r).trans (hO1 r))))))

private theorem writeClause64_work_old (mem : BitVec 64 → BitVec 8) (c : Clause64)
    {k m : Nat} (hk : k < MAX_STEPS) (hmk : m < k) :
    readClause64
      (writeU64 (writeU64 mem (WORK_BASE + BitVec.ofNat 64 (16 * k)) c.pos)
        (WORK_BASE + BitVec.ofNat 64 (16 * k) + 8#64) c.neg)
      (WORK_BASE + BitVec.ofNat 64 (16 * m)) =
    readClause64 mem (WORK_BASE + BitVec.ofNat 64 (16 * m)) := by
  have hk1024 : k < 1024 := hk
  let ak := WORK_BASE + BitVec.ofNat 64 (16 * k)
  let am := WORK_BASE + BitVec.ofNat 64 (16 * m)
  have hak : ak.toNat = 0x80004000 + 16 * k := by
    rw [toNat_add_ofNat_of_lt (by rw [show WORK_BASE.toNat = 0x80004000 from rfl]; omega),
        show WORK_BASE.toNat = 0x80004000 from rfl]
  have hak8 : (ak + 8#64).toNat = 0x80004000 + 16 * k + 8 := by
    rw [BitVec.toNat_add, hak, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ham : am.toNat = 0x80004000 + 16 * m := by
    rw [toNat_add_ofNat_of_lt (by rw [show WORK_BASE.toNat = 0x80004000 from rfl]; omega),
        show WORK_BASE.toNat = 0x80004000 from rfl]
  have ham8 : (am + 8#64).toNat = 0x80004000 + 16 * m + 8 := by
    rw [BitVec.toNat_add, ham, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h1 := readU64_writeU64_disjoint (writeU64 mem ak c.pos) (ak + 8#64) am c.neg
    (by rw [hak8]; omega) (by rw [ham]; omega) (Or.inr (by rw [hak8, ham]; omega))
  have h2 := readU64_writeU64_disjoint mem ak am c.pos
    (by rw [hak]; omega) (by rw [ham]; omega) (Or.inr (by rw [hak, ham]; omega))
  have h3 := readU64_writeU64_disjoint (writeU64 mem ak c.pos) (ak + 8#64) (am + 8#64) c.neg
    (by rw [hak8]; omega) (by rw [ham8]; omega) (Or.inr (by rw [hak8, ham8]; omega))
  have h4 := readU64_writeU64_disjoint mem ak (am + 8#64) c.pos
    (by rw [hak]; omega) (by rw [ham8]; omega) (Or.inr (by rw [hak, ham8]; omega))
  unfold readClause64
  rw [h1.trans h2, h3.trans h4]

private theorem writeClause64_work_new (mem : BitVec 64 → BitVec 8) (c : Clause64)
    {k : Nat} (hk : k < MAX_STEPS) :
    readClause64
      (writeU64 (writeU64 mem (WORK_BASE + BitVec.ofNat 64 (16 * k)) c.pos)
        (WORK_BASE + BitVec.ofNat 64 (16 * k) + 8#64) c.neg)
      (WORK_BASE + BitVec.ofNat 64 (16 * k)) = c := by
  have hk1024 : k < 1024 := hk
  let ak := WORK_BASE + BitVec.ofNat 64 (16 * k)
  have hak : ak.toNat = 0x80004000 + 16 * k := by
    rw [toNat_add_ofNat_of_lt (by rw [show WORK_BASE.toNat = 0x80004000 from rfl]; omega),
        show WORK_BASE.toNat = 0x80004000 from rfl]
  have hak8 : (ak + 8#64).toNat = 0x80004000 + 16 * k + 8 := by
    rw [BitVec.toNat_add, hak, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h1 := readU64_writeU64_disjoint (writeU64 mem ak c.pos) (ak + 8#64) ak c.neg
    (by rw [hak8]; omega) (by rw [hak]; omega) (Or.inr (by rw [hak8, hak]; omega))
  have h2 := readU64_writeU64_same mem ak c.pos
  have h3 := readU64_writeU64_same (writeU64 mem ak c.pos) (ak + 8#64) c.neg
  unfold readClause64
  rw [h1.trans h2, h3]

private theorem checkResolution64_nil (table : Array Clause64) (hPos : 0 < table.size) :
    checkResolution64 table [] = (table[table.size - 1]'(Nat.sub_lt hPos Nat.zero_lt_one)).isEmpty := by
  unfold checkResolution64 runResolution64
  dsimp only
  simp only [hPos, ↓reduceDIte]

private theorem checkResolution64_cons_ok (table : Array Clause64) (s : ResStep64) (rest : List ResStep64)
    (hv : s.v < 64) (hi : s.i < table.size) (hj : s.j < table.size)
    (hp : (((table[s.i].pos &&& varMask s.v) != 0#64) && ((table[s.j].neg &&& varMask s.v) != 0#64)) = true) :
    checkResolution64 table (s :: rest) =
      checkResolution64 (table.push (resolveClause64 table[s.i] table[s.j] s.v)) rest := by
  have hStep : stepResolution64 table s = some (table.push (resolveClause64 table[s.i] table[s.j] s.v)) := by
    unfold stepResolution64; simp only [hv, hi, hj, ↓reduceDIte, hp, ↓reduceIte]
  have hRun : runResolution64 table (s :: rest) =
      runResolution64 (table.push (resolveClause64 table[s.i] table[s.j] s.v)) rest := by
    change (match stepResolution64 table s with | none => none | some t' => runResolution64 t' rest) = _
    rw [hStep]
  unfold checkResolution64
  rw [hRun]

private theorem checkResolution64_cons_none (table : Array Clause64) (s : ResStep64) (rest : List ResStep64)
    (hNone : stepResolution64 table s = none) :
    checkResolution64 table (s :: rest) = false := by
  have hRun : runResolution64 table (s :: rest) = none := by
    change (match stepResolution64 table s with | none => none | some t' => runResolution64 t' rest) = none
    rw [hNone]
  unfold checkResolution64
  rw [hRun]

private structure LoopInv (st : Stage3State) (initMem : BitVec 64 → BitVec 8)
    (formula table : Array Clause64) (k : Nat) (remSteps : List ResStep64) : Prop where
  env        : ExecEnv st initMem
  pc         : st.pc = pcOf 25
  uart       : st.uartTx = []
  hFormPos   : 1 ≤ formula.size
  hFormMax   : formula.size ≤ MAX_FORMULA_CLAUSES
  hNumCMem   : (readU64 initMem NUM_CLAUSES_ADDR).toNat = formula.size
  hFormEq    : formula = decodeFormula64FromMem initMem
  hStepsMax  : k + remSteps.length ≤ MAX_STEPS
  hRemSteps  : ∀ (m : Nat) (hm : m < remSteps.length),
                 readResStep64 initMem (PROOF_BASE + BitVec.ofNat 64 (24 * (k + m))) = remSteps[m]
  hTblSz     : table.size = formula.size + k
  hTblForm   : ∀ (j : Nat) (hj : j < formula.size), table[j]'(by omega) = formula[j]
  hTblWork   : ∀ (m : Nat) (hm : m < k),
                 readClause64 st.mem (WORK_BASE + BitVec.ofNat 64 (16 * m)) =
                   table[formula.size + m]'(by omega)
  rFormBase  : readReg3 st rFormBase = FORMULA_BASE
  rWorkBase  : readReg3 st rWorkBase = WORK_BASE
  rUart      : readReg3 st rUart = UART_TX_ADDR
  rLimit64   : readReg3 st rLimit64 = 64#64
  rNumC      : readReg3 st rNumC = BitVec.ofNat 64 formula.size
  rTotal     : readReg3 st rTotal = BitVec.ofNat 64 table.size
  rRem       : readReg3 st rRem = BitVec.ofNat 64 remSteps.length
  rWorkPtr   : readReg3 st rWorkPtr = WORK_BASE + BitVec.ofNat 64 (16 * k)
  rProofPtr  : readReg3 st rProofPtr = PROOF_BASE + BitVec.ofNat 64 (24 * k)
  rLastPos   : readReg3 st rLastPos = (table[table.size - 1]'(by omega)).pos
  rLastNeg   : readReg3 st rLastNeg = (table[table.size - 1]'(by omega)).neg

private theorem run_loop :
    ∀ (remSteps : List ResStep64) (st : Stage3State) (initMem : BitVec 64 → BitVec 8)
      (formula table : Array Clause64) (k : Nat),
      LoopInv st initMem formula table k remSteps →
      ∃ m : Nat, m ≤ 39 * remSteps.length + 6 ∧
        (runStage3 m st).halted = true ∧
        RunRO initMem m st ∧
        (runStage3 m st).uartTx =
          (if checkResolution64 table remSteps then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE])
  | [], st, initMem, formula, table, k, hInv => by
    have h1 := step_beq hInv.env (idx := 25) (dst := 68) (by decide) (by decide) hInv.pc (rs1 := rRem) (rs2 := rX0) (by decide +kernel)
    have hRO1 : RunRO initMem 1 st := RunRO.step hInv.env.roMem h1.1.roMem
    generalize hs1 : stepStage3 st = s1 at h1
    obtain ⟨hE1, hP1, _, hT1, hO1⟩ := h1
    have hZero : (readReg3 st rRem == readReg3 st rX0) = true := by rw [hInv.rRem]; rfl
    rw [hZero] at hP1; simp only [↓reduceIte] at hP1
    have hPos : 0 < table.size := by have := hInv.hFormPos; have := hInv.hTblSz; omega
    let lastC := table[table.size - 1]'(Nat.sub_lt hPos Nat.zero_lt_one)
    obtain ⟨hH, hU, hR⟩ := run_check_empty hE1 hP1 (hT1.trans hInv.uart)
      ((hO1 rUart).trans hInv.rUart) lastC
      ((hO1 rLastPos).trans hInv.rLastPos) ((hO1 rLastNeg).trans hInv.rLastNeg)
    have hCheck : checkResolution64 table [] = lastC.isEmpty := checkResolution64_nil table hPos
    have hRun1 : runStage3 1 st = s1 := by rw [runStage3_succ, runStage3, hs1]
    have hRun6 : runStage3 6 st = runStage3 5 s1 := by rw [← hRun1, ← runStage3_add 1 5]
    refine ⟨6, by decide, ?_, ?_, ?_⟩
    · rw [hRun6]; exact hH
    · exact RunRO.trans hRO1 (by rw [hRun1]; exact hR)
    · rw [hRun6, hCheck]; exact hU
  | s :: rest, st, initMem, formula, table, k, hInv => by
    have hkLt : k < MAX_STEPS := by have := hInv.hStepsMax; simp only [List.length_cons] at this; omega
    have hLenLt : (s :: rest).length < 2 ^ 64 := by
      have := hInv.hStepsMax; unfold MAX_STEPS at *; omega
    have hTblLt64 : table.size + 1 < 2 ^ 64 := by
      have := hInv.hTblSz; have := hInv.hFormMax; unfold MAX_FORMULA_CLAUSES MAX_STEPS at *; omega
    -- 25..28: load step (i, j, v)
    have hStep0 : readResStep64 initMem (PROOF_BASE + BitVec.ofNat 64 (24 * k)) = s := by
      have h := hInv.hRemSteps 0 (by simp)
      rw [Nat.add_zero] at h
      exact h
    have hLoad := run_load_step hInv.env hInv.pc hkLt (by simp) hLenLt hInv.rRem hInv.rProofPtr hStep0
    generalize hs4 : runStage3 4 st = s4 at hLoad
    obtain ⟨hE4, hP4, hM4, hT4, hRO4, hI4, hJ4, hV4, hO4⟩ := hLoad
    have hTx4 : s4.uartTx = [] := hT4.trans hInv.uart
    have hUart4 : readReg3 s4 rUart = UART_TX_ADDR := (hO4 rUart (by decide) (by decide) (by decide)).trans hInv.rUart
    have hLim4 : readReg3 s4 rLimit64 = 64#64 := (hO4 rLimit64 (by decide) (by decide) (by decide)).trans hInv.rLimit64
    have hTot4 : readReg3 s4 rTotal = BitVec.ofNat 64 table.size := (hO4 rTotal (by decide) (by decide) (by decide)).trans hInv.rTotal
    -- 29: bgeu rV, rLimit64 -> 73
    have h5 := step_bgeu hE4 (idx := 29) (dst := 73) (by decide) (by decide) hP4 (rs1 := rV) (rs2 := rLimit64) (by decide +kernel)
    have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by rw [hs4]; exact h5.1.roMem)
    generalize hs5 : stepStage3 s4 = s5 at h5
    obtain ⟨hE5, hP5, hM5, hT5, hO5⟩ := h5
    have hRun5 : runStage3 5 st = s5 := by rw [runStage3_succ 4, hs4, hs5]
    have hCondV : (!BitVec.ult (readReg3 s4 rV) (readReg3 s4 rLimit64)) = !decide (s.v < 64) := by
      rw [bv64_ult_iff, hV4, hLim4]; rfl
    rw [hCondV] at hP5
    by_cases hv : s.v < 64
    · simp only [hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP5
      -- 30: bgeu rI, rTotal -> 73
      have h6 := step_bgeu hE5 (idx := 30) (dst := 73) (by decide) (by decide) hP5 (rs1 := rI) (rs2 := rTotal) (by decide +kernel)
      have hRO6 : RunRO initMem 6 st := RunRO.snoc hRO5 (by rw [hRun5]; exact h6.1.roMem)
      generalize hs6 : stepStage3 s5 = s6 at h6
      obtain ⟨hE6, hP6, hM6, hT6, hO6⟩ := h6
      have hRun6 : runStage3 6 st = s6 := by rw [runStage3_succ 5, hRun5, hs6]
      have hCondI : (!BitVec.ult (readReg3 s5 rI) (readReg3 s5 rTotal)) = !decide (s.i < table.size) := by
        rw [bv64_ult_iff, hO5 rI, hO5 rTotal, hI4, hTot4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hCondI] at hP6
      by_cases hi : s.i < table.size
      · simp only [hi, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP6
        -- 31: bgeu rJ, rTotal -> 73
        have h7 := step_bgeu hE6 (idx := 31) (dst := 73) (by decide) (by decide) hP6 (rs1 := rJ) (rs2 := rTotal) (by decide +kernel)
        have hRO7 : RunRO initMem 7 st := RunRO.snoc hRO6 (by rw [hRun6]; exact h7.1.roMem)
        generalize hs7 : stepStage3 s6 = s7 at h7
        obtain ⟨hE7, hP7, hM7, hT7, hO7⟩ := h7
        have hRun7 : runStage3 7 st = s7 := by rw [runStage3_succ 6, hRun6, hs7]
        have hCondJ : (!BitVec.ult (readReg3 s6 rJ) (readReg3 s6 rTotal)) = !decide (s.j < table.size) := by
          rw [bv64_ult_iff, hO6 rJ, hO6 rTotal, hO5 rJ, hO5 rTotal, hJ4, hTot4,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hCondJ] at hP7
        have hMem7 : s7.mem = st.mem := hM7.trans (hM6.trans (hM5.trans hM4))
        have hTx7 : s7.uartTx = [] := hT7.trans (hT6.trans (hT5.trans hTx4))
        have hReg7 (r : BitVec 5) (h1 : r ≠ rI) (h2 : r ≠ rJ) (h3 : r ≠ rV) :
            readReg3 s7 r = readReg3 st r :=
          (hO7 r).trans ((hO6 r).trans ((hO5 r).trans (hO4 r h1 h2 h3)))
        by_cases hj : s.j < table.size
        · simp only [hj, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hP7
          have hI7 : readReg3 s7 rI = BitVec.ofNat 64 s.i := by
            apply BitVec.eq_of_toNat_eq
            rw [hO7 rI, hO6 rI, hO5 rI, hI4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hJ7 : readReg3 s7 rJ = BitVec.ofNat 64 s.j := by
            apply BitVec.eq_of_toNat_eq
            rw [hO7 rJ, hO6 rJ, hO5 rJ, hJ4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hV7 : readReg3 s7 rV = BitVec.ofNat 64 s.v := by
            apply BitVec.eq_of_toNat_eq
            rw [hO7 rV, hO6 rV, hO5 rV, hV4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          -- 32..40: load c1
          obtain ⟨n1, hn1, hC1⟩ :=
            run_load_c1 hE7 hP7 hInv.hFormMax hInv.hFormEq hInv.hNumCMem
              (by omega) hInv.hTblSz hi hInv.hTblForm (by rw [hMem7]; exact hInv.hTblWork)
              ((hReg7 rFormBase (by decide) (by decide) (by decide)).trans hInv.rFormBase)
              ((hReg7 rWorkBase (by decide) (by decide) (by decide)).trans hInv.rWorkBase)
              ((hReg7 rNumC (by decide) (by decide) (by decide)).trans hInv.rNumC) hI7
          have hRO8 : RunRO initMem (7 + n1) st := RunRO.trans hRO7 (by rw [hRun7]; exact hC1.2.2.2.2.1)
          generalize hs8 : runStage3 n1 s7 = s8 at hC1
          obtain ⟨hE8, hP8, hM8, hT8, _, hP1_8, hN1_8, hO8⟩ := hC1
          have hRun8 : runStage3 (7 + n1) st = s8 := by rw [runStage3_add 7 n1, hRun7, hs8]
          -- 41..49: load c2
          obtain ⟨n2, hn2, hC2⟩ :=
            run_load_c2 hE8 hP8 hInv.hFormMax hInv.hFormEq hInv.hNumCMem
              (by omega) hInv.hTblSz hj hInv.hTblForm (by rw [hM8, hMem7]; exact hInv.hTblWork)
              ((hO8 rFormBase (by decide) (by decide) (by decide) (by decide)).trans
                ((hReg7 rFormBase (by decide) (by decide) (by decide)).trans hInv.rFormBase))
              ((hO8 rWorkBase (by decide) (by decide) (by decide) (by decide)).trans
                ((hReg7 rWorkBase (by decide) (by decide) (by decide)).trans hInv.rWorkBase))
              ((hO8 rNumC (by decide) (by decide) (by decide) (by decide)).trans
                ((hReg7 rNumC (by decide) (by decide) (by decide)).trans hInv.rNumC))
              ((hO8 rJ (by decide) (by decide) (by decide) (by decide)).trans hJ7)
          have hRO9 : RunRO initMem (7 + n1 + n2) st := RunRO.trans hRO8 (by rw [hRun8]; exact hC2.2.2.2.2.1)
          generalize hs9 : runStage3 n2 s8 = s9 at hC2
          obtain ⟨hE9, hP9, hM9, hT9, _, hP2_9, hN2_9, hO9⟩ := hC2
          have hRun9 : runStage3 (7 + n1 + n2) st = s9 := by rw [runStage3_add (7 + n1) n2, hRun8, hs9]
          have hMem9 : s9.mem = st.mem := hM9.trans (hM8.trans hMem7)
          have hTx9 : s9.uartTx = [] := hT9.trans (hT8.trans hTx7)
          have hP1_9 : readReg3 s9 rP1 = table[s.i].pos :=
            (hO9 rP1 (by decide) (by decide) (by decide) (by decide)).trans hP1_8
          have hN1_9 : readReg3 s9 rN1 = table[s.i].neg :=
            (hO9 rN1 (by decide) (by decide) (by decide) (by decide)).trans hN1_8
          have hV9 : readReg3 s9 rV = BitVec.ofNat 64 s.v :=
            (hO9 rV (by decide) (by decide) (by decide) (by decide)).trans
              ((hO8 rV (by decide) (by decide) (by decide) (by decide)).trans hV7)
          have hReg9 (r : BitVec 5)
              (h1 : r ≠ rI) (h2 : r ≠ rJ) (h3 : r ≠ rV) (h4 : r ≠ rTmp) (h5 : r ≠ rPtr)
              (h6 : r ≠ rP1) (h7 : r ≠ rN1) (h8 : r ≠ rP2) (h9 : r ≠ rN2) :
              readReg3 s9 r = readReg3 st r :=
            (hO9 r h4 h5 h8 h9).trans ((hO8 r h4 h5 h6 h7).trans (hReg7 r h1 h2 h3))
          -- 50..55: check pivots
          rcases run_check_pivots hE9 hP9 hTx9 hv hV9 hP1_9 hN2_9
              ((hReg9 rUart (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)).trans hInv.rUart) with
            ⟨hPivOk, hPiv⟩ | ⟨hPivFail, mF, hmF, hHF, hROF, hUF⟩
          · have hRO15 : RunRO initMem (7 + n1 + n2 + 6) st := RunRO.trans hRO9 (by rw [hRun9]; exact hPiv.2.2.2.2.1)
            generalize hs15 : runStage3 6 s9 = s15 at hPiv
            obtain ⟨hE15, hP15, hM15, hT15, _, hMask15, hO15⟩ := hPiv
            have hRun15 : runStage3 (7 + n1 + n2 + 6) st = s15 := by rw [runStage3_add (7 + n1 + n2) 6, hRun9, hs15]
            -- 56..60: compute resolvent
            have hComp := run_compute_res hE15 hP15 hMask15
              ((hO15 rP1 (by decide) (by decide)).trans hP1_9)
              ((hO15 rN1 (by decide) (by decide)).trans hN1_9)
              ((hO15 rP2 (by decide) (by decide)).trans hP2_9)
              ((hO15 rN2 (by decide) (by decide)).trans hN2_9)
            have hRO20 : RunRO initMem (7 + n1 + n2 + 6 + 5) st := RunRO.trans hRO15 (by rw [hRun15]; exact hComp.2.2.2.2.1)
            generalize hs20 : runStage3 5 s15 = s20 at hComp
            obtain ⟨hE20, hP20, hM20, hT20, _, hLP20, hLN20, hO20⟩ := hComp
            have hRun20 : runStage3 (7 + n1 + n2 + 6 + 5) st = s20 := by rw [runStage3_add (7 + n1 + n2 + 6) 5, hRun15, hs20]
            have hReg20 (r : BitVec 5) (h1 : r ≠ rI) (h2 : r ≠ rJ) (h3 : r ≠ rV) (h4 : r ≠ rTmp)
                (h5 : r ≠ rPtr) (h6 : r ≠ rP1) (h7 : r ≠ rN1) (h8 : r ≠ rP2) (h9 : r ≠ rN2)
                (h10 : r ≠ rMask) (h11 : r ≠ rLastPos) (h12 : r ≠ rLastNeg) :
                readReg3 s20 r = readReg3 st r :=
              (hO20 r h10 h6 h9 h11 h12).trans ((hO15 r h10 h4).trans (hReg9 r h1 h2 h3 h4 h5 h6 h7 h8 h9))
            -- 61..67: store to WORK_BASE and advance counters
            let res := resolveClause64 table[s.i] table[s.j] s.v
            have hStAdv := run_store_advance hE20 hP20 hkLt hTblLt64 (by simp) hLenLt hLP20 hLN20
              ((hReg20 rWorkPtr (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rWorkPtr)
              ((hReg20 rProofPtr (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rProofPtr)
              ((hReg20 rTotal (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rTotal)
              ((hReg20 rRem (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rRem)
            have hRO27 : RunRO initMem (7 + n1 + n2 + 6 + 5 + 7) st := RunRO.trans hRO20 (by rw [hRun20]; exact hStAdv.2.2.2.1)
            generalize hs27 : runStage3 7 s20 = s27 at hStAdv
            obtain ⟨hE27, hP27, hT27, _, hM27, hWP27, hPP27, hTot27, hRem27, hO27⟩ := hStAdv
            have hRun27 : runStage3 (7 + n1 + n2 + 6 + 5 + 7) st = s27 := by
              rw [runStage3_add (7 + n1 + n2 + 6 + 5) 7, hRun20, hs27]
            have hMem20 : s20.mem = st.mem := hM20.trans (hM15.trans hMem9)
            rw [hMem20] at hM27
            have hInv' : LoopInv s27 initMem formula (table.push res) (k + 1) rest := {
              env := hE27
              pc := hP27
              uart := hT27.trans (hT20.trans hT15)
              hFormPos := hInv.hFormPos
              hFormMax := hInv.hFormMax
              hNumCMem := hInv.hNumCMem
              hFormEq := hInv.hFormEq
              hStepsMax := by have := hInv.hStepsMax; simp only [List.length_cons] at this; omega
              hRemSteps := fun m hm => by
                have h := hInv.hRemSteps (m + 1) (by simp only [List.length_cons]; omega)
                rw [show k + (m + 1) = (k + 1) + m by omega] at h; exact h
              hTblSz := by rw [Array.size_push, hInv.hTblSz]; omega
              hTblForm := fun j hj => by
                rw [Array.getElem_push_lt (by have := hInv.hTblSz; omega)]; exact hInv.hTblForm j hj
              hTblWork := fun m hm => by
                rw [hM27]
                by_cases hmk : m < k
                · rw [Array.getElem_push_lt (by have := hInv.hTblSz; omega),
                      writeClause64_work_old st.mem res hkLt hmk]
                  exact hInv.hTblWork m hmk
                · have heq : m = k := by omega
                  subst heq
                  have hPushEq : (table.push res)[formula.size + m]'(by rw [Array.size_push, hInv.hTblSz]; omega) = res := by
                    have hsz : formula.size + m = table.size := hInv.hTblSz.symm
                    simp only [hsz, Array.getElem_push_eq]
                  rw [hPushEq]
                  exact writeClause64_work_new st.mem res hkLt
              rFormBase := (hO27 rFormBase (by decide) (by decide) (by decide) (by decide)).trans
                ((hReg20 rFormBase (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rFormBase)
              rWorkBase := (hO27 rWorkBase (by decide) (by decide) (by decide) (by decide)).trans
                ((hReg20 rWorkBase (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rWorkBase)
              rUart := (hO27 rUart (by decide) (by decide) (by decide) (by decide)).trans
                ((hReg20 rUart (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rUart)
              rLimit64 := (hO27 rLimit64 (by decide) (by decide) (by decide) (by decide)).trans
                ((hReg20 rLimit64 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rLimit64)
              rNumC := (hO27 rNumC (by decide) (by decide) (by decide) (by decide)).trans
                ((hReg20 rNumC (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hInv.rNumC)
              rTotal := by rw [Array.size_push]; exact hTot27
              rRem := by simpa only [List.length_cons, Nat.add_sub_cancel] using hRem27
              rWorkPtr := hWP27
              rProofPtr := hPP27
              rLastPos := by
                have hSzSub : (table.push res).size - 1 = table.size := by rw [Array.size_push]; omega
                rw [hO27 rLastPos (by decide) (by decide) (by decide) (by decide), hLP20]
                simp only [hSzSub, Array.getElem_push_eq]; rfl
              rLastNeg := by
                have hSzSub : (table.push res).size - 1 = table.size := by rw [Array.size_push]; omega
                rw [hO27 rLastNeg (by decide) (by decide) (by decide) (by decide), hLN20]
                simp only [hSzSub, Array.getElem_push_eq]; rfl
            }
            obtain ⟨mRest, hmRest, hHRest, hRORest, hURest⟩ :=
              run_loop rest s27 initMem formula (table.push res) (k + 1) hInv'
            have hCheckEq : checkResolution64 table (s :: rest) = checkResolution64 (table.push res) rest :=
              checkResolution64_cons_ok table s rest hv hi hj hPivOk
            refine ⟨(7 + n1 + n2 + 6 + 5 + 7) + mRest, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
            · rw [runStage3_add, hRun27]; exact hHRest
            · exact RunRO.trans hRO27 (by rw [hRun27]; exact hRORest)
            · rw [runStage3_add, hRun27, hCheckEq]; exact hURest
          · have hCheckF : checkResolution64 table (s :: rest) = false :=
              checkResolution64_cons_none table s rest (by unfold stepResolution64; simp only [hv, hi, hj, ↓reduceDIte, hPivFail, Bool.false_eq_true, ↓reduceIte])
            refine ⟨(7 + n1 + n2) + mF, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
            · rw [runStage3_add, hRun9]; exact hHF
            · exact RunRO.trans hRO9 (by rw [hRun9]; exact hROF)
            · rw [runStage3_add, hRun9, hCheckF]; exact hUF
        · -- j >= table.size -> REJECT (73)
          simp only [hj, decide_false, Bool.not_false, ↓reduceIte] at hP7
          obtain ⟨hH, hU, hR⟩ := run_reject hE7 hP7 hTx7 ((hReg7 rUart (by decide) (by decide) (by decide)).trans hInv.rUart)
          have hCheckF : checkResolution64 table (s :: rest) = false :=
            checkResolution64_cons_none table s rest (by unfold stepResolution64; simp only [hv, hi, hj, ↓reduceDIte])
          refine ⟨7 + 3, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
          · rw [runStage3_add 7 3, hRun7]; exact hH
          · exact RunRO.trans hRO7 (by rw [hRun7]; exact hR)
          · rw [runStage3_add 7 3, hRun7, hCheckF]; exact hU
      · -- i >= table.size -> REJECT (73)
        simp only [hi, decide_false, Bool.not_false, ↓reduceIte] at hP6
        obtain ⟨hH, hU, hR⟩ := run_reject hE6 hP6 (hT6.trans (hT5.trans hTx4))
          ((hO6 rUart).trans ((hO5 rUart).trans hUart4))
        have hCheckF : checkResolution64 table (s :: rest) = false :=
          checkResolution64_cons_none table s rest (by unfold stepResolution64; simp only [hv, hi, ↓reduceDIte])
        refine ⟨6 + 3, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
        · rw [runStage3_add 6 3, hRun6]; exact hH
        · exact RunRO.trans hRO6 (by rw [hRun6]; exact hR)
        · rw [runStage3_add 6 3, hRun6, hCheckF]; exact hU
    · -- v >= 64 -> REJECT (73)
      simp only [hv, decide_false, Bool.not_false, ↓reduceIte] at hP5
      obtain ⟨hH, hU, hR⟩ := run_reject hE5 hP5 (hT5.trans hTx4) ((hO5 rUart).trans hUart4)
      have hCheckF : checkResolution64 table (s :: rest) = false :=
        checkResolution64_cons_none table s rest (by unfold stepResolution64; simp only [hv, ↓reduceDIte])
      refine ⟨5 + 3, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · rw [runStage3_add 5 3, hRun5]; exact hH
      · exact RunRO.trans hRO5 (by rw [hRun5]; exact hR)
      · rw [runStage3_add 5 3, hRun5, hCheckF]; exact hU

/-! ### Part 4.8: Prologue Execution & Unified `Core64` Hardware Specification (Private) -/

private theorem run_prologue_00_06 {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 0) :
    let st' := runStage3 7 st
    ExecEnv st' initMem ∧
    st'.pc = pcOf 7 ∧
    st'.mem = st.mem ∧
    st'.uartTx = st.uartTx ∧
    RunRO initMem 7 st ∧
    readReg3 st' rTmp = 0x80000000#64 ∧
    readReg3 st' rPtr = HEADER_BASE ∧
    readReg3 st' rFormBase = FORMULA_BASE ∧
    readReg3 st' rWorkBase = WORK_BASE := by
  have h1 := step_auipc hEnv (idx := 0) (by decide) hPc (rd := rTmp) (by decide) (imm20 := 0#20) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hR1, hO1⟩ := h1
  have hTmp1 : readReg3 s1 rTmp = 0x80000000#64 := by rw [hR1]; decide
  have h2 := step_lui hE1 (idx := 1) (by decide) hP1 (rd := rPtr) (by decide) (imm20 := 1#20) (by decide +kernel)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
  have hTmp2 : readReg3 s2 rTmp = 0x80000000#64 := (hO2 rTmp (by decide)).trans hTmp1
  have hPtr2 : readReg3 s2 rPtr = 0x00001000#64 := by rw [hR2]; decide
  have h3 := step_add hE2 (idx := 2) (by decide) hP2 (rd := rPtr) (by decide) (rs1 := rTmp) (rs2 := rPtr) (by decide +kernel)
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
  generalize hs3 : stepStage3 s2 = s3 at h3
  obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
  have hTmp3 : readReg3 s3 rTmp = 0x80000000#64 := (hO3 rTmp (by decide)).trans hTmp2
  have hPtr3 : readReg3 s3 rPtr = HEADER_BASE := by rw [hR3, hTmp2, hPtr2]; decide
  have h4 := step_lui hE3 (idx := 3) (by decide) hP3 (rd := rFormBase) (by decide) (imm20 := 2#20) (by decide +kernel)
  have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
  generalize hs4 : stepStage3 s3 = s4 at h4
  obtain ⟨hE4, hP4, hM4, hT4, hR4, hO4⟩ := h4
  have hTmp4 : readReg3 s4 rTmp = 0x80000000#64 := (hO4 rTmp (by decide)).trans hTmp3
  have hPtr4 : readReg3 s4 rPtr = HEADER_BASE := (hO4 rPtr (by decide)).trans hPtr3
  have hFB4 : readReg3 s4 rFormBase = 0x00002000#64 := by rw [hR4]; decide
  have h5 := step_add hE4 (idx := 4) (by decide) hP4 (rd := rFormBase) (by decide) (rs1 := rTmp) (rs2 := rFormBase) (by decide +kernel)
  have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]; exact h5.1.roMem)
  generalize hs5 : stepStage3 s4 = s5 at h5
  obtain ⟨hE5, hP5, hM5, hT5, hR5, hO5⟩ := h5
  have hTmp5 : readReg3 s5 rTmp = 0x80000000#64 := (hO5 rTmp (by decide)).trans hTmp4
  have hPtr5 : readReg3 s5 rPtr = HEADER_BASE := (hO5 rPtr (by decide)).trans hPtr4
  have hFB5 : readReg3 s5 rFormBase = FORMULA_BASE := by rw [hR5, hTmp4, hFB4]; decide
  have h6 := step_lui hE5 (idx := 5) (by decide) hP5 (rd := rWorkBase) (by decide) (imm20 := 4#20) (by decide +kernel)
  have hRO6 : RunRO initMem 6 st := RunRO.snoc hRO5 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5]; exact h6.1.roMem)
  generalize hs6 : stepStage3 s5 = s6 at h6
  obtain ⟨hE6, hP6, hM6, hT6, hR6, hO6⟩ := h6
  have hTmp6 : readReg3 s6 rTmp = 0x80000000#64 := (hO6 rTmp (by decide)).trans hTmp5
  have hPtr6 : readReg3 s6 rPtr = HEADER_BASE := (hO6 rPtr (by decide)).trans hPtr5
  have hFB6 : readReg3 s6 rFormBase = FORMULA_BASE := (hO6 rFormBase (by decide)).trans hFB5
  have hWB6 : readReg3 s6 rWorkBase = 0x00004000#64 := by rw [hR6]; decide
  have h7 := step_add hE6 (idx := 6) (by decide) hP6 (rd := rWorkBase) (by decide) (rs1 := rTmp) (rs2 := rWorkBase) (by decide +kernel)
  have hRO7 : RunRO initMem 7 st := RunRO.snoc hRO6 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ,
        runStage3, hs1, hs2, hs3, hs4, hs5, hs6]; exact h7.1.roMem)
  generalize hs7 : stepStage3 s6 = s7 at h7
  obtain ⟨hE7, hP7, hM7, hT7, hR7, hO7⟩ := h7
  have hRun7 : runStage3 7 st = s7 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ,
        runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  dsimp only; rw [hRun7]
  exact ⟨hE7, hP7, hM7.trans (hM6.trans (hM5.trans (hM4.trans (hM3.trans (hM2.trans hM1))))),
    hT7.trans (hT6.trans (hT5.trans (hT4.trans (hT3.trans (hT2.trans hT1))))), hRO7,
    (hO7 rTmp (by decide)).trans hTmp6,
    (hO7 rPtr (by decide)).trans hPtr6,
    (hO7 rFormBase (by decide)).trans hFB6,
    by rw [hR7, hTmp6, hWB6]; decide⟩

private theorem run_prologue_07_13 {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 7)
    (hTmp : readReg3 st rTmp = 0x80000000#64)
    (hPtr : readReg3 st rPtr = HEADER_BASE)
    (hFB : readReg3 st rFormBase = FORMULA_BASE)
    (hWB : readReg3 st rWorkBase = WORK_BASE) :
    let st' := runStage3 7 st
    ExecEnv st' initMem ∧
    st'.pc = pcOf 14 ∧
    st'.mem = st.mem ∧
    st'.uartTx = st.uartTx ∧
    RunRO initMem 7 st ∧
    readReg3 st' rFormBase = FORMULA_BASE ∧
    readReg3 st' rWorkBase = WORK_BASE ∧
    readReg3 st' rProofPtr = PROOF_BASE ∧
    readReg3 st' rWorkPtr = WORK_BASE ∧
    readReg3 st' rUart = UART_TX_ADDR ∧
    readReg3 st' rLimit64 = 64#64 ∧
    readReg3 st' rNumC = readU64 initMem NUM_CLAUSES_ADDR ∧
    readReg3 st' rRem = readU64 initMem NUM_STEPS_ADDR := by
  have h1 := step_lui hEnv (idx := 7) (by decide) hPc (rd := rProofPtr) (by decide) (imm20 := 8#20) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hR1, hO1⟩ := h1
  have hPP1 : readReg3 s1 rProofPtr = 0x00008000#64 := by rw [hR1]; decide
  have h2 := step_add hE1 (idx := 8) (by decide) hP1 (rd := rProofPtr) (by decide) (rs1 := rTmp) (rs2 := rProofPtr) (by decide +kernel)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
  have hPP2 : readReg3 s2 rProofPtr = PROOF_BASE := by rw [hR2, hO1 rTmp (by decide), hTmp, hPP1]; decide
  have hWB2 : readReg3 s2 rWorkBase = WORK_BASE := (hO2 rWorkBase (by decide)).trans ((hO1 rWorkBase (by decide)).trans hWB)
  have h3 := step_addi hE2 (idx := 9) (by decide) hP2 (rd := rWorkPtr) (by decide) (rs1 := rWorkBase) (imm12 := 0#12) (by decide +kernel)
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
  generalize hs3 : stepStage3 s2 = s3 at h3
  obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
  have hWP3 : readReg3 s3 rWorkPtr = WORK_BASE := by rw [hR3, hWB2]; decide
  have h4 := step_lui hE3 (idx := 10) (by decide) hP3 (rd := rUart) (by decide) (imm20 := 0x10000#20) (by decide +kernel)
  have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
  generalize hs4 : stepStage3 s3 = s4 at h4
  obtain ⟨hE4, hP4, hM4, hT4, hR4, hO4⟩ := h4
  have hUart4 : readReg3 s4 rUart = UART_TX_ADDR := by rw [hR4]; decide
  have h5 := step_addi hE4 (idx := 11) (by decide) hP4 (rd := rLimit64) (by decide) (rs1 := rX0) (imm12 := 64#12) (by decide +kernel)
  have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]; exact h5.1.roMem)
  generalize hs5 : stepStage3 s4 = s5 at h5
  obtain ⟨hE5, hP5, hM5, hT5, hR5, hO5⟩ := h5
  have hLim5 : readReg3 s5 rLimit64 = 64#64 := by rw [hR5]; change 0#64 + (64#12).signExtend 64 = 64#64; decide
  have hPtr5 : readReg3 s5 rPtr = HEADER_BASE :=
    (hO5 rPtr (by decide)).trans ((hO4 rPtr (by decide)).trans ((hO3 rPtr (by decide)).trans
      ((hO2 rPtr (by decide)).trans ((hO1 rPtr (by decide)).trans hPtr))))
  have hD12 : inDramRange (readReg3 s5 rPtr + (0#12).signExtend 64) 8 = true := by
    rw [hPtr5]; exact inDramRange8_of_bounds (by decide) (by decide)
  have h6 := step_ld hE5 (idx := 12) (by decide) hP5 (rd := rNumC) (by decide) (rs1 := rPtr) (imm12 := 0#12) (by decide +kernel) hD12
  have hRO6 : RunRO initMem 6 st := RunRO.snoc hRO5 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5]; exact h6.1.roMem)
  generalize hs6 : stepStage3 s5 = s6 at h6
  obtain ⟨hE6, hP6, hM6, hT6, hR6, hO6⟩ := h6
  have hPtr6 : readReg3 s6 rPtr = HEADER_BASE := (hO6 rPtr (by decide)).trans hPtr5
  have hD13 : inDramRange (readReg3 s6 rPtr + (8#12).signExtend 64) 8 = true := by
    rw [hPtr6]; exact inDramRange8_of_bounds (by decide) (by decide)
  have h7 := step_ld hE6 (idx := 13) (by decide) hP6 (rd := rRem) (by decide) (rs1 := rPtr) (imm12 := 8#12) (by decide +kernel) hD13
  have hRO7 : RunRO initMem 7 st := RunRO.snoc hRO6 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ,
        runStage3, hs1, hs2, hs3, hs4, hs5, hs6]; exact h7.1.roMem)
  generalize hs7 : stepStage3 s6 = s7 at h7
  obtain ⟨hE7, hP7, hM7, hT7, hR7, hO7⟩ := h7
  have hRun7 : runStage3 7 st = s7 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ,
        runStage3_succ, runStage3, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hNumC6 : readReg3 s6 rNumC = readU64 initMem NUM_CLAUSES_ADDR := by
    rw [hR6, hPtr5, show HEADER_BASE + (0#12).signExtend 64 = NUM_CLAUSES_ADDR from by decide]
    apply readU64_of_mem_eq; intro j hj; apply hE5.roMem; apply inWorkRegion_false_of; left
    simp only [NUM_CLAUSES_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hRem7 : readReg3 s7 rRem = readU64 initMem NUM_STEPS_ADDR := by
    rw [hR7, hPtr6, show HEADER_BASE + (8#12).signExtend 64 = NUM_STEPS_ADDR from by decide]
    apply readU64_of_mem_eq; intro j hj; apply hE6.roMem; apply inWorkRegion_false_of; left
    simp only [NUM_STEPS_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  dsimp only; rw [hRun7]
  exact ⟨hE7, hP7, hM7.trans (hM6.trans (hM5.trans (hM4.trans (hM3.trans (hM2.trans hM1))))),
    hT7.trans (hT6.trans (hT5.trans (hT4.trans (hT3.trans (hT2.trans hT1))))), hRO7,
    (hO7 rFormBase (by decide)).trans ((hO6 rFormBase (by decide)).trans ((hO5 rFormBase (by decide)).trans
      ((hO4 rFormBase (by decide)).trans ((hO3 rFormBase (by decide)).trans
        ((hO2 rFormBase (by decide)).trans ((hO1 rFormBase (by decide)).trans hFB)))))),
    (hO7 rWorkBase (by decide)).trans ((hO6 rWorkBase (by decide)).trans ((hO5 rWorkBase (by decide)).trans
      ((hO4 rWorkBase (by decide)).trans ((hO3 rWorkBase (by decide)).trans hWB2)))),
    (hO7 rProofPtr (by decide)).trans ((hO6 rProofPtr (by decide)).trans ((hO5 rProofPtr (by decide)).trans
      ((hO4 rProofPtr (by decide)).trans ((hO3 rProofPtr (by decide)).trans hPP2)))),
    (hO7 rWorkPtr (by decide)).trans ((hO6 rWorkPtr (by decide)).trans ((hO5 rWorkPtr (by decide)).trans
      ((hO4 rWorkPtr (by decide)).trans hWP3))),
    (hO7 rUart (by decide)).trans ((hO6 rUart (by decide)).trans ((hO5 rUart (by decide)).trans hUart4)),
    (hO7 rLimit64 (by decide)).trans ((hO6 rLimit64 (by decide)).trans hLim5),
    (hO7 rNumC (by decide)).trans hNumC6,
    hRem7⟩

private theorem run_header_check {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 14) (hTx : st.uartTx = [])
    (hUart : readReg3 st rUart = UART_TX_ADDR)
    (hNC : readReg3 st rNumC = readU64 initMem NUM_CLAUSES_ADDR)
    (hRem : readReg3 st rRem = readU64 initMem NUM_STEPS_ADDR) :
    (1 ≤ (readU64 initMem NUM_CLAUSES_ADDR).toNat ∧
     (readU64 initMem NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES ∧
     (readU64 initMem NUM_STEPS_ADDR).toNat ≤ MAX_STEPS ∧
     (let st' := runStage3 5 st
      ExecEnv st' initMem ∧ st'.pc = pcOf 19 ∧ st'.mem = st.mem ∧ st'.uartTx = [] ∧
      RunRO initMem 5 st ∧ (∀ r : BitVec 5, r ≠ rTmp → readReg3 st' r = readReg3 st r))) ∨
    (¬ (1 ≤ (readU64 initMem NUM_CLAUSES_ADDR).toNat ∧
        (readU64 initMem NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES ∧
        (readU64 initMem NUM_STEPS_ADDR).toNat ≤ MAX_STEPS) ∧
     (∃ m : Nat, m ≤ 8 ∧ (runStage3 m st).halted = true ∧
      RunRO initMem m st ∧ (runStage3 m st).uartTx = [UART_REJECTED_BYTE])) := by
  let nC := (readU64 initMem NUM_CLAUSES_ADDR).toNat
  let nS := (readU64 initMem NUM_STEPS_ADDR).toNat
  have h1 := step_beq hEnv (idx := 14) (dst := 73) (by decide) (by decide) hPc (rs1 := rNumC) (rs2 := rX0) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hO1⟩ := h1
  have hRun1 : runStage3 1 st = s1 := by rw [runStage3_succ, runStage3, hs1]
  have hCond0 : (readReg3 st rNumC == readReg3 st rX0) = decide (nC = 0) := by
    rw [hNC]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; change (readU64 initMem NUM_CLAUSES_ADDR).toNat = 0; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  rw [hCond0] at hP1
  by_cases h0 : nC = 0
  · simp only [h0, decide_true, ↓reduceIte] at hP1
    right
    obtain ⟨hH, hU, hR⟩ := run_reject hE1 hP1 (hT1.trans hTx) ((hO1 rUart).trans hUart)
    refine ⟨by omega, 4, by decide, ?_, ?_, ?_⟩
    · have h4 : runStage3 4 st = runStage3 3 s1 := by rw [← hRun1, ← runStage3_add 1 3]
      rw [h4]; exact hH
    · exact RunRO.trans hRO1 (by rw [hRun1]; exact hR)
    · have h4 : runStage3 4 st = runStage3 3 s1 := by rw [← hRun1, ← runStage3_add 1 3]
      rw [h4]; exact hU
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hP1
    have h2 := step_addi hE1 (idx := 15) (by decide) hP1 (rd := rTmp) (by decide) (rs1 := rX0) (imm12 := 512#12) (by decide +kernel)
    have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [hRun1]; exact h2.1.roMem)
    generalize hs2 : stepStage3 s1 = s2 at h2
    obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
    have hTmp2 : readReg3 s2 rTmp = 512#64 := by rw [hR2]; change 0#64 + (512#12).signExtend 64 = 512#64; decide
    have h3 := step_bltu hE2 (idx := 16) (dst := 73) (by decide) (by decide) hP2 (rs1 := rTmp) (rs2 := rNumC) (by decide +kernel)
    have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ 1, hRun1, hs2]; exact h3.1.roMem)
    generalize hs3 : stepStage3 s2 = s3 at h3
    obtain ⟨hE3, hP3, hM3, hT3, hO3⟩ := h3
    have hRun3 : runStage3 3 st = s3 := by rw [runStage3_succ 2, runStage3_succ 1, hRun1, hs2, hs3]
    have hCondC : BitVec.ult (readReg3 s2 rTmp) (readReg3 s2 rNumC) = decide (512 < nC) := by
      rw [bv64_ult_iff, hTmp2, hO2 rNumC (by decide), hO1 rNumC, hNC]; rfl
    rw [hCondC] at hP3
    by_cases hBigC : 512 < nC
    · simp only [hBigC, decide_true, ↓reduceIte] at hP3
      right
      obtain ⟨hH, hU, hR⟩ := run_reject hE3 hP3 (hT3.trans (hT2.trans (hT1.trans hTx)))
        ((hO3 rUart).trans ((hO2 rUart (by decide)).trans ((hO1 rUart).trans hUart)))
      refine ⟨by unfold MAX_FORMULA_CLAUSES; omega, 6, by decide, ?_, ?_, ?_⟩
      · have h6 : runStage3 6 st = runStage3 3 s3 := by rw [← hRun3, ← runStage3_add 3 3]
        rw [h6]; exact hH
      · exact RunRO.trans hRO3 (by rw [hRun3]; exact hR)
      · have h6 : runStage3 6 st = runStage3 3 s3 := by rw [← hRun3, ← runStage3_add 3 3]
        rw [h6]; exact hU
    · simp only [hBigC, decide_false, Bool.false_eq_true, ↓reduceIte] at hP3
      have h4 := step_addi hE3 (idx := 17) (by decide) hP3 (rd := rTmp) (by decide) (rs1 := rX0) (imm12 := 1024#12) (by decide +kernel)
      have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by rw [hRun3]; exact h4.1.roMem)
      generalize hs4 : stepStage3 s3 = s4 at h4
      obtain ⟨hE4, hP4, hM4, hT4, hR4, hO4⟩ := h4
      have hTmp4 : readReg3 s4 rTmp = 1024#64 := by rw [hR4]; change 0#64 + (1024#12).signExtend 64 = 1024#64; decide
      have h5 := step_bltu hE4 (idx := 18) (dst := 73) (by decide) (by decide) hP4 (rs1 := rTmp) (rs2 := rRem) (by decide +kernel)
      have hRO5 : RunRO initMem 5 st := RunRO.snoc hRO4 (by rw [runStage3_succ 3, hRun3, hs4]; exact h5.1.roMem)
      generalize hs5 : stepStage3 s4 = s5 at h5
      obtain ⟨hE5, hP5, hM5, hT5, hO5⟩ := h5
      have hRun5 : runStage3 5 st = s5 := by rw [runStage3_succ 4, runStage3_succ 3, hRun3, hs4, hs5]
      have hReg5 (r : BitVec 5) (ht : r ≠ rTmp) : readReg3 s5 r = readReg3 st r :=
        (hO5 r).trans ((hO4 r ht).trans ((hO3 r).trans ((hO2 r ht).trans (hO1 r))))
      have hCondS : BitVec.ult (readReg3 s4 rTmp) (readReg3 s4 rRem) = decide (1024 < nS) := by
        rw [bv64_ult_iff, hTmp4, hO4 rRem (by decide), hO3 rRem, hO2 rRem (by decide), hO1 rRem, hRem]; rfl
      rw [hCondS] at hP5
      by_cases hBigS : 1024 < nS
      · simp only [hBigS, decide_true, ↓reduceIte] at hP5
        right
        obtain ⟨hH, hU, hR⟩ := run_reject hE5 hP5 (hT5.trans (hT4.trans (hT3.trans (hT2.trans (hT1.trans hTx)))))
          ((hReg5 rUart (by decide)).trans hUart)
        refine ⟨by unfold MAX_STEPS; omega, 8, by decide, ?_, ?_, ?_⟩
        · have h8 : runStage3 8 st = runStage3 3 s5 := by rw [← hRun5, ← runStage3_add 5 3]
          rw [h8]; exact hH
        · exact RunRO.trans hRO5 (by rw [hRun5]; exact hR)
        · have h8 : runStage3 8 st = runStage3 3 s5 := by rw [← hRun5, ← runStage3_add 5 3]
          rw [h8]; exact hU
      · simp only [hBigS, decide_false, Bool.false_eq_true, ↓reduceIte] at hP5
        left
        refine ⟨by omega, by unfold MAX_FORMULA_CLAUSES; omega, by unfold MAX_STEPS; omega, ?_⟩
        dsimp only; rw [hRun5]
        exact ⟨hE5, hP5, hM5.trans (hM4.trans (hM3.trans (hM2.trans hM1))),
          hT5.trans (hT4.trans (hT3.trans (hT2.trans (hT1.trans hTx)))), hRO5, hReg5⟩

private theorem run_init_last {st : Stage3State} {initMem : BitVec 64 → BitVec 8}
    (hEnv : ExecEnv st initMem) (hPc : st.pc = pcOf 19)
    (hNC1 : 1 ≤ (readU64 initMem NUM_CLAUSES_ADDR).toNat)
    (hNCMax : (readU64 initMem NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES)
    (hFB : readReg3 st rFormBase = FORMULA_BASE)
    (hNC : readReg3 st rNumC = readU64 initMem NUM_CLAUSES_ADDR) :
    let nC := (readU64 initMem NUM_CLAUSES_ADDR).toNat
    let st' := runStage3 6 st
    ExecEnv st' initMem ∧
    st'.pc = pcOf 25 ∧
    st'.mem = st.mem ∧
    st'.uartTx = st.uartTx ∧
    RunRO initMem 6 st ∧
    readReg3 st' rTotal = BitVec.ofNat 64 nC ∧
    readReg3 st' rLastPos = (readClause64 initMem (FORMULA_BASE + BitVec.ofNat 64 (16 * (nC - 1)))).pos ∧
    readReg3 st' rLastNeg = (readClause64 initMem (FORMULA_BASE + BitVec.ofNat 64 (16 * (nC - 1)))).neg ∧
    (∀ r : BitVec 5, r ≠ rTotal → r ≠ rTmp → r ≠ rPtr → r ≠ rLastPos → r ≠ rLastNeg →
      readReg3 st' r = readReg3 st r) := by
  let nC := (readU64 initMem NUM_CLAUSES_ADDR).toNat
  have hNC512 : nC ≤ 512 := hNCMax
  have hNCbv : readU64 initMem NUM_CLAUSES_ADDR = BitVec.ofNat 64 nC := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 := step_addi hEnv (idx := 19) (by decide) hPc (rd := rTotal) (by decide) (rs1 := rNumC) (imm12 := 0#12) (by decide +kernel)
  have hRO1 : RunRO initMem 1 st := RunRO.step hEnv.roMem h1.1.roMem
  generalize hs1 : stepStage3 st = s1 at h1
  obtain ⟨hE1, hP1, hM1, hT1, hR1, hO1⟩ := h1
  have hTot1 : readReg3 s1 rTotal = BitVec.ofNat 64 nC := by
    rw [hR1, hNC, hNCbv, show (0#12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
  have h2 := step_addi hE1 (idx := 20) (by decide) hP1 (rd := rTmp) (by decide) (rs1 := rNumC) (imm12 := 0xFFF#12) (by decide +kernel)
  have hRO2 : RunRO initMem 2 st := RunRO.snoc hRO1 (by rw [runStage3_succ, runStage3, hs1]; exact h2.1.roMem)
  generalize hs2 : stepStage3 s1 = s2 at h2
  obtain ⟨hE2, hP2, hM2, hT2, hR2, hO2⟩ := h2
  have hTmp2 : readReg3 s2 rTmp = BitVec.ofNat 64 (nC - 1) := by
    rw [hR2, hO1 rNumC (by decide), hNC, hNCbv]; exact bv64_add_neg1 hNC1 (by omega)
  have h3 := step_slli hE2 (idx := 21) (by decide) hP2 (rd := rTmp) (by decide) (rs1 := rTmp) (shamt := 4#6) (by decide +kernel)
  have hRO3 : RunRO initMem 3 st := RunRO.snoc hRO2 (by rw [runStage3_succ, runStage3_succ, runStage3, hs1, hs2]; exact h3.1.roMem)
  generalize hs3 : stepStage3 s2 = s3 at h3
  obtain ⟨hE3, hP3, hM3, hT3, hR3, hO3⟩ := h3
  have hTmp3 : readReg3 s3 rTmp = BitVec.ofNat 64 (16 * (nC - 1)) := by
    rw [hR3, hTmp2]; exact bv64_slli4 (by omega)
  have h4 := step_add hE3 (idx := 22) (by decide) hP3 (rd := rPtr) (by decide) (rs1 := rFormBase) (rs2 := rTmp) (by decide +kernel)
  have hRO4 : RunRO initMem 4 st := RunRO.snoc hRO3 (by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3]; exact h4.1.roMem)
  generalize hs4 : stepStage3 s3 = s4 at h4
  obtain ⟨hE4, hP4, hM4, hT4, hR4, hO4⟩ := h4
  have hRun4 : runStage3 4 st = s4 := by
    rw [runStage3_succ, runStage3_succ, runStage3_succ, runStage3_succ, runStage3, hs1, hs2, hs3, hs4]
  have hPtr4 : readReg3 s4 rPtr = FORMULA_BASE + BitVec.ofNat 64 (16 * (nC - 1)) := by
    rw [hR4, hO3 rFormBase (by decide), hO2 rFormBase (by decide), hO1 rFormBase (by decide), hFB, hTmp3]
  have hBaseNat : (FORMULA_BASE + BitVec.ofNat 64 (16 * (nC - 1))).toNat = 0x80002000 + 16 * (nC - 1) := by
    simp only [FORMULA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hE6, hP6, hM6, hT6, hRO56, hLP, hLN, hO6⟩ :=
    run_load_clause_at hE4 (idxLd := 23) (by decide) hP4
      (rP := rLastPos) (rN := rLastNeg) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hPtr4
      (by rw [hBaseNat]; omega) (by rw [hBaseNat]; omega)
  have hClRO : readClause64 s4.mem (FORMULA_BASE + BitVec.ofNat 64 (16 * (nC - 1))) =
      readClause64 initMem (FORMULA_BASE + BitVec.ofNat 64 (16 * (nC - 1))) := by
    unfold readClause64; congr 1
    · apply readU64_of_mem_eq; intro j hj; apply hE4.roMem; apply inWorkRegion_false_of; left
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBaseNat]; omega
    · apply readU64_of_mem_eq; intro j hj; apply hE4.roMem; apply inWorkRegion_false_of; left
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hBaseNat]; omega
  have hRun6 : runStage3 6 st = runStage3 2 s4 := by rw [← hRun4, ← runStage3_add 4 2]
  dsimp only; rw [hRun6]
  refine ⟨hE6, hP6, hM6.trans (hM4.trans (hM3.trans (hM2.trans hM1))),
    hT6.trans (hT4.trans (hT3.trans (hT2.trans hT1))),
    RunRO.trans hRO4 (by rw [hRun4]; exact hRO56),
    (hO6 rTotal (by decide) (by decide)).trans ((hO4 rTotal (by decide)).trans
      ((hO3 rTotal (by decide)).trans ((hO2 rTotal (by decide)).trans hTot1))),
    by rw [hLP, hClRO], by rw [hLN, hClRO], ?_⟩
  intro r h1 h2 h3 h4 h5
  exact (hO6 r h4 h5).trans ((hO4 r h3).trans ((hO3 r h2).trans ((hO2 r h2).trans (hO1 r h1))))

private theorem resolutionStage3_exec_spec (s : State R M) (hReset : Core64ResolutionReset s) :
    let initMem := ramByte s
    let nC := (readU64 initMem NUM_CLAUSES_ADDR).toNat
    let nS := (readU64 initMem NUM_STEPS_ADDR).toNat
    let ok : Bool :=
      decide (1 ≤ nC ∧ nC ≤ MAX_FORMULA_CLAUSES ∧ nS ≤ MAX_STEPS) &&
      checkResolution64 (decodeFormula64FromMem initMem) (decodeProof64FromMem initMem)
    ∃ N : Nat,
      N ≤ (if nS ≤ MAX_STEPS then 32 + 39 * nS else 32) ∧
      (runStage3 N (PhysProofSoC.Core64.modelOf s)).halted = true ∧
      RunRO initMem N (PhysProofSoC.Core64.modelOf s) ∧
      (runStage3 N (PhysProofSoC.Core64.modelOf s)).uartTx =
        (if ok then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE]) := by
  let st0 := PhysProofSoC.Core64.modelOf s
  let initMem := ramByte s
  let nC := (readU64 initMem NUM_CLAUSES_ADDR).toNat
  let nS := (readU64 initMem NUM_STEPS_ADDR).toNat
  have hEnv0 : ExecEnv st0 initMem := ⟨rfl, rfl, rfl, rfl, rfl, hReset.prog, fun _ _ => rfl⟩
  have hPc0 : st0.pc = pcOf 0 := by change RESET_PC = pcOf 0; decide
  have hTx0 : st0.uartTx = [] := rfl
  have hP06 := run_prologue_00_06 hEnv0 hPc0
  generalize hs7 : runStage3 7 st0 = s7 at hP06
  obtain ⟨hE7, hPc7, _, hT7, hRO7, hTmp7, hPtr7, hFB7, hWB7⟩ := hP06
  have hP713 := run_prologue_07_13 hE7 hPc7 hTmp7 hPtr7 hFB7 hWB7
  have hRO14 : RunRO initMem 14 st0 := RunRO.trans hRO7 (by rw [hs7]; exact hP713.2.2.2.2.1)
  generalize hs14 : runStage3 7 s7 = s14 at hP713
  obtain ⟨hE14, hPc14, _, hT14, _, hFB14, hWB14, hPP14, hWP14, hUart14, hLim14, hNC14, hRem14⟩ := hP713
  have hRun14 : runStage3 14 st0 = s14 := by rw [← hs14, ← hs7, ← runStage3_add 7 7]
  have hTx14 : s14.uartTx = [] := hT14.trans (hT7.trans hTx0)
  rcases run_header_check hE14 hPc14 hTx14 hUart14 hNC14 hRem14 with
    ⟨hNC1, hNCMax, hNSMax, hHC⟩ | ⟨hBadHdr, mBad, hmBad, hHBad, hROBad, hUBad⟩
  · have hRO19 : RunRO initMem 19 st0 := RunRO.trans hRO14 (by rw [hRun14]; exact hHC.2.2.2.2.1)
    generalize hs19 : runStage3 5 s14 = s19 at hHC
    obtain ⟨hE19, hPc19, _, hT19, _, hO19⟩ := hHC
    have hRun19 : runStage3 19 st0 = s19 := by rw [← hs19, ← hRun14, ← runStage3_add 14 5]
    have hFB19 : readReg3 s19 rFormBase = FORMULA_BASE := (hO19 rFormBase (by decide)).trans hFB14
    have hNC19 : readReg3 s19 rNumC = readU64 initMem NUM_CLAUSES_ADDR := (hO19 rNumC (by decide)).trans hNC14
    have hIL := run_init_last hE19 hPc19 hNC1 hNCMax hFB19 hNC19
    have hRO25 : RunRO initMem 25 st0 := RunRO.trans hRO19 (by rw [hRun19]; exact hIL.2.2.2.2.1)
    generalize hs25 : runStage3 6 s19 = s25 at hIL
    obtain ⟨hE25, hPc25, _, hT25, _, hTot25, hLP25, hLN25, hO25⟩ := hIL
    have hRun25 : runStage3 25 st0 = s25 := by rw [← hs25, ← hRun19, ← runStage3_add 19 6]
    let formula := decodeFormula64FromMem initMem
    let proof := decodeProof64FromMem initMem
    have hFormSz : formula.size = nC := decodeFormula64_size_of_le initMem hNCMax
    have hProofLen : proof.length = nS := decodeProof64_length_of_le initMem hNSMax
    have hNCbv : readU64 initMem NUM_CLAUSES_ADDR = BitVec.ofNat 64 nC := by
      have h512 : nC ≤ 512 := hNCMax
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNSbv : readU64 initMem NUM_STEPS_ADDR = BitVec.ofNat 64 nS := by
      have h1024 : nS ≤ 1024 := hNSMax
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hReg25 (r : BitVec 5) (h1 : r ≠ rTotal) (h2 : r ≠ rTmp) (h3 : r ≠ rPtr)
        (h4 : r ≠ rLastPos) (h5 : r ≠ rLastNeg) : readReg3 s25 r = readReg3 s14 r :=
      (hO25 r h1 h2 h3 h4 h5).trans (hO19 r h2)
    have hLastEq : formula[formula.size - 1]'(by omega) =
        readClause64 initMem (FORMULA_BASE + BitVec.ofNat 64 (16 * (nC - 1))) := by
      have h := decodeFormula64_getElem_of_le initMem hNCMax (formula.size - 1) (by change formula.size - 1 < formula.size; omega)
      simpa [formula, hFormSz] using h
    have hInv0 : LoopInv s25 initMem formula formula 0 proof := {
      env := hE25
      pc := hPc25
      uart := hT25.trans hT19
      hFormPos := by omega
      hFormMax := by omega
      hNumCMem := hFormSz.symm
      hFormEq := rfl
      hStepsMax := by omega
      hRemSteps := fun m hm => by
        have h := decodeProof64_getElem_of_le initMem hNSMax m hm
        simpa [proof, Nat.zero_add] using h.symm
      hTblSz := by omega
      hTblForm := fun _ _ => rfl
      hTblWork := fun _ hm => False.elim (Nat.not_lt_zero _ hm)
      rFormBase := (hReg25 rFormBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFB14
      rWorkBase := (hReg25 rWorkBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans hWB14
      rUart := (hReg25 rUart (by decide) (by decide) (by decide) (by decide) (by decide)).trans hUart14
      rLimit64 := (hReg25 rLimit64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLim14
      rNumC := by rw [(hReg25 rNumC (by decide) (by decide) (by decide) (by decide) (by decide)).trans hNC14, hNCbv, hFormSz]
      rTotal := by rw [hTot25, hFormSz]
      rRem := by rw [(hReg25 rRem (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRem14, hNSbv, hProofLen]
      rWorkPtr := by
        rw [(hReg25 rWorkPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans hWP14]
        simp only [Nat.mul_zero, BitVec.add_zero]
      rProofPtr := by
        rw [(hReg25 rProofPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPP14]
        simp only [Nat.mul_zero, BitVec.add_zero]
      rLastPos := by rw [hLP25, ← hLastEq]
      rLastNeg := by rw [hLN25, ← hLastEq]
    }
    obtain ⟨mLoop, hmLoop, hHLoop, hROLoop, hULoop⟩ := run_loop proof s25 initMem formula formula 0 hInv0
    have hHdrTrue : decide (1 ≤ nC ∧ nC ≤ MAX_FORMULA_CLAUSES ∧ nS ≤ MAX_STEPS) = true :=
      decide_eq_true ⟨hNC1, hNCMax, hNSMax⟩
    refine ⟨25 + mLoop, ?_, ?_, ?_, ?_⟩
    · split
      · change 25 + mLoop ≤ 32 + 39 * nS; omega
      · contradiction
    · rw [runStage3_add 25 mLoop, hRun25]; exact hHLoop
    · exact RunRO.trans hRO25 (by rw [hRun25]; exact hROLoop)
    · rw [runStage3_add 25 mLoop, hRun25, hULoop]
      change (if checkResolution64 formula proof = true then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE]) =
        (if (decide (1 ≤ nC ∧ nC ≤ MAX_FORMULA_CLAUSES ∧ nS ≤ MAX_STEPS) && checkResolution64 formula proof) = true
          then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE])
      rw [hHdrTrue, Bool.true_and]
  · have hHdrFalse : decide (1 ≤ nC ∧ nC ≤ MAX_FORMULA_CLAUSES ∧ nS ≤ MAX_STEPS) = false :=
      decide_eq_false hBadHdr
    refine ⟨14 + mBad, ?_, ?_, ?_, ?_⟩
    · split <;> omega
    · rw [runStage3_add 14 mBad, hRun14]; exact hHBad
    · exact RunRO.trans hRO14 (by rw [hRun14]; exact hROBad)
    · rw [runStage3_add 14 mBad, hRun14, hUBad]
      change [UART_REJECTED_BYTE] =
        (if (decide (1 ≤ nC ∧ nC ≤ MAX_FORMULA_CLAUSES ∧ nS ≤ MAX_STEPS) &&
            checkResolution64 (decodeFormula64FromMem initMem) (decodeProof64FromMem initMem)) = true
          then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE])
      rw [hHdrFalse, Bool.false_and]; rfl

private theorem sent_subset_of_halted {s : State R M} {st : Stage3State} {c : Nat}
    (hSync : PhysProofSoC.Core64.Sync (core.run c s) st) (hHalted : st.halted = true)
    (t : Nat) : ∀ b ∈ sent t s, b ∈ sent c s := by
  by_cases htc : t ≤ c
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htc
    intro b hb
    rw [PhysProofSoC.Core64.sent_add]
    exact List.mem_append_left _ hb
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ t by omega)
    intro b hb
    rw [PhysProofSoC.Core64.sent_add, (core64_stays hSync hHalted k).2, List.append_nil] at hb
    exact hb

private theorem resolutionCore64_exec_spec (s : State R M) (hReset : Core64ResolutionReset s) :
    let initMem := ramByte s
    let nC := (readU64 initMem NUM_CLAUSES_ADDR).toNat
    let nS := (readU64 initMem NUM_STEPS_ADDR).toNat
    let ok : Bool :=
      decide (1 ≤ nC ∧ nC ≤ MAX_FORMULA_CLAUSES ∧ nS ≤ MAX_STEPS) &&
      checkResolution64 (decodeFormula64FromMem initMem) (decodeProof64FromMem initMem)
    ∃ c : Nat,
      c ≤ 75 * (if nS ≤ MAX_STEPS then 32 + 39 * nS else 32) ∧
      (∀ d : Nat, c ≤ d →
        (core.run d s).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        sent d s = (if ok then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE])) ∧
      (∀ t : Nat, ∀ b ∈ sent t s, b ∈ (if ok then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE])) ∧
      (∀ d : Nat, ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        ramByte (core.run d s) a = initMem a) := by
  obtain ⟨N, hNBound, hHalted, hRO, hUart⟩ := resolutionStage3_exec_spec s hReset
  have hSync0 := PhysProofSoC.Core64.reset_sync hReset.reset
  have hRO' : ∀ j : Nat, j ≤ N → ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
      (runStage3 j (PhysProofSoC.Core64.modelOf s)).mem a = (PhysProofSoC.Core64.modelOf s).mem a :=
    fun j hj a _ hw => hRO j hj a hw
  obtain ⟨c, _, hcHi, hSyncC, hUartC, hMemPre⟩ := core64_runs_window N hSync0 hRO'
  have hSentC : sent c s =
      (if (decide (1 ≤ (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ∧
            (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES ∧
            (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ MAX_STEPS) &&
          checkResolution64 (decodeFormula64FromMem (ramByte s)) (decodeProof64FromMem (ramByte s))) = true
       then [UART_REFUTED_BYTE] else [UART_REJECTED_BYTE]) := by
    change (runStage3 N (PhysProofSoC.Core64.modelOf s)).uartTx = [] ++ sent c s at hUartC
    rw [List.nil_append] at hUartC
    rw [← hUartC, hUart]
  refine ⟨c, Nat.le_trans hcHi (Nat.mul_le_mul_left 75 hNBound), ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨hSyncD, hSentK⟩ := core64_stays hSyncC hHalted k
    refine ⟨?_, ?_⟩
    · rw [PhysProofSoC.Core64.run_add, hSyncD.phase, hHalted]; rfl
    · rw [PhysProofSoC.Core64.sent_add, hSentK, List.append_nil, hSentC]
  · intro t b hb
    rw [← hSentC]
    exact sent_subset_of_halted hSyncC hHalted t b hb
  · intro d a ha hw
    by_cases hdc : d ≤ c
    · exact hMemPre d hdc a ha hw
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ d by omega)
      obtain ⟨hSyncD, _⟩ := core64_stays hSyncC hHalted k
      rw [PhysProofSoC.Core64.run_add, hSyncD.rel.ram a ha]
      exact hRO N (Nat.le_refl N) a hw

/-! ### Part 4.9: RAM Image Roundtrip & KS-18 CNF Equivalence Lemmas (Private) -/

private theorem ramByte_mkResolutionCore64State (mem : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) {a : BitVec 64} (ha : inDram a = true) :
    ramByte (mkResolutionCore64State mem r0) a = mem a := by
  have ⟨hlo, hhi⟩ := (PhysProofSoC.Core64.inDram_iff a).mp ha
  change mem (0x80000000#64 + BitVec.ofNat 64 (8 * (a.extractLsb' 3 13).toNat + (a.extractLsb' 0 3).toFin.val)) = mem a
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.val_toFin, PhysProofSoC.Core64.toNat_part, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem readU32_eq_of_bytes {mem : BitVec 64 → BitVec 8} {a : BitVec 64} {w : BitVec 32}
    (hb : ∀ j : Nat, j < 4 → mem (a + BitVec.ofNat 64 j) = w.extractLsb' (j * 8) 8) :
    readU32 mem a = w := by
  unfold readU32
  have h0 := hb 0 (by decide); simp only [BitVec.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  by_cases h1 : i < 16
  · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h2 : i < 24
  · simp [h0, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem readU64_eq_of_bytes {mem : BitVec 64 → BitVec 8} {a : BitVec 64} {w : BitVec 64}
    (hb : ∀ j : Nat, j < 8 → mem (a + BitVec.ofNat 64 j) = w.extractLsb' (j * 8) 8) :
    readU64 mem a = w := by
  unfold readU64
  have h0 := hb 0 (by decide); simp only [BitVec.add_zero] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  by_cases h1 : i < 16
  · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h2 : i < 24
  · simp [h0, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  by_cases h3 : i < 32
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases h4 : i < 40
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
          show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases h5 : i < 48
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases h6 : i < 56
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
          show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
          show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem loadProg_none_of_ge {a : BitVec 64} (hlo : 0x80001000 ≤ a.toNat) :
    loadWordListByte PROG_BASE resolutionCheckerProg a = none := by
  unfold loadWordListByte
  have hNotLt : ¬ (a < PROG_BASE) := by
    rw [BitVec.lt_def, show PROG_BASE.toNat = 0x80000000 from rfl]; omega
  simp only [hNotLt, ↓reduceIte]
  have hDelta : (a - PROG_BASE).toNat = a.toNat - 0x80000000 := by
    rw [BitVec.toNat_sub, show PROG_BASE.toNat = 0x80000000 from rfl]; omega
  have hGe : resolutionCheckerProg.length ≤ (a - PROG_BASE).toNat / 4 := by
    rw [hDelta, prog_len]; omega
  rw [List.getElem?_eq_none hGe]

private theorem loadHeader_none_of_ge (numC numS : BitVec 64) {a : BitVec 64} (hlo : 0x80002000 ≤ a.toNat) :
    loadHeaderByte numC numS a = none := by
  unfold loadHeaderByte
  have hNotLt : ¬ (a < HEADER_BASE) := by
    rw [BitVec.lt_def, show HEADER_BASE.toNat = 0x80001000 from rfl]; omega
  have hDelta : (a - HEADER_BASE).toNat = a.toNat - 0x80001000 := by
    rw [BitVec.toNat_sub, show HEADER_BASE.toNat = 0x80001000 from rfl]; omega
  simp only [hNotLt, ↓reduceIte, hDelta, show ¬ (a.toNat - 0x80001000 < 8) by omega,
    show ¬ (a.toNat - 0x80001000 < 16) by omega]

private theorem loadFormula_none_of_ge (formula : Array Clause64) (hMax : formula.size ≤ MAX_FORMULA_CLAUSES)
    {a : BitVec 64} (hlo : 0x80008000 ≤ a.toNat) :
    loadFormulaByte formula a = none := by
  have h512 : formula.size ≤ 512 := hMax
  unfold loadFormulaByte
  have hNotLt : ¬ (a < FORMULA_BASE) := by
    rw [BitVec.lt_def, show FORMULA_BASE.toNat = 0x80002000 from rfl]; omega
  have hDelta : (a - FORMULA_BASE).toNat = a.toNat - 0x80002000 := by
    rw [BitVec.toNat_sub, show FORMULA_BASE.toNat = 0x80002000 from rfl]; omega
  simp only [hNotLt, ↓reduceIte, hDelta, show ¬ ((a.toNat - 0x80002000) / 16 < formula.size) by omega, ↓reduceDIte]

private theorem mkResolutionCore64State_reset (formula : Array Clause64) (steps : List ResStep64)
    (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) :
    Core64ResolutionReset (mkResolutionCore64State (initResolutionMem formula steps bg) r0) := by
  refine ⟨fun _ => rfl, fun i hi => ?_⟩
  have hi76 : i < 76 := by rw [prog_len] at hi; exact hi
  apply readU32_eq_of_bytes
  intro j hj
  have hANat : (PROG_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = 0x80000000 + 4 * i + j := by
    have h1 : (PROG_BASE + BitVec.ofNat 64 (4 * i)).toNat = 0x80000000 + 4 * i := by
      rw [toNat_add_ofNat_of_lt (by rw [show PROG_BASE.toNat = 0x80000000 from rfl]; omega),
          show PROG_BASE.toNat = 0x80000000 from rfl]
    rw [toNat_add_ofNat_of_lt (by rw [h1]; omega), h1]
  rw [ramByte_mkResolutionCore64State _ _ (inDram_of_bounds (by rw [hANat]; omega) (by rw [hANat]; omega))]
  unfold initResolutionMem loadWordListByte
  have hNotLt : ¬ (PROG_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j < PROG_BASE) := by
    rw [BitVec.lt_def, hANat, show PROG_BASE.toNat = 0x80000000 from rfl]; omega
  have hDelta : (PROG_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j - PROG_BASE).toNat = 4 * i + j := by
    rw [BitVec.toNat_sub, hANat, show PROG_BASE.toNat = 0x80000000 from rfl]; omega
  have hDiv : (4 * i + j) / 4 = i := by omega
  have hMod : (4 * i + j) % 4 = j := by omega
  simp only [hNotLt, ↓reduceIte, hDelta, hDiv, hMod, List.getElem?_eq_getElem hi]

private theorem mkResolutionCore64State_header (formula : Array Clause64) (steps : List ResStep64)
    (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) :
    let s := mkResolutionCore64State (initResolutionMem formula steps bg) r0
    readU64 (ramByte s) NUM_CLAUSES_ADDR = BitVec.ofNat 64 formula.size ∧
    readU64 (ramByte s) NUM_STEPS_ADDR = BitVec.ofNat 64 steps.length := by
  constructor
  · apply readU64_eq_of_bytes; intro j hj
    have hANat : (NUM_CLAUSES_ADDR + BitVec.ofNat 64 j).toNat = 0x80001000 + j := by
      rw [toNat_add_ofNat_of_lt (by rw [show NUM_CLAUSES_ADDR.toNat = 0x80001000 from rfl]; omega),
          show NUM_CLAUSES_ADDR.toNat = 0x80001000 from rfl]
    rw [ramByte_mkResolutionCore64State _ _ (inDram_of_bounds (by rw [hANat]; omega) (by rw [hANat]; omega))]
    unfold initResolutionMem
    rw [loadProg_none_of_ge (by rw [hANat]; omega)]
    unfold loadHeaderByte
    have hNotLt : ¬ (NUM_CLAUSES_ADDR + BitVec.ofNat 64 j < HEADER_BASE) := by
      rw [BitVec.lt_def, hANat, show HEADER_BASE.toNat = 0x80001000 from rfl]; omega
    have hDelta : (NUM_CLAUSES_ADDR + BitVec.ofNat 64 j - HEADER_BASE).toNat = j := by
      rw [BitVec.toNat_sub, hANat, show HEADER_BASE.toNat = 0x80001000 from rfl]; omega
    simp only [hNotLt, ↓reduceIte, hDelta, hj]
  · apply readU64_eq_of_bytes; intro j hj
    have hANat : (NUM_STEPS_ADDR + BitVec.ofNat 64 j).toNat = 0x80001008 + j := by
      rw [toNat_add_ofNat_of_lt (by rw [show NUM_STEPS_ADDR.toNat = 0x80001008 from rfl]; omega),
          show NUM_STEPS_ADDR.toNat = 0x80001008 from rfl]
    rw [ramByte_mkResolutionCore64State _ _ (inDram_of_bounds (by rw [hANat]; omega) (by rw [hANat]; omega))]
    unfold initResolutionMem
    rw [loadProg_none_of_ge (by rw [hANat]; omega)]
    unfold loadHeaderByte
    have hNotLt : ¬ (NUM_STEPS_ADDR + BitVec.ofNat 64 j < HEADER_BASE) := by
      rw [BitVec.lt_def, hANat, show HEADER_BASE.toNat = 0x80001000 from rfl]; omega
    have hDelta : (NUM_STEPS_ADDR + BitVec.ofNat 64 j - HEADER_BASE).toNat = 8 + j := by
      rw [BitVec.toNat_sub, hANat, show HEADER_BASE.toNat = 0x80001000 from rfl]; omega
    simp only [hNotLt, ↓reduceIte, hDelta, show ¬ (8 + j < 8) by omega, show 8 + j < 16 by omega,
      show 8 + j - 8 = j by omega]

private theorem mkResolutionCore64State_decodeFormula (formula : Array Clause64) (steps : List ResStep64)
    (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (hMax : formula.size ≤ MAX_FORMULA_CLAUSES) :
    decodeFormula64FromMem (ramByte (mkResolutionCore64State (initResolutionMem formula steps bg) r0)) = formula := by
  have h512 : formula.size ≤ 512 := hMax
  let s := mkResolutionCore64State (initResolutionMem formula steps bg) r0
  have hHdr := (mkResolutionCore64State_header formula steps bg r0).1
  have hNC : (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat = formula.size := by
    rw [hHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLe : (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES := by omega
  apply Array.ext
  · rw [decodeFormula64_size_of_le (ramByte s) hLe, hNC]
  · intro i hi1 hi2
    rw [decodeFormula64_getElem_of_le (ramByte s) hLe i hi1]
    unfold readClause64
    have hBase : (FORMULA_BASE + BitVec.ofNat 64 (16 * i)).toNat = 0x80002000 + 16 * i := by
      rw [toNat_add_ofNat_of_lt (by rw [show FORMULA_BASE.toNat = 0x80002000 from rfl]; omega),
          show FORMULA_BASE.toNat = 0x80002000 from rfl]
    have hPos : readU64 (ramByte s) (FORMULA_BASE + BitVec.ofNat 64 (16 * i)) = formula[i].pos := by
      apply readU64_eq_of_bytes; intro j hj
      have hANat : (FORMULA_BASE + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j).toNat = 0x80002000 + 16 * i + j := by
        rw [toNat_add_ofNat_of_lt (by rw [hBase]; omega), hBase]
      rw [ramByte_mkResolutionCore64State _ _ (inDram_of_bounds (by rw [hANat]; omega) (by rw [hANat]; omega))]
      unfold initResolutionMem
      rw [loadProg_none_of_ge (by rw [hANat]; omega), loadHeader_none_of_ge _ _ (by rw [hANat]; omega)]
      unfold loadFormulaByte
      have hNotLt : ¬ (FORMULA_BASE + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j < FORMULA_BASE) := by
        rw [BitVec.lt_def, hANat, show FORMULA_BASE.toNat = 0x80002000 from rfl]; omega
      have hDelta : (FORMULA_BASE + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j - FORMULA_BASE).toNat = 16 * i + j := by
        rw [BitVec.toNat_sub, hANat, show FORMULA_BASE.toNat = 0x80002000 from rfl]; omega
      have hDiv : (16 * i + j) / 16 = i := by omega
      have hMod : (16 * i + j) % 16 = j := by omega
      have hMod8 : j % 8 = j := by omega
      simp only [hNotLt, ↓reduceIte, hDelta, hDiv, hMod, hi2, ↓reduceDIte, hj, hMod8]
    have hNeg : readU64 (ramByte s) (FORMULA_BASE + BitVec.ofNat 64 (16 * i) + 8#64) = formula[i].neg := by
      apply readU64_eq_of_bytes; intro j hj
      have hB8 : (FORMULA_BASE + BitVec.ofNat 64 (16 * i) + 8#64).toNat = 0x80002000 + 16 * i + 8 := by
        rw [BitVec.toNat_add, hBase, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hANat : (FORMULA_BASE + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j).toNat = 0x80002000 + 16 * i + 8 + j := by
        rw [toNat_add_ofNat_of_lt (by rw [hB8]; omega), hB8]
      rw [ramByte_mkResolutionCore64State _ _ (inDram_of_bounds (by rw [hANat]; omega) (by rw [hANat]; omega))]
      unfold initResolutionMem
      rw [loadProg_none_of_ge (by rw [hANat]; omega), loadHeader_none_of_ge _ _ (by rw [hANat]; omega)]
      unfold loadFormulaByte
      have hNotLt : ¬ (FORMULA_BASE + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j < FORMULA_BASE) := by
        rw [BitVec.lt_def, hANat, show FORMULA_BASE.toNat = 0x80002000 from rfl]; omega
      have hDelta : (FORMULA_BASE + BitVec.ofNat 64 (16 * i) + 8#64 + BitVec.ofNat 64 j - FORMULA_BASE).toNat = 16 * i + 8 + j := by
        rw [BitVec.toNat_sub, hANat, show FORMULA_BASE.toNat = 0x80002000 from rfl]; omega
      have hDiv : (16 * i + 8 + j) / 16 = i := by omega
      have hMod : (16 * i + 8 + j) % 16 = 8 + j := by omega
      have hNot8 : ¬ (8 + j < 8) := by omega
      have hMod8 : (8 + j) % 8 = j := by omega
      simp only [hNotLt, ↓reduceIte, hDelta, hDiv, hMod, hi2, ↓reduceDIte, hNot8, hMod8]
    rw [hPos, hNeg]

private theorem mkResolutionCore64State_decodeProof (formula : Array Clause64) (steps : List ResStep64)
    (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (hFMax : formula.size ≤ MAX_FORMULA_CLAUSES)
    (hSMax : steps.length ≤ MAX_STEPS)
    (hFits : ∀ st ∈ steps, st.i < 1024 ∧ st.j < 1024 ∧ st.v < 1024) :
    decodeProof64FromMem (ramByte (mkResolutionCore64State (initResolutionMem formula steps bg) r0)) = steps := by
  have h1024 : steps.length ≤ 1024 := hSMax
  let s := mkResolutionCore64State (initResolutionMem formula steps bg) r0
  have hHdr := (mkResolutionCore64State_header formula steps bg r0).2
  have hNS : (readU64 (ramByte s) NUM_STEPS_ADDR).toNat = steps.length := by
    rw [hHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLe : (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ MAX_STEPS := by omega
  apply List.ext_getElem
  · rw [decodeProof64_length_of_le (ramByte s) hLe, hNS]
  · intro k hk1 hk2
    rw [decodeProof64_getElem_of_le (ramByte s) hLe k hk1]
    have hFit := hFits steps[k] (List.getElem_mem hk2)
    have hBase : (PROOF_BASE + BitVec.ofNat 64 (24 * k)).toNat = 0x80008000 + 24 * k := by
      rw [toNat_add_ofNat_of_lt (by rw [show PROOF_BASE.toNat = 0x80008000 from rfl]; omega),
          show PROOF_BASE.toNat = 0x80008000 from rfl]
    have hField (off : Nat) (val : Nat) (hoff : off = 0 ∨ off = 8 ∨ off = 16)
        (hval : (off = 0 → val = steps[k].i) ∧ (off = 8 → val = steps[k].j) ∧ (off = 16 → val = steps[k].v)) :
        readU64 (ramByte s) (PROOF_BASE + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 off) = BitVec.ofNat 64 val := by
      apply readU64_eq_of_bytes; intro j hj
      have hBOff : (PROOF_BASE + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 off).toNat = 0x80008000 + 24 * k + off := by
        rw [toNat_add_ofNat_of_lt (by rw [hBase]; omega), hBase]
      have hANat : (PROOF_BASE + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat =
          0x80008000 + 24 * k + off + j := by
        rw [toNat_add_ofNat_of_lt (by rw [hBOff]; omega), hBOff]
      rw [ramByte_mkResolutionCore64State _ _ (inDram_of_bounds (by rw [hANat]; omega) (by rw [hANat]; omega))]
      unfold initResolutionMem
      rw [loadProg_none_of_ge (by rw [hANat]; omega), loadHeader_none_of_ge _ _ (by rw [hANat]; omega),
          loadFormula_none_of_ge formula hFMax (by rw [hANat]; omega)]
      unfold loadProofByte
      have hNotLt : ¬ (PROOF_BASE + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 off + BitVec.ofNat 64 j < PROOF_BASE) := by
        rw [BitVec.lt_def, hANat, show PROOF_BASE.toNat = 0x80008000 from rfl]; omega
      have hDelta : (PROOF_BASE + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 off + BitVec.ofNat 64 j - PROOF_BASE).toNat =
          24 * k + off + j := by
        rw [BitVec.toNat_sub, hANat, show PROOF_BASE.toNat = 0x80008000 from rfl]; omega
      have hDiv : (24 * k + off + j) / 24 = k := by omega
      have hMod : (24 * k + off + j) % 24 = off + j := by omega
      have hSz : k < steps.toArray.size := by simpa using hk2
      have hGet : steps.toArray[k]'hSz = steps[k] := by simp
      simp only [hNotLt, ↓reduceIte, hDelta, hDiv, hMod, hSz, ↓reduceDIte, hGet]
      rcases hoff with rfl | rfl | rfl
      · simp only [Nat.zero_add, hj, ↓reduceIte, show j % 8 = j by omega, hval.1 rfl]
      · simp only [show ¬ (8 + j < 8) by omega, show 8 + j < 16 by omega, ↓reduceIte,
          show (8 + j) % 8 = j by omega, hval.2.1 rfl]
      · simp only [show ¬ (16 + j < 8) by omega, show ¬ (16 + j < 16) by omega, ↓reduceIte,
          show (16 + j) % 8 = j by omega, hval.2.2 rfl]
    have hI := hField 0 steps[k].i (Or.inl rfl) ⟨fun _ => rfl, by omega, by omega⟩
    simp only [BitVec.add_zero] at hI
    have hJ := hField 8 steps[k].j (Or.inr (Or.inl rfl)) ⟨by omega, fun _ => rfl, by omega⟩
    have hV := hField 16 steps[k].v (Or.inr (Or.inr rfl)) ⟨by omega, by omega, fun _ => rfl⟩
    unfold readResStep64
    rw [hI, hJ, hV]
    cases hsk : steps[k] with
    | mk si sj sv =>
      simp only [hsk] at hFit ⊢
      congr 1 <;> (rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

private theorem varMask_getLsbD {u v : Nat} (_hu : u < 64) (hv : v < 64) :
    (varMask u).getLsbD v = decide (v = u) := by
  unfold varMask
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true hv, Bool.true_and, BitVec.getLsbD_one]
  by_cases hvu : v = u
  · subst hvu; simp
  · by_cases hlt : v < u
    · simp [hvu, hlt]
    · simp [hvu, hlt, show v - u ≠ 0 by omega]

private theorem clauseSat_pos4 {α : BitVec 64} {a b c d : Nat}
    (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    ClauseSat α { pos := varMask a ||| varMask b ||| varMask c ||| varMask d, neg := 0#64 } ↔
    α.getLsbD a = true ∨ α.getLsbD b = true ∨ α.getLsbD c = true ∨ α.getLsbD d = true := by
  unfold ClauseSat
  constructor
  · rintro ⟨v, ⟨hp, hα⟩ | ⟨hn, _⟩⟩
    · simp only [BitVec.getLsbD_or, varMask_getLsbD ha v.isLt, varMask_getLsbD hb v.isLt,
        varMask_getLsbD hc v.isLt, varMask_getLsbD hd v.isLt, Bool.or_eq_true, decide_eq_true_eq] at hp
      rcases hp with ((rfl | rfl) | rfl) | rfl
      · exact Or.inl hα
      · exact Or.inr (Or.inl hα)
      · exact Or.inr (Or.inr (Or.inl hα))
      · exact Or.inr (Or.inr (Or.inr hα))
    · rw [BitVec.getLsbD_zero] at hn; cases hn
  · rintro (h | h | h | h)
    · exact ⟨⟨a, ha⟩, Or.inl ⟨by simp [BitVec.getLsbD_or, varMask_getLsbD ha ha], h⟩⟩
    · exact ⟨⟨b, hb⟩, Or.inl ⟨by simp [BitVec.getLsbD_or, varMask_getLsbD hb hb], h⟩⟩
    · exact ⟨⟨c, hc⟩, Or.inl ⟨by simp [BitVec.getLsbD_or, varMask_getLsbD hc hc], h⟩⟩
    · exact ⟨⟨d, hd⟩, Or.inl ⟨by simp [BitVec.getLsbD_or, varMask_getLsbD hd hd], h⟩⟩

private theorem clauseSat_neg2 {α : BitVec 64} {x y : Nat} (hx : x < 64) (hy : y < 64) :
    ClauseSat α { pos := 0#64, neg := varMask x ||| varMask y } ↔
    α.getLsbD x = false ∨ α.getLsbD y = false := by
  unfold ClauseSat
  constructor
  · rintro ⟨v, ⟨hp, _⟩ | ⟨hn, hα⟩⟩
    · rw [BitVec.getLsbD_zero] at hp; cases hp
    · simp only [BitVec.getLsbD_or, varMask_getLsbD hx v.isLt, varMask_getLsbD hy v.isLt,
        Bool.or_eq_true, decide_eq_true_eq] at hn
      rcases hn with rfl | rfl
      · exact Or.inl hα
      · exact Or.inr hα
  · rintro (h | h)
    · exact ⟨⟨x, hx⟩, Or.inr ⟨by simp [BitVec.getLsbD_or, varMask_getLsbD hx hx], h⟩⟩
    · exact ⟨⟨y, hy⟩, Or.inr ⟨by simp [BitVec.getLsbD_or, varMask_getLsbD hy hy], h⟩⟩

private theorem exactlyOneOf4_sat_iff {α : BitVec 64} {a b c d : Nat}
    (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64) :
    (∀ cl ∈ exactlyOneOf4Clauses (a, b, c, d), ClauseSat α cl) ↔
    (if α.getLsbD a then 1 else 0) + (if α.getLsbD b then 1 else 0) +
    (if α.getLsbD c then 1 else 0) + (if α.getLsbD d then 1 else 0) = 1 := by
  unfold exactlyOneOf4Clauses
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    clauseSat_pos4 ha hb hc hd, clauseSat_neg2 ha hb, clauseSat_neg2 ha hc, clauseSat_neg2 ha hd,
    clauseSat_neg2 hb hc, clauseSat_neg2 hb hd, clauseSat_neg2 hc hd]
  cases α.getLsbD a <;> cases α.getLsbD b <;> cases α.getLsbD c <;> cases α.getLsbD d <;> decide

private theorem ks18Formula_sat_iff_coloring (α : BitVec 64) :
    (∀ c ∈ ks18Formula, ClauseSat α c) ↔ IsKs18Coloring α := by
  have hLt : ∀ t ∈ ks18Tetrads, t.1 < 64 ∧ t.2.1 < 64 ∧ t.2.2.1 < 64 ∧ t.2.2.2 < 64 := by decide
  have hMem : ∀ c, c ∈ ks18Formula ↔ ∃ t ∈ ks18Tetrads, c ∈ exactlyOneOf4Clauses t := by
    intro c; unfold ks18Formula
    rw [Array.mem_def, show (ks18Tetrads.flatMap exactlyOneOf4Clauses).toArray.toList =
        ks18Tetrads.flatMap exactlyOneOf4Clauses from rfl, List.mem_flatMap]
  unfold IsKs18Coloring
  constructor
  · intro h t ht
    obtain ⟨ha, hb, hc, hd⟩ := hLt t ht
    exact (exactlyOneOf4_sat_iff ha hb hc hd).mp fun cl hcl => h cl ((hMem cl).mpr ⟨t, ht, hcl⟩)
  · intro h cl hcl
    obtain ⟨t, ht, hclt⟩ := (hMem cl).mp hcl
    obtain ⟨ha, hb, hc, hd⟩ := hLt t ht
    exact (exactlyOneOf4_sat_iff ha hb hc hd).mpr (h t ht) cl hclt

private theorem ks18Proof_fits :
    ∀ st ∈ ks18Proof, st.i < 1024 ∧ st.j < 1024 ∧ st.v < 1024 := by decide +kernel

private theorem ks18ProofSpoiled_fits :
    ∀ st ∈ ks18ProofSpoiled, st.i < 1024 ∧ st.j < 1024 ∧ st.v < 1024 := by decide +kernel

/-! ### Part 5: Headline Theorems on `PhysProofSoC.Core64.core` -/

/-- **Main Open-Length Hardware Soundness Theorem (`resolutionCore64_uart_refuted_implies_unsat`):**
    Starting from hardware reset with `resolutionCheckerProg` loaded at `PROG_BASE = 0x8000_0000`
    and completely arbitrary initial GPRs and remaining 64 KiB DRAM bytes (any `numClauses`,
    `numSteps`, formula bytes, proof bytes, and work bytes): if `PhysProofSoC.Core64.core` emits
    the `"refuted"` byte (`0x52` / `'R'`) on its UART serial line within ANY clock-cycle horizon
    `T : Nat`, then:
    1. The CNF formula standing in initial RAM (`decodeFormula64FromMem (ramByte s)`) is
       unsatisfiable (`¬ FormulaSat`), and every truth assignment `α : BitVec 64` falsifies at
       least one clause in it.
    2. `checkResolution64` accepts the decoded formula and proof from initial RAM, with valid
       in-bounds header counts `1 ≤ numClauses ≤ MAX_FORMULA_CLAUSES` and `numSteps ≤ MAX_STEPS`.
    3. At every clock cycle `d : Nat`, every DRAM byte outside `WORK_BASE` (`PROG_BASE`,
       `HEADER_BASE`, `FORMULA_BASE`, `PROOF_BASE`, and spare DRAM) remains bit-for-bit unchanged. -/
theorem resolutionCore64_uart_refuted_implies_unsat
    (s : State R M)
    (hReset : Core64ResolutionReset s)
    (T : Nat)
    (hUart : UART_REFUTED_BYTE ∈ sent T s) :
    ¬ FormulaSat (decodeFormula64FromMem (ramByte s)) ∧
    (∀ α : BitVec 64, ∃ c ∈ decodeFormula64FromMem (ramByte s), ¬ ClauseSat α c) ∧
    checkResolution64 (decodeFormula64FromMem (ramByte s)) (decodeProof64FromMem (ramByte s)) = true ∧
    1 ≤ (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ∧
    (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES ∧
    (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ MAX_STEPS ∧
    (∀ d : Nat, ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
      ramByte (core.run d s) a = ramByte s a) := by
  obtain ⟨_, _, _, hSub, hRO⟩ := resolutionCore64_exec_spec s hReset
  have hMem := hSub T UART_REFUTED_BYTE hUart
  cases hOk :
      (decide (1 ≤ (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ∧
          (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES ∧
          (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ MAX_STEPS) &&
        checkResolution64 (decodeFormula64FromMem (ramByte s)) (decodeProof64FromMem (ramByte s)))
  · rw [hOk] at hMem; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hMem
    exact absurd hMem (by decide)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    obtain ⟨⟨hNC1, hNCMax, hNSMax⟩, hCheck⟩ := hOk
    obtain ⟨hUnsat, hWit⟩ := checkResolution64_sound _ _ hCheck
    exact ⟨hUnsat, hWit, hCheck, hNC1, hNCMax, hNSMax, hRO⟩

/-- **Bounded-Step Exact Execution, Halting & Completeness Contract
    (`resolutionCore64_bounded_steps_uart_refuted_implies_unsat`):**
    For every reset `Core64` circuit `s` with `resolutionCheckerProg` loaded at `PROG_BASE` and
    every step bound `bound ≤ MAX_STEPS` with `(readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ bound`:
    1. There exists a clock cycle `c ≤ 75 * (32 + 39 * bound)` such that for every cycle `d ≥ c`,
       `Core64` is halted (`phase = Phase.halted`), emitting `[UART_REFUTED_BYTE]` (and certifying
       unsatisfiability) when `1 ≤ numClauses ≤ MAX_FORMULA_CLAUSES` and `checkResolution64 = true`,
       and emitting `[UART_REJECTED_BYTE]` while NEVER emitting `UART_REFUTED_BYTE` otherwise.
    2. Soundness and universal SAT non-refutability on hardware (`FormulaSat → ∀ t, 'R' ∉ sent t s`).
    3. Every-cycle read-only DRAM isolation outside `WORK_BASE`. -/
theorem resolutionCore64_bounded_steps_uart_refuted_implies_unsat
    (s : State R M)
    (hReset : Core64ResolutionReset s)
    (bound : Nat)
    (hBound : bound ≤ MAX_STEPS)
    (hSteps : (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ bound) :
    let initMem := ramByte s
    let formula := decodeFormula64FromMem initMem
    let proof := decodeProof64FromMem initMem
    let headerOk :=
      1 ≤ (readU64 initMem NUM_CLAUSES_ADDR).toNat ∧
      (readU64 initMem NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES
    (∃ c, c ≤ 75 * (32 + 39 * bound) ∧
      ∀ d, c ≤ d →
        (core.run d s).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        ((headerOk ∧ checkResolution64 formula proof = true) →
          sent d s = [UART_REFUTED_BYTE] ∧ ¬ FormulaSat formula) ∧
        (¬ (headerOk ∧ checkResolution64 formula proof = true) →
          sent d s = [UART_REJECTED_BYTE] ∧ ∀ t : Nat, UART_REFUTED_BYTE ∉ sent t s)) ∧
    (∀ T : Nat, UART_REFUTED_BYTE ∈ sent T s → ¬ FormulaSat formula) ∧
    (FormulaSat formula → ∀ t : Nat, UART_REFUTED_BYTE ∉ sent t s) ∧
    (∀ d : Nat, ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
      ramByte (core.run d s) a = initMem a) := by
  obtain ⟨c, hcLe, hAfter, hSub, hRO⟩ := resolutionCore64_exec_spec s hReset
  have hNSLe : (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ MAX_STEPS := Nat.le_trans hSteps hBound
  have hcBound : c ≤ 75 * (32 + 39 * bound) := by
    simp only [hNSLe, ↓reduceIte] at hcLe
    exact Nat.le_trans hcLe (Nat.mul_le_mul_left 75 (by omega))
  refine ⟨⟨c, hcBound, fun d hd => ?_⟩,
    fun T hT => (resolutionCore64_uart_refuted_implies_unsat s hReset T hT).1,
    fun hSat t ht => (resolutionCore64_uart_refuted_implies_unsat s hReset t ht).1 hSat,
    hRO⟩
  obtain ⟨hPhase, hSent⟩ := hAfter d hd
  refine ⟨hPhase, ?_, ?_⟩
  · rintro ⟨⟨hNC1, hNCMax⟩, hChk⟩
    have hOk : (decide (1 ≤ (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ∧
        (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES ∧
        (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ MAX_STEPS) &&
        checkResolution64 (decodeFormula64FromMem (ramByte s)) (decodeProof64FromMem (ramByte s))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hNC1, hNCMax, hNSLe⟩, hChk⟩
    rw [hOk] at hSent
    exact ⟨hSent, (checkResolution64_sound _ _ hChk).1⟩
  · intro hNotOk
    have hFalse : (decide (1 ≤ (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ∧
        (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES ∧
        (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ MAX_STEPS) &&
        checkResolution64 (decodeFormula64FromMem (ramByte s)) (decodeProof64FromMem (ramByte s))) = false := by
      cases h : (decide (1 ≤ (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ∧
          (readU64 (ramByte s) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES ∧
          (readU64 (ramByte s) NUM_STEPS_ADDR).toNat ≤ MAX_STEPS) &&
          checkResolution64 (decodeFormula64FromMem (ramByte s)) (decodeProof64FromMem (ramByte s)))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact False.elim (hNotOk ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩)
    rw [hFalse] at hSent hSub
    refine ⟨hSent, fun t ht => ?_⟩
    have hMem := hSub t UART_REFUTED_BYTE ht
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hMem
    exact absurd hMem (by decide)

/-- **Concrete KS-18 Showpiece, Non-Vacuity & Negative-Control Suite
    (`resolutionCore64_ks18_refutation_and_controls`):**
    For every initial register file `r0` and every background DRAM image `bg`:
    1. **KS-18 CNF fidelity & non-colorability:** `ks18Formula` has `63` clauses encoding exact
       noncontextual 0/1 coloring of the 9 Cabello–Estebaranz–García-Alcaine tetrads
       (`IsKs18Coloring`), `ks18Proof` has `135` steps accepted by `checkResolution64`, and no
       noncontextual coloring exists.
    2. **KS-18 hardware refutation on `Core64`:** loading `ks18Formula` + `ks18Proof` into RAM
       produces a valid `Core64ResolutionReset` state whose `Core64` execution halts within
       `≤ 75 * (32 + 39 * 135)` cycles emitting `[UART_REFUTED_BYTE]` while keeping all DRAM
       outside `WORK_BASE` untouched at every clock cycle `d`.
    3. **1-bit-spoiled KS-18 control:** flipping bit 0 of step 134's pivot (`9 → 8`) causes
       `runResolution64 = none` and makes `Core64` halt with `[UART_REJECTED_BYTE]`, never
       emitting `UART_REFUTED_BYTE`, with read-only DRAM untouched at every cycle `d`.
    4. **SAT formula + arbitrary/bad proof controls:** any reset `Core64` state decoding to
       `satFormula2` (with arbitrary `numSteps` and arbitrary proof bytes) never emits
       `UART_REFUTED_BYTE`; concretely with `missingNegPivotSteps3`, `Core64` halts with
       `[UART_REJECTED_BYTE]` and leaves read-only DRAM untouched.
    5. **Bounds-check & read-only-formula guard controls:** out-of-bounds clause index (`i = 3`
       on `unsatFormula3`) and out-of-range pivot (`v = 64` on `invalidPivotFormula`, guarding
       against RV64I `sll` modulo-64 shift wraparound) each halt with `[UART_REJECTED_BYTE]`,
       never emit `UART_REFUTED_BYTE`, and preserve all DRAM outside `WORK_BASE` at every cycle. -/
theorem resolutionCore64_ks18_refutation_and_controls
    (r0 : BitVec 5 → BitVec 64)
    (bg : BitVec 64 → BitVec 8) :
    (ks18Formula.size = 63 ∧
      ks18Proof.length = 135 ∧
      (∀ α : BitVec 64, (∀ c ∈ ks18Formula, ClauseSat α c) ↔ IsKs18Coloring α) ∧
      checkResolution64 ks18Formula ks18Proof = true ∧
      ¬ FormulaSat ks18Formula ∧
      ¬ ∃ α : BitVec 64, IsKs18Coloring α) ∧
    (let sKs := mkResolutionCore64State (initResolutionMem ks18Formula ks18Proof bg) r0;
      Core64ResolutionReset sKs ∧
      decodeFormula64FromMem (ramByte sKs) = ks18Formula ∧
      decodeProof64FromMem (ramByte sKs) = ks18Proof ∧
      (∃ c, c ≤ 75 * (32 + 39 * 135) ∧
        ∀ d, c ≤ d →
          (core.run d sKs).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
          sent d sKs = [UART_REFUTED_BYTE]) ∧
      (∀ d : Nat, ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        ramByte (core.run d sKs) a = ramByte sKs a)) ∧
    (let sSpoil := mkResolutionCore64State (initResolutionMem ks18Formula ks18ProofSpoiled bg) r0;
      ks18ProofSpoiled.length = 135 ∧
      runResolution64 ks18Formula ks18ProofSpoiled = none ∧
      Core64ResolutionReset sSpoil ∧
      (∃ c, c ≤ 75 * (32 + 39 * 135) ∧
        ∀ d, c ≤ d →
          (core.run d sSpoil).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
          sent d sSpoil = [UART_REJECTED_BYTE]) ∧
      (∀ t : Nat, UART_REFUTED_BYTE ∉ sent t sSpoil) ∧
      (∀ d : Nat, ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        ramByte (core.run d sSpoil) a = ramByte sSpoil a)) ∧
    ((∀ sSat : State R M, Core64ResolutionReset sSat →
        decodeFormula64FromMem (ramByte sSat) = satFormula2 →
        ∀ t : Nat, UART_REFUTED_BYTE ∉ sent t sSat) ∧
      (let sSatBad := mkResolutionCore64State (initResolutionMem satFormula2 missingNegPivotSteps3 bg) r0;
      Core64ResolutionReset sSatBad ∧
      (∃ c, c ≤ 75 * (32 + 39 * 1) ∧
        ∀ d, c ≤ d →
          (core.run d sSatBad).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
          sent d sSatBad = [UART_REJECTED_BYTE]) ∧
      (∀ t : Nat, UART_REFUTED_BYTE ∉ sent t sSatBad) ∧
      (∀ d : Nat, ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        ramByte (core.run d sSatBad) a = ramByte sSatBad a))) ∧
    (let sOob := mkResolutionCore64State (initResolutionMem unsatFormula3 oobIndexSteps bg) r0;
      let sV64 := mkResolutionCore64State (initResolutionMem invalidPivotFormula invalidPivotSteps bg) r0;
      Core64ResolutionReset sOob ∧
      (∃ c, c ≤ 75 * (32 + 39 * 2) ∧
        ∀ d, c ≤ d →
          (core.run d sOob).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
          sent d sOob = [UART_REJECTED_BYTE]) ∧
      (∀ t : Nat, UART_REFUTED_BYTE ∉ sent t sOob) ∧
      (∀ d : Nat, ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        ramByte (core.run d sOob) a = ramByte sOob a) ∧
      Core64ResolutionReset sV64 ∧
      (∃ c, c ≤ 75 * (32 + 39 * 1) ∧
        ∀ d, c ≤ d →
          (core.run d sV64).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
          sent d sV64 = [UART_REJECTED_BYTE]) ∧
      (∀ t : Nat, UART_REFUTED_BYTE ∉ sent t sV64) ∧
      (∀ d : Nat, ∀ a : BitVec 64, inDram a = true → inWorkRegion a = false →
        ramByte (core.run d sV64) a = ramByte sV64 a)) := by
  have hCtrl := resolutionChecker64_controls
  have hKsUnsat : ¬ FormulaSat ks18Formula := (checkResolution64_sound ks18Formula ks18Proof ks18_check_ok).1
  have hNoCol : ¬ ∃ α : BitVec 64, IsKs18Coloring α := fun ⟨α, hα⟩ =>
    hKsUnsat ⟨α, (ks18Formula_sat_iff_coloring α).mpr hα⟩
  -- Part 2: KS-18 hardware refutation
  let sKs := mkResolutionCore64State (initResolutionMem ks18Formula ks18Proof bg) r0
  have hKsReset : Core64ResolutionReset sKs := mkResolutionCore64State_reset ks18Formula ks18Proof bg r0
  have hKsHdr := mkResolutionCore64State_header ks18Formula ks18Proof bg r0
  have hKsForm : decodeFormula64FromMem (ramByte sKs) = ks18Formula :=
    mkResolutionCore64State_decodeFormula ks18Formula ks18Proof bg r0 (by rw [ks18Formula_size_eq]; decide)
  have hKsProof : decodeProof64FromMem (ramByte sKs) = ks18Proof :=
    mkResolutionCore64State_decodeProof ks18Formula ks18Proof bg r0
      (by rw [ks18Formula_size_eq]; decide) (by rw [ks18Proof_length_eq]; decide) ks18Proof_fits
  have hKsNC : (readU64 (ramByte sKs) NUM_CLAUSES_ADDR).toNat = 63 := by
    rw [hKsHdr.1, ks18Formula_size_eq]; decide
  have hKsNS : (readU64 (ramByte sKs) NUM_STEPS_ADDR).toNat = 135 := by
    rw [hKsHdr.2, ks18Proof_length_eq]; decide
  obtain ⟨⟨cKs, hcKs, hKsAfter⟩, _, _, hKsRO⟩ :=
    resolutionCore64_bounded_steps_uart_refuted_implies_unsat sKs hKsReset 135 (by decide) (by rw [hKsNS]; exact Nat.le_refl _)
  -- Part 3: 1-bit-spoiled KS-18 control
  let sSpoil := mkResolutionCore64State (initResolutionMem ks18Formula ks18ProofSpoiled bg) r0
  have hSpReset : Core64ResolutionReset sSpoil := mkResolutionCore64State_reset ks18Formula ks18ProofSpoiled bg r0
  have hSpHdr := mkResolutionCore64State_header ks18Formula ks18ProofSpoiled bg r0
  have hSpForm : decodeFormula64FromMem (ramByte sSpoil) = ks18Formula :=
    mkResolutionCore64State_decodeFormula ks18Formula ks18ProofSpoiled bg r0 (by rw [ks18Formula_size_eq]; decide)
  have hSpProof : decodeProof64FromMem (ramByte sSpoil) = ks18ProofSpoiled :=
    mkResolutionCore64State_decodeProof ks18Formula ks18ProofSpoiled bg r0
      (by rw [ks18Formula_size_eq]; decide) (by rw [ks18ProofSpoiled_length_eq]; decide) ks18ProofSpoiled_fits
  have hSpNS : (readU64 (ramByte sSpoil) NUM_STEPS_ADDR).toNat = 135 := by
    rw [hSpHdr.2, ks18ProofSpoiled_length_eq]; decide
  have hSpChkFalse : checkResolution64 ks18Formula ks18ProofSpoiled = false := by
    unfold checkResolution64; rw [ks18_spoiled_none]
  obtain ⟨⟨cSp, hcSp, hSpAfter⟩, _, _, hSpRO⟩ :=
    resolutionCore64_bounded_steps_uart_refuted_implies_unsat sSpoil hSpReset 135 (by decide) (by rw [hSpNS]; exact Nat.le_refl _)
  have hSpNotOk : ¬ ((1 ≤ (readU64 (ramByte sSpoil) NUM_CLAUSES_ADDR).toNat ∧
      (readU64 (ramByte sSpoil) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES) ∧
      checkResolution64 (decodeFormula64FromMem (ramByte sSpoil)) (decodeProof64FromMem (ramByte sSpoil)) = true) := by
    rw [hSpForm, hSpProof, hSpChkFalse]; rintro ⟨_, h⟩; cases h
  -- Part 4: SAT controls
  have hSatUniv : ∀ sSat : State R M, Core64ResolutionReset sSat →
      decodeFormula64FromMem (ramByte sSat) = satFormula2 →
      ∀ t : Nat, UART_REFUTED_BYTE ∉ sent t sSat := by
    intro sSat hR hDec t ht
    have hU := (resolutionCore64_uart_refuted_implies_unsat sSat hR t ht).1
    rw [hDec] at hU
    exact hU hCtrl.2.2.2.1.1
  let sSatBad := mkResolutionCore64State (initResolutionMem satFormula2 missingNegPivotSteps3 bg) r0
  have hSBReset : Core64ResolutionReset sSatBad := mkResolutionCore64State_reset satFormula2 missingNegPivotSteps3 bg r0
  have hSBHdr := mkResolutionCore64State_header satFormula2 missingNegPivotSteps3 bg r0
  have hSBForm : decodeFormula64FromMem (ramByte sSatBad) = satFormula2 :=
    mkResolutionCore64State_decodeFormula satFormula2 missingNegPivotSteps3 bg r0 (by decide)
  have hSBProof : decodeProof64FromMem (ramByte sSatBad) = missingNegPivotSteps3 :=
    mkResolutionCore64State_decodeProof satFormula2 missingNegPivotSteps3 bg r0 (by decide) (by decide) (by decide)
  have hSBNS : (readU64 (ramByte sSatBad) NUM_STEPS_ADDR).toNat = 1 := by rw [hSBHdr.2]; decide
  obtain ⟨⟨cSB, hcSB, hSBAfter⟩, _, _, hSBRO⟩ :=
    resolutionCore64_bounded_steps_uart_refuted_implies_unsat sSatBad hSBReset 1 (by decide) (by rw [hSBNS]; exact Nat.le_refl _)
  have hSBNotOk : ¬ ((1 ≤ (readU64 (ramByte sSatBad) NUM_CLAUSES_ADDR).toNat ∧
      (readU64 (ramByte sSatBad) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES) ∧
      checkResolution64 (decodeFormula64FromMem (ramByte sSatBad)) (decodeProof64FromMem (ramByte sSatBad)) = true) := by
    rw [hSBForm, hSBProof, hCtrl.2.2.2.1.2 missingNegPivotSteps3]; rintro ⟨_, h⟩; cases h
  -- Part 5a: Out-of-bounds clause index control
  let sOob := mkResolutionCore64State (initResolutionMem unsatFormula3 oobIndexSteps bg) r0
  have hOobReset : Core64ResolutionReset sOob := mkResolutionCore64State_reset unsatFormula3 oobIndexSteps bg r0
  have hOobHdr := mkResolutionCore64State_header unsatFormula3 oobIndexSteps bg r0
  have hOobForm : decodeFormula64FromMem (ramByte sOob) = unsatFormula3 :=
    mkResolutionCore64State_decodeFormula unsatFormula3 oobIndexSteps bg r0 (by decide)
  have hOobProof : decodeProof64FromMem (ramByte sOob) = oobIndexSteps :=
    mkResolutionCore64State_decodeProof unsatFormula3 oobIndexSteps bg r0 (by decide) (by decide) (by decide)
  have hOobNS : (readU64 (ramByte sOob) NUM_STEPS_ADDR).toNat = 2 := by rw [hOobHdr.2]; decide
  obtain ⟨⟨cOob, hcOob, hOobAfter⟩, _, _, hOobRO⟩ :=
    resolutionCore64_bounded_steps_uart_refuted_implies_unsat sOob hOobReset 2 (by decide) (by rw [hOobNS]; exact Nat.le_refl _)
  have hOobNotOk : ¬ ((1 ≤ (readU64 (ramByte sOob) NUM_CLAUSES_ADDR).toNat ∧
      (readU64 (ramByte sOob) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES) ∧
      checkResolution64 (decodeFormula64FromMem (ramByte sOob)) (decodeProof64FromMem (ramByte sOob)) = true) := by
    rw [hOobForm, hOobProof, hCtrl.2.2.2.2.2.2.1.2]; rintro ⟨_, h⟩; cases h
  -- Part 5b: Out-of-range pivot v = 64 control
  let sV64 := mkResolutionCore64State (initResolutionMem invalidPivotFormula invalidPivotSteps bg) r0
  have hV64Reset : Core64ResolutionReset sV64 := mkResolutionCore64State_reset invalidPivotFormula invalidPivotSteps bg r0
  have hV64Hdr := mkResolutionCore64State_header invalidPivotFormula invalidPivotSteps bg r0
  have hV64Form : decodeFormula64FromMem (ramByte sV64) = invalidPivotFormula :=
    mkResolutionCore64State_decodeFormula invalidPivotFormula invalidPivotSteps bg r0 (by decide)
  have hV64Proof : decodeProof64FromMem (ramByte sV64) = invalidPivotSteps :=
    mkResolutionCore64State_decodeProof invalidPivotFormula invalidPivotSteps bg r0 (by decide) (by decide) (by decide)
  have hV64NS : (readU64 (ramByte sV64) NUM_STEPS_ADDR).toNat = 1 := by rw [hV64Hdr.2]; decide
  obtain ⟨⟨cV64, hcV64, hV64After⟩, _, _, hV64RO⟩ :=
    resolutionCore64_bounded_steps_uart_refuted_implies_unsat sV64 hV64Reset 1 (by decide) (by rw [hV64NS]; exact Nat.le_refl _)
  have hV64NotOk : ¬ ((1 ≤ (readU64 (ramByte sV64) NUM_CLAUSES_ADDR).toNat ∧
      (readU64 (ramByte sV64) NUM_CLAUSES_ADDR).toNat ≤ MAX_FORMULA_CLAUSES) ∧
      checkResolution64 (decodeFormula64FromMem (ramByte sV64)) (decodeProof64FromMem (ramByte sV64)) = true) := by
    rw [hV64Form, hV64Proof, hCtrl.2.2.2.2.2.2.2.2.1.2]; rintro ⟨_, h⟩; cases h
  refine ⟨⟨ks18Formula_size_eq, ks18Proof_length_eq, ks18Formula_sat_iff_coloring, ks18_check_ok, hKsUnsat, hNoCol⟩,
    ⟨hKsReset, hKsForm, hKsProof, ⟨cKs, hcKs, fun d hd => ?_⟩, hKsRO⟩,
    ⟨ks18ProofSpoiled_length_eq, ks18_spoiled_none, hSpReset, ⟨cSp, hcSp, fun d hd => ?_⟩,
      ((hSpAfter cSp (Nat.le_refl cSp)).2.2 hSpNotOk).2, hSpRO⟩,
    ⟨hSatUniv, ⟨hSBReset, ⟨cSB, hcSB, fun d hd => ?_⟩, ((hSBAfter cSB (Nat.le_refl cSB)).2.2 hSBNotOk).2, hSBRO⟩⟩,
    ⟨hOobReset, ⟨cOob, hcOob, fun d hd => ?_⟩, ((hOobAfter cOob (Nat.le_refl cOob)).2.2 hOobNotOk).2, hOobRO,
      hV64Reset, ⟨cV64, hcV64, fun d hd => ?_⟩, ((hV64After cV64 (Nat.le_refl cV64)).2.2 hV64NotOk).2, hV64RO⟩⟩
  · have h := hKsAfter d hd
    exact ⟨h.1, (h.2.1 ⟨⟨by rw [hKsNC]; decide, by rw [hKsNC]; decide⟩, by rw [hKsForm, hKsProof]; exact ks18_check_ok⟩).1⟩
  · have h := hSpAfter d hd
    exact ⟨h.1, (h.2.2 hSpNotOk).1⟩
  · have h := hSBAfter d hd
    exact ⟨h.1, (h.2.2 hSBNotOk).1⟩
  · have h := hOobAfter d hd
    exact ⟨h.1, (h.2.2 hOobNotOk).1⟩
  · have h := hV64After d hd
    exact ⟨h.1, (h.2.2 hV64NotOk).1⟩

end PhysProofSystem.ResolutionCore64
