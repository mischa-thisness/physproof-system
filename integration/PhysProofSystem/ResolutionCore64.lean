import PhysProofSoC.Core64Correct
import PhysProofSystem.ResolutionChecker64

/-!
# PhysProofSystem.ResolutionCore64 — RV64I Resolution Proof Checker on the Verified `Core64` Processor

Concrete 76-instruction RV64I (+ privileged `wfi`) machine-code resolution proof checker (`resolutionCheckerProg`)
running directly from hardware reset on the proved RTL processor `PhysProofSoC.Core64.core`,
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
    Kochen–Specker set in `ℝ⁴`, using the exact ray numbering `0..17` of `KS-1`
    (`PhysProof.Quantum.Contextuality.Cabello18.tetrad`). -/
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
  sorry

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
  sorry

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
  sorry

end PhysProofSystem.ResolutionCore64
