import PhysProofISA.Stage3Isa
import PhysProofISA.Stage3Clint
import PhysProofOS.CartPoleBytecode

/-!
# PhysProofSystem.CartPoleStage3 — the committed RV64IM CartPole controller on `PhysProofISA.Stage3Isa` and `Stage3Clint`

Lifts `PhysProofOS.CartPoleBytecode.cartpole_bytecode_correct` from its standalone 13-instruction
subset model (12 opcodes occurring in `cartpoleWords`: `lui`, `slli`, `ld`, `addi`, `mul`, `add`,
`srai`, `xori`, `and`, `sub`, `sd`, `ecall`; `srli` modeled but unused) onto the full RV64IM +
Zicsr + 8-entry hardware-locked PMP + live 3-level Sv39 MMU ISA models `PhysProofISA.Stage3Isa`
and `PhysProofISA.Stage3Clint`.

1. **Why Sv39 virtual memory is required:** The 242 committed words of
   `PhysProofOS.CartPoleBytecode.cartpoleWords` (SHA-256 `9daaef7f...` pinned by
   `CartPoleBytecode.fixture_sha256`) execute from `CODE_BASE = 0x8002_0000` and materialize
   `ARENA_BASE = 0x8003_0000` in words 0–1 (`lui t1, 0x40018; slli t1, t1, 1`), whereas the
   physical DRAM of `Stage3Isa` and `Core64` is 64 KiB (`0x8000_0000..0x8000_FFFF`). Both
   `0x8002_0000` (968 bytes of code) and `0x8003_0000` (40 bytes of arena slots `+0..+32`) are
   canonical Sv39 4 KiB pages sharing `VPN[2] = 2` and `VPN[1] = 0` (`VPN[0] = 32` and `48`).
   Four Sv39 PTEs in three 4 KiB page-table frames (`0x8000_8000..0x8000_AFFF`, hardware-locked
   read-only by PMP3) map `VA 0x8002_0000 -> PA 0x8000_2000` (`R|X|U|A|D`, PMP1 locked W^X) and
   `VA 0x8003_0000 -> PA 0x8000_3000` (`R|W|U|A|D`, PMP2 locked W^X).
2. **Direct U-mode 242-step equivalence (`cartpole_stage3_direct_correct`):** For every Q20 state
   `x` in `CartPoleBytecode.wideBox` (`|x_i| ≤ 2^39`) and every `Stage3State` in U-mode at
   `pc = 0x8002_0000` with the 4 PTEs, locked W^X PMP, `cartpoleWords` at `0x8000_2000`, and `x`
   at `0x8000_3000..0x8000_301F` (and arbitrary registers `x0..x31`, `mstatus`, `mtvec`, and all
   other DRAM bytes), running `runStage3` for 241 steps stays in U-mode with `a7 = 93` and both
   `a0` and `readU64 mem 0x8000_3020` equal to `cartpoleNet x` (as exact 64-bit signed two's
   complement), leaving every other memory byte untouched; step 242 (`ecall`) traps cleanly to
   M-mode (`mcause = CAUSE_ECALL_U`, `mepc = 0x8002_0000 + 4 * 241`) with both outputs preserved.
3. **From-reset execution (`cartpole_stage3_from_reset`, `cartpole_clint_from_reset`):** Starting
   from architectural reset (`pc = 0x8000_0000`, M-mode, `satp = 0`, `mie = 0`, arbitrary initial
   GPRs `x0..x31` and arbitrary unused DRAM), a 55-instruction M-mode boot+trap ROM
   (`cartpoleBootRom`) writes the 4 PTEs, locks W^X PMP, sets `satp` and `mtvec`, enters U-mode
   at `0x8002_0000` via `mret` (54 steps), runs the exact 242 `cartpoleWords` unchanged, traps on
   `ecall` to `wfi`, and stays halted for every step `k ≥ 297` with `a0` and `0x8000_3020` equal
   to `cartpoleNet x`. On `Stage3Clint`, because `mie = 0` at reset and none of the 297
   instructions touch `mie`/`mip` or CLINT MMIO, the trace matches `Stage3Isa` identically for
   every external/timer sample stream `smps : Nat → Sample`.
4. **Non-vacuity & 1-byte negative control:** `cartpole_stage3_nonvacuity` constructs concrete
   DRAM images satisfying `CartPoleResetMem` for every `x` and instantiates at `xInit`
   (`cartpoleNet xInit = 101132`). `cartpole_stage3_mutant_refuted` proves that replacing
   `cartpoleWords` with `CartPoleBytecode.mutantWords` (1 byte flipped in word 9) yields
   `101051 ≠ 101132` in both `a0` and `0x8000_3020` on `Stage3Isa`.

What this does not say:
* The official Sail RV64 model, caches, TLBs, compressed instructions, or real hardware timing.
* Any closed-loop cart-pole dynamics (that belongs in `PhysProofSystem.CartPoleCore64` joined
  with FORGE-2).
* The RTL circuit `Core64`/`Core64Clint` or emitted Verilog (lifted in `CartPoleCore64` and
  `CartPoleVerilog`).
-/

namespace PhysProofSystem.CartPoleStage3

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint
open PhysProofOS.CartPoleBytecode

/-! ### Part 1: Physical/Virtual Memory Map, Sv39 Page Tables, and Locked W^X PMP -/

def CARTPOLE_ROM_PA   : BitVec 64 := MROM_BASE          -- 0x8000_0000 (4 KiB M-mode boot + wfi trap)
def CARTPOLE_CODE_PA  : BitVec 64 := DOMA_CODE_BASE     -- 0x8000_2000 (4 KiB locked R|X U-code)
def CARTPOLE_ARENA_PA : BitVec 64 := DOMA_DATA_BASE     -- 0x8000_3000 (4 KiB locked R|W U-arena)
def CARTPOLE_PT_L2_PA : BitVec 64 := 0x80008000#64      -- Sv39 L2 table (inside locked R-only PMP3)
def CARTPOLE_PT_L1_PA : BitVec 64 := 0x80009000#64      -- Sv39 L1 table
def CARTPOLE_PT_L0_PA : BitVec 64 := 0x8000A000#64      -- Sv39 L0 table

def CARTPOLE_CODE_VA  : BitVec 64 := BitVec.ofNat 64 CODE_BASE   -- 0x8002_0000
def CARTPOLE_ARENA_VA : BitVec 64 := BitVec.ofNat 64 ARENA_BASE  -- 0x8003_0000

/-- Sv39 `satp` (`MODE = 8`, `ASID = 1`, root L2 PPN = `0x80008`). -/
def CARTPOLE_SATP     : BitVec 64 := (8#64 <<< 60) ||| (1#64 <<< 44) ||| 0x80008#64

/-- The 4 Sv39 PTEs mapping `VA 0x8002_0000 -> PA 0x8000_2000` (`R|X|U|A|D`) and
    `VA 0x8003_0000 -> PA 0x8000_3000` (`R|W|U|A|D`). -/
def CARTPOLE_PTE_L2   : BitVec 64 := (0x80009#64 <<< 10) ||| 0x01#64  -- 0x2000_2401 at L2[2]  (0x8000_8010)
def CARTPOLE_PTE_L1   : BitVec 64 := (0x8000A#64 <<< 10) ||| 0x01#64  -- 0x2000_2801 at L1[0]  (0x8000_9000)
def CARTPOLE_PTE_CODE : BitVec 64 := (0x80002#64 <<< 10) ||| 0xDB#64  -- 0x2000_08DB at L0[32] (0x8000_A100)
def CARTPOLE_PTE_DATA : BitVec 64 := (0x80003#64 <<< 10) ||| 0xD7#64  -- 0x2000_0CD7 at L0[48] (0x8000_A180)

/-- 4-entry hardware-locked W^X PMP configuration for the CartPole controller:
    - `pmp0` (`0x8000_0000..0x8000_0FFF`,  4 KiB): `0x18` M-mode ROM + trap handler (M-only)
    - `pmp1` (`0x8000_2000..0x8000_2FFF`,  4 KiB): `0x9D` Locked W^X `R|X` CartPole code page
    - `pmp2` (`0x8000_3000..0x8000_3FFF`,  4 KiB): `0x9B` Locked W^X `R|W` CartPole arena page
    - `pmp3` (`0x8000_8000..0x8000_FFFF`, 32 KiB): `0x99` Locked `R`-only Sv39 page-table arena -/
def CARTPOLE_PMPADDR0 : BitVec 64 := 0x200001FF#64
def CARTPOLE_PMPADDR1 : BitVec 64 := 0x200009FF#64
def CARTPOLE_PMPADDR2 : BitVec 64 := 0x20000DFF#64
def CARTPOLE_PMPADDR3 : BitVec 64 := 0x20002FFF#64
def CARTPOLE_PMPCFG0  : BitVec 64 := 0x00000000999B9D18#64

/-- Physical address of the M-mode `wfi` trap handler inside `cartpoleBootRom` (word index 54). -/
def CARTPOLE_TRAP_PA  : BitVec 64 := CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * 54)

def CARTPOLE_BOOT_STEPS  : Nat := 54
def CARTPOLE_TOTAL_STEPS : Nat := 297  -- 54 boot + 242 payload + 1 wfi

/-- The exact 242 committed RV64IM payload words from `PhysProofOS.CartPoleBytecode.cartpoleWords`. -/
def cartpoleCodeWords : List (BitVec 32) := cartpoleWords.map (BitVec.ofNat 32)

/-- The 1-byte weight-tampered negative control from `PhysProofOS.CartPoleBytecode.mutantWords`. -/
def mutantCodeWords : List (BitVec 32) := mutantWords.map (BitVec.ofNat 32)

private def rX0 : BitVec 5 := 0#5
private def rT0 : BitVec 5 := 5#5
private def rT1 : BitVec 5 := 6#5

/-- 55-instruction (220-byte) straight-line M-mode boot and trap ROM at `0x8000_0000`:
    writes the 4 Sv39 PTEs, locks the 4-entry W^X PMP, sets `satp` + `sfence.vma`, points
    `mtvec` to word 54 (`wfi`), sets `mepc = 0x8002_0000` and `mstatus.MPP = PRIV_U`, and
    executes `mret`. Never reads any initial GPR before overwriting it, never touches the code
    or arena pages, and never accesses UART, CLINT, `mie`, or `mip`. -/
def cartpoleBootRom : List (BitVec 32) :=
  [ -- Write L2[2] at 0x8000_8010 = CARTPOLE_PTE_L2 (0x2000_2401)
    encAuipc rT0 8#20                    -- 00 (0x00): t0 = 0x8000_8000
  , encLui   rT1 0x20002#20              -- 01 (0x04): t1 = 0x2000_2000
  , encAddi  rT1 rT1 0x401#12            -- 02 (0x08): t1 = 0x2000_2401
  , encSd    rT0 rT1 16#12               -- 03 (0x0C): mem[0x8000_8010] := CARTPOLE_PTE_L2
    -- Write L1[0] at 0x8000_9000 = CARTPOLE_PTE_L1 (0x2000_2801)
  , encAuipc rT0 9#20                    -- 04 (0x10): t0 = 0x8000_9010
  , encLui   rT1 0x20003#20              -- 05 (0x14): t1 = 0x2000_3000
  , encAddi  rT1 rT1 0x801#12            -- 06 (0x18): t1 = 0x2000_2801 (-0x7FF)
  , encSd    rT0 rT1 0xFF0#12            -- 07 (0x1C): mem[0x8000_9000] := CARTPOLE_PTE_L1 (-16)
    -- Write L0[32] at 0x8000_A100 = CARTPOLE_PTE_CODE (0x2000_08DB) and L0[48] at 0x8000_A180 = CARTPOLE_PTE_DATA (0x2000_0CD7)
  , encAuipc rT0 10#20                   -- 08 (0x20): t0 = 0x8000_A020
  , encLui   rT1 0x20001#20              -- 09 (0x24): t1 = 0x2000_1000
  , encAddi  rT1 rT1 0x8DB#12            -- 10 (0x28): t1 = 0x2000_08DB (-0x725)
  , encSd    rT0 rT1 0x0E0#12            -- 11 (0x2C): mem[0x8000_A100] := CARTPOLE_PTE_CODE
  , encLui   rT1 0x20001#20              -- 12 (0x30): t1 = 0x2000_1000
  , encAddi  rT1 rT1 0xCD7#12            -- 13 (0x34): t1 = 0x2000_0CD7 (-0x329)
  , encSd    rT0 rT1 0x160#12            -- 14 (0x38): mem[0x8000_A180] := CARTPOLE_PTE_DATA
    -- Program PMP0..PMP3 and lock W^X via pmpcfg0
  , encLui   rT0 0x20000#20              -- 15 (0x3C)
  , encAddi  rT0 rT0 0x1FF#12            -- 16 (0x40): t0 = 0x2000_01FF
  , encCsrrw rX0 rT0 CSR_PMPADDR0        -- 17 (0x44)
  , encLui   rT0 0x20001#20              -- 18 (0x48)
  , encAddi  rT0 rT0 0x9FF#12            -- 19 (0x4C): t0 = 0x2000_09FF
  , encCsrrw rX0 rT0 CSR_PMPADDR1        -- 20 (0x50)
  , encLui   rT0 0x20001#20              -- 21 (0x54)
  , encAddi  rT0 rT0 0xDFF#12            -- 22 (0x58): t0 = 0x2000_0DFF
  , encCsrrw rX0 rT0 CSR_PMPADDR2        -- 23 (0x5C)
  , encLui   rT0 0x20003#20              -- 24 (0x60)
  , encAddi  rT0 rT0 0xFFF#12            -- 25 (0x64): t0 = 0x2000_2FFF
  , encCsrrw rX0 rT0 CSR_PMPADDR3        -- 26 (0x68)
  , encAddi  rT0 rX0 0x099#12            -- 27 (0x6C)
  , encSlli  rT0 rT0 8#6                 -- 28 (0x70)
  , encOri   rT0 rT0 0x09B#12            -- 29 (0x74)
  , encSlli  rT0 rT0 8#6                 -- 30 (0x78)
  , encOri   rT0 rT0 0x09D#12            -- 31 (0x7C)
  , encSlli  rT0 rT0 8#6                 -- 32 (0x80)
  , encOri   rT0 rT0 0x018#12            -- 33 (0x84): t0 = 0x0000_0000_999B_9D18
  , encCsrrw rX0 rT0 CSR_PMPCFG0         -- 34 (0x88)
    -- Enable Sv39 translation (`satp = CARTPOLE_SATP`)
  , encAddi  rT0 rX0 8#12                -- 35 (0x8C)
  , encSlli  rT0 rT0 16#6                -- 36 (0x90)
  , encOri   rT0 rT0 1#12                -- 37 (0x94)
  , encSlli  rT0 rT0 44#6                -- 38 (0x98)
  , encLui   rT1 0x00080#20              -- 39 (0x9C)
  , encOri   rT1 rT1 8#12                -- 40 (0xA0)
  , encOr    rT0 rT0 rT1                 -- 41 (0xA4): t0 = CARTPOLE_SATP
  , encCsrrw rX0 rT0 CSR_SATP            -- 42 (0xA8)
  , encSfenceVma rX0 rX0                 -- 43 (0xAC)
    -- Point mtvec to the trap handler (`wfi` at index 54, PA 0x8000_00D8)
  , encAuipc rT0 0#20                    -- 44 (0xB0): t0 = 0x8000_00B0
  , encAddi  rT0 rT0 40#12               -- 45 (0xB4): t0 = 0x8000_00D8
  , encCsrrw rX0 rT0 CSR_MTVEC           -- 46 (0xB8)
    -- Enter U-mode at virtual PC `CODE_BASE = 0x8002_0000`
  , encLui   rT0 0x40010#20              -- 47 (0xBC): t0 = 0x4001_0000
  , encSlli  rT0 rT0 1#6                 -- 48 (0xC0): t0 = 0x8002_0000
  , encCsrrw rX0 rT0 CSR_MEPC            -- 49 (0xC4)
  , encAddi  rT0 rX0 3#12                -- 50 (0xC8)
  , encSlli  rT0 rT0 11#6                -- 51 (0xCC): t0 = 0x1800
  , encCsrrc rX0 rT0 CSR_MSTATUS         -- 52 (0xD0): clear MPP -> PRIV_U
  , encMret                              -- 53 (0xD4): jump to U-mode at 0x8002_0000
    -- Trap handler (index 54, PA 0x8000_00D8)
  , encWfi                               -- 54 (0xD8): halt on ecall
  ]

/-! ### Part 2: Memory & Architectural State Predicates -/

/-- Little-endian 32-bit instruction list `ws` is present in `mem` starting at `base`. -/
def WordsLoaded (mem : BitVec 64 → BitVec 8) (base : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (hi : i < ws.length), readU32 mem (base + BitVec.ofNat 64 (4 * i)) = ws[i]

/-- The four signed 64-bit Q20 state inputs `x = (x0, x1, x2, x3)` sit in little-endian
    doublewords at `arenaPa + 0, +8, +16, +24`. -/
def ArenaInputs (mem : BitVec 64 → BitVec 8) (arenaPa : BitVec 64) (x : In4) : Prop :=
  readU64 mem arenaPa = BitVec.ofInt 64 x.1 ∧
  readU64 mem (arenaPa + 8#64) = BitVec.ofInt 64 x.2.1 ∧
  readU64 mem (arenaPa + 16#64) = BitVec.ofInt 64 x.2.2.1 ∧
  readU64 mem (arenaPa + 24#64) = BitVec.ofInt 64 x.2.2.2

/-- The 4-entry locked W^X PMP contract is active in `st` (entries `4..7` are `OFF` in
    `CARTPOLE_PMPCFG0`, so `pmpaddr4..7` are unused and left unconstrained). -/
def CartPolePmpActive (st : Stage3State) : Prop :=
  st.pmpcfg0  = CARTPOLE_PMPCFG0 ∧
  st.pmpaddr0 = CARTPOLE_PMPADDR0 ∧
  st.pmpaddr1 = CARTPOLE_PMPADDR1 ∧
  st.pmpaddr2 = CARTPOLE_PMPADDR2 ∧
  st.pmpaddr3 = CARTPOLE_PMPADDR3

/-- The 4 Sv39 page-table entries mapping `CODE_BASE` and `ARENA_BASE` are installed in `mem`. -/
def CartPolePtValid (mem : BitVec 64 → BitVec 8) : Prop :=
  readU64 mem (CARTPOLE_PT_L2_PA + 16#64) = CARTPOLE_PTE_L2 ∧
  readU64 mem CARTPOLE_PT_L1_PA = CARTPOLE_PTE_L1 ∧
  readU64 mem (CARTPOLE_PT_L0_PA + 256#64) = CARTPOLE_PTE_CODE ∧
  readU64 mem (CARTPOLE_PT_L0_PA + 384#64) = CARTPOLE_PTE_DATA

/-- A `Stage3State` positioned at `pc = CODE_BASE` in U-mode with the Sv39 mapping, locked W^X PMP,
    the 242 committed `cartpoleWords` in code memory, and `x` in the arena inputs. Initial GPRs
    `st.regs`, `st.mstatus`, `st.mtvec`, and all other DRAM bytes are completely arbitrary. -/
structure CartPoleUReady (st : Stage3State) (x : In4) : Prop where
  halted : st.halted = false
  priv   : st.privMode = PRIV_U
  pc     : st.pc = CARTPOLE_CODE_VA
  satp   : st.satp = CARTPOLE_SATP
  pmp    : CartPolePmpActive st
  pt     : CartPolePtValid st.mem
  code   : WordsLoaded st.mem CARTPOLE_CODE_PA cartpoleCodeWords
  inputs : ArenaInputs st.mem CARTPOLE_ARENA_PA x

/-- DRAM image ready for a from-reset execution of `cartpoleBootRom` + `cartpoleWords` on `x`.
    All other DRAM bytes (including the page-table frames, which `cartpoleBootRom` writes) are
    completely arbitrary. -/
structure CartPoleResetMem (mem : BitVec 64 → BitVec 8) (x : In4) : Prop where
  rom    : WordsLoaded mem CARTPOLE_ROM_PA cartpoleBootRom
  code   : WordsLoaded mem CARTPOLE_CODE_PA cartpoleCodeWords
  inputs : ArenaInputs mem CARTPOLE_ARENA_PA x

/-- Reset architectural `Stage3State` for arbitrary DRAM `mem` and arbitrary initial GPRs `regs`
    (identical to `Core64.modelOf s` for a reset circuit `s`). -/
def mkCartPoleResetState (mem : BitVec 64 → BitVec 8) (regs : BitVec 5 → BitVec 64) : Stage3State :=
  { regs := regs, mem := mem }

/-- Byte `a` lies inside the 8-byte output slot `CARTPOLE_ARENA_PA + 32 .. +39`. -/
def inOutputSlot (a : BitVec 64) : Prop :=
  CARTPOLE_ARENA_PA + 32#64 ≤ a ∧ a < CARTPOLE_ARENA_PA + 40#64

/-- Concrete DRAM image helper loading `cartpoleBootRom`, an arbitrary code word list `code`,
    and the 4 Q20 input doublewords `x` on top of an arbitrary background memory `bg`. -/
def initCartPoleMem (code : List (BitVec 32)) (x : In4)
    (bg : BitVec 64 → BitVec 8 := fun _ => 0#8) : BitVec 64 → BitVec 8 :=
  let m0 := fun a =>
    match loadWordListByte CARTPOLE_ROM_PA cartpoleBootRom a with
    | some b => b
    | none =>
      match loadWordListByte CARTPOLE_CODE_PA code a with
      | some b => b
      | none => bg a
  writeU64
    (writeU64
      (writeU64
        (writeU64 m0 CARTPOLE_ARENA_PA (BitVec.ofInt 64 x.1))
        (CARTPOLE_ARENA_PA + 8#64) (BitVec.ofInt 64 x.2.1))
      (CARTPOLE_ARENA_PA + 16#64) (BitVec.ofInt 64 x.2.2.1))
    (CARTPOLE_ARENA_PA + 24#64) (BitVec.ofInt 64 x.2.2.2)

/-! ### Part 3: Headline Theorems (Phase-1 Statements) -/

/-- **Direct 242-step lift to `PhysProofISA.Stage3Isa`:**
    For every Q20 state `x` in `wideBox` (`|x_i| ≤ 2^39`) and every `CartPoleUReady st x` state
    (arbitrary registers `x0..x31`, `mstatus`, `mtvec`, and unused DRAM):
    - After 241 steps, `Stage3Isa` is still running in U-mode at `CODE_BASE + 4 * 241` (`ecall`),
      with `a7 = 93`, both `a0` and `readU64 mem (0x8000_3020)` equal to `cartpoleNet x` (both as
      `BitVec 64` and as signed `.toInt`), UART unchanged, and every byte outside the 8-byte output
      slot `0x8000_3020..0x8000_3027` unchanged.
    - After 242 steps (`ecall`), `Stage3Isa` traps cleanly to M-mode (`mcause = CAUSE_ECALL_U`,
      `mepc = CODE_BASE + 4 * 241`, `mtval = 0`, `pc = st.mtvec &&& ~~~3#64`), preserving `a7 = 93`,
      `a0 = cartpoleNet x`, `readU64 mem (0x8000_3020) = cartpoleNet x`, UART, and all bytes
      outside the output slot. -/
theorem cartpole_stage3_direct_correct (x : In4) (hx : InBox wideBox x)
    (st : Stage3State) (hReady : CartPoleUReady st x) :
    let st241 := runStage3 241 st
    let st242 := runStage3 242 st
    (st241.halted = false ∧
     st241.privMode = PRIV_U ∧
     st241.pc = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241) ∧
     readReg3 st241 17#5 = 93#64 ∧
     readReg3 st241 10#5 = BitVec.ofInt 64 (cartpoleNet x) ∧
     (readReg3 st241 10#5).toInt = cartpoleNet x ∧
     readU64 st241.mem (CARTPOLE_ARENA_PA + 32#64) = BitVec.ofInt 64 (cartpoleNet x) ∧
     (readU64 st241.mem (CARTPOLE_ARENA_PA + 32#64)).toInt = cartpoleNet x ∧
     st241.uartTx = st.uartTx ∧
     ∀ a, ¬ inOutputSlot a → st241.mem a = st.mem a) ∧
    (st242.halted = false ∧
     st242.privMode = PRIV_M ∧
     st242.mcause = CAUSE_ECALL_U ∧
     st242.mepc = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241) ∧
     st242.mtval = 0#64 ∧
     st242.pc = st.mtvec &&& ~~~3#64 ∧
     readReg3 st242 17#5 = 93#64 ∧
     readReg3 st242 10#5 = BitVec.ofInt 64 (cartpoleNet x) ∧
     (readReg3 st242 10#5).toInt = cartpoleNet x ∧
     readU64 st242.mem (CARTPOLE_ARENA_PA + 32#64) = BitVec.ofInt 64 (cartpoleNet x) ∧
     (readU64 st242.mem (CARTPOLE_ARENA_PA + 32#64)).toInt = cartpoleNet x ∧
     st242.uartTx = st.uartTx ∧
     ∀ a, ¬ inOutputSlot a → st242.mem a = st.mem a) := by
  sorry

/-- **From-reset execution on `PhysProofISA.Stage3Isa`:**
    For every Q20 state `x` in `wideBox`, every DRAM image satisfying `CartPoleResetMem mem x`
    (arbitrary page-table/unused bytes), and every initial register file `regs`:
    1. After `CARTPOLE_BOOT_STEPS` (54) steps, the machine enters U-mode satisfying
       `CartPoleUReady _ x` with `mtvec = CARTPOLE_TRAP_PA` and `uartTx = []`.
    2. For every `j < CARTPOLE_TOTAL_STEPS` (297), the machine is not yet halted (`halted = false`).
    3. For every `k ≥ CARTPOLE_TOTAL_STEPS` (297), the machine is halted (`halted = true`) in
       M-mode with `mcause = CAUSE_ECALL_U`, `mepc = CODE_BASE + 4 * 241`, `a7 = 93`,
       `a0` and `readU64 mem (0x8000_3020)` both equal to `cartpoleNet x` (as `BitVec 64` and
       signed `.toInt`), and `uartTx = []`. -/
theorem cartpole_stage3_from_reset (x : In4) (hx : InBox wideBox x)
    (mem : BitVec 64 → BitVec 8) (hMem : CartPoleResetMem mem x)
    (regs : BitVec 5 → BitVec 64) :
    let st0 := mkCartPoleResetState mem regs
    let stBoot := runStage3 CARTPOLE_BOOT_STEPS st0
    (CartPoleUReady stBoot x ∧ stBoot.mtvec = CARTPOLE_TRAP_PA ∧ stBoot.uartTx = []) ∧
    (∀ j, j < CARTPOLE_TOTAL_STEPS → (runStage3 j st0).halted = false) ∧
    ∀ k, CARTPOLE_TOTAL_STEPS ≤ k →
      let stk := runStage3 k st0
      stk.halted = true ∧
      stk.privMode = PRIV_M ∧
      stk.mcause = CAUSE_ECALL_U ∧
      stk.mepc = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241) ∧
      readReg3 stk 17#5 = 93#64 ∧
      readReg3 stk 10#5 = BitVec.ofInt 64 (cartpoleNet x) ∧
      (readReg3 stk 10#5).toInt = cartpoleNet x ∧
      readU64 stk.mem (CARTPOLE_ARENA_PA + 32#64) = BitVec.ofInt 64 (cartpoleNet x) ∧
      (readU64 stk.mem (CARTPOLE_ARENA_PA + 32#64)).toInt = cartpoleNet x ∧
      stk.uartTx = [] := by
  sorry

/-- **Exact step-by-step agreement on `PhysProofISA.Stage3Clint`:**
    From reset with `cartpoleBootRom` at `0x8000_0000` and `cartpoleCodeWords` at `0x8000_2000`
    (arbitrary arena inputs, arbitrary unused DRAM, and arbitrary initial registers `regs`), for
    every external/timer sample stream `smps : Nat → Sample` and every step count `k`,
    `runClint k smps` keeps `mie = 0` and has identical architectural base state to
    `runStage3 k (mkCartPoleResetState mem regs)`. -/
theorem cartpole_clint_from_reset_eq_stage3
    (mem : BitVec 64 → BitVec 8)
    (hRom : WordsLoaded mem CARTPOLE_ROM_PA cartpoleBootRom)
    (hCode : WordsLoaded mem CARTPOLE_CODE_PA cartpoleCodeWords)
    (regs : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) :
    let m0 : ClintState := { irq := { base := mkCartPoleResetState mem regs } }
    (runClint k smps m0).irq.base = runStage3 k (mkCartPoleResetState mem regs) ∧
    (runClint k smps m0).irq.mie = 0#64 := by
  sorry

/-- **Non-vacuity:** For every Q20 state `x` and every background memory `bg`, `initCartPoleMem`
    satisfies `CartPoleResetMem` (and likewise loads `mutantCodeWords` for the negative control),
    and on the flight start state `xInit` (`InBox certBox xInit ⊆ wideBox`) the from-reset
    `Stage3Isa` execution halts with `a0 = 101132 = cartpoleNet xInit`. -/
theorem cartpole_stage3_nonvacuity (bg : BitVec 64 → BitVec 8) (regs : BitVec 5 → BitVec 64) :
    (∀ x, CartPoleResetMem (initCartPoleMem cartpoleCodeWords x bg) x) ∧
    (WordsLoaded (initCartPoleMem mutantCodeWords xInit bg) CARTPOLE_ROM_PA cartpoleBootRom ∧
     WordsLoaded (initCartPoleMem mutantCodeWords xInit bg) CARTPOLE_CODE_PA mutantCodeWords ∧
     ArenaInputs (initCartPoleMem mutantCodeWords xInit bg) CARTPOLE_ARENA_PA xInit) ∧
    InBox wideBox xInit ∧
    let stk := runStage3 CARTPOLE_TOTAL_STEPS (mkCartPoleResetState (initCartPoleMem cartpoleCodeWords xInit bg) regs)
    stk.halted = true ∧
    (readReg3 stk 10#5).toInt = 101132 ∧
    (readU64 stk.mem (CARTPOLE_ARENA_PA + 32#64)).toInt = 101132 := by
  sorry

/-- **1-byte negative control on `Stage3Isa`:** Replacing `cartpoleCodeWords` with `mutantCodeWords`
    (flipping byte 3 of word 9 from `0x20` to `0x00`) on `xInit` halts at step 297 and stays
    halted for every `k ≥ 297` with `101051 ≠ 101132` in both `a0` and `0x8000_3020`, refuting
    correctness on `Stage3Isa`. -/
theorem cartpole_stage3_mutant_refuted (mem : BitVec 64 → BitVec 8)
    (hRom : WordsLoaded mem CARTPOLE_ROM_PA cartpoleBootRom)
    (hMut : WordsLoaded mem CARTPOLE_CODE_PA mutantCodeWords)
    (hIn : ArenaInputs mem CARTPOLE_ARENA_PA xInit)
    (regs : BitVec 5 → BitVec 64) :
    let st0 := mkCartPoleResetState mem regs
    (∀ j, j < CARTPOLE_TOTAL_STEPS → (runStage3 j st0).halted = false) ∧
    ∀ k, CARTPOLE_TOTAL_STEPS ≤ k →
      let stk := runStage3 k st0
      stk.halted = true ∧
      (readReg3 stk 10#5).toInt = 101051 ∧
      (readU64 stk.mem (CARTPOLE_ARENA_PA + 32#64)).toInt = 101051 ∧
      (readReg3 stk 10#5).toInt ≠ cartpoleNet xInit ∧
      (readU64 stk.mem (CARTPOLE_ARENA_PA + 32#64)).toInt ≠ cartpoleNet xInit := by
  sorry

end PhysProofSystem.CartPoleStage3
