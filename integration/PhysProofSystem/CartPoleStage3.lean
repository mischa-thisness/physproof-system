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
3. **From-reset execution (`cartpole_stage3_from_reset`, `cartpole_clint_from_reset_eq_stage3`):** Starting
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

/-! ### Part 2.5: Private Proof Infrastructure (BitVec/Int Bridge, Sv39/PMP, Payload Bisimulation, Boot Verifier) -/

private theorem ofInt64_toNat (x : Int) : (BitVec.ofInt 64 x).toNat = toU x := by
  rw [BitVec.toNat_ofInt]; rfl

private theorem ofInt64_toInt (x : Int) : (BitVec.ofInt 64 x).toInt = wrap x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def, wrap]
  have h1 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  have h2 : (((2 ^ 64 : Nat) + 1) / 2 : Nat) = 9223372036854775808 := by decide
  have hmod1 := Int.emod_nonneg x (by decide : (18446744073709551616 : Int) ≠ 0)
  have hmod2 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 18446744073709551616)
  have hshift : (x + 9223372036854775808) % 18446744073709551616 =
      if x % 18446744073709551616 < 9223372036854775808 then
        x % 18446744073709551616 + 9223372036854775808
      else
        x % 18446744073709551616 - 9223372036854775808 := by
    have heq := Int.add_emod x 9223372036854775808 18446744073709551616
    have h9 : (9223372036854775808 : Int) % 18446744073709551616 = 9223372036854775808 := by decide
    rw [h9] at heq; rw [heq]; split <;> omega
  rw [h1, hshift]
  have h2' : ((18446744073709551616 : Int) + 1) / 2 = 9223372036854775808 := by decide
  rw [h2']; split <;> omega

private theorem ofInt64_sub (a b : Int) : BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem wrap_of_inRange {x : Int} (h : InRange x) : wrap x = x := by
  unfold InRange at h; unfold wrap; omega

private theorem toInt_ofInt64_of_inRange {x : Int} (h : InRange x) : (BitVec.ofInt 64 x).toInt = x := by
  rw [ofInt64_toInt, wrap_of_inRange h]

private theorem ofInt64_wrap (x : Int) : BitVec.ofInt 64 (wrap x) = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toInt_eq
  rw [ofInt64_toInt, ofInt64_toInt]
  have h1 := Int.emod_nonneg (x + 9223372036854775808) (by decide : (18446744073709551616 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos (x + 9223372036854775808) (by decide : (0 : Int) < 18446744073709551616)
  unfold wrap; omega

private theorem ofInt64_ofU {n : Nat} (hn : n < 18446744073709551616) :
    BitVec.ofInt 64 (ofU n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [ofInt64_toNat, BitVec.toNat_ofNat]
  unfold toU ofU
  have h2 : 2 ^ 64 = 18446744073709551616 := by decide
  rw [h2, Nat.mod_eq_of_lt hn]; split <;> omega

private theorem toU_lt (x : Int) : toU x < 2 ^ 64 := by
  rw [← ofInt64_toNat]; exact (BitVec.ofInt 64 x).isLt

private theorem ofInt64_bitAnd (a b : Int) :
    BitVec.ofInt 64 (bitAnd a b) = BitVec.ofInt 64 a &&& BitVec.ofInt 64 b := by
  unfold bitAnd
  have hlt : toU a &&& toU b < 2 ^ 64 := Nat.and_lt_two_pow (toU a) (toU_lt b)
  rw [ofInt64_ofU hlt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_and, ofInt64_toNat, ofInt64_toNat]

private theorem ofInt64_bitXor (a b : Int) :
    BitVec.ofInt 64 (bitXor a b) = BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b := by
  unfold bitXor
  have hlt : toU a ^^^ toU b < 2 ^ 64 := Nat.xor_lt_two_pow (toU_lt a) (toU_lt b)
  rw [ofInt64_ofU hlt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_xor, ofInt64_toNat, ofInt64_toNat]

private theorem ofInt64_sll (a : Int) (k : Nat) :
    BitVec.ofInt 64 (a * 2 ^ k) = BitVec.ofInt 64 a <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [ofInt64_toNat, BitVec.toNat_shiftLeft, ofInt64_toNat]
  unfold toU
  have h2 : (a % 18446744073709551616 * (2 : Int) ^ k) % 18446744073709551616 =
      (a * (2 : Int) ^ k) % 18446744073709551616 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [← h2]
  have hnn : 0 ≤ a % 18446744073709551616 := Int.emod_nonneg a (by decide)
  have hcast : ((a % 18446744073709551616).toNat : Int) = a % 18446744073709551616 :=
    Int.toNat_of_nonneg hnn
  have hpow : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
  have h64 : (18446744073709551616 : Int) = ((2 ^ 64 : Nat) : Int) := by decide
  rw [← hcast, ← hpow, h64, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast, Nat.shiftLeft_eq]
  rw [← h64, Int.toNat_natCast]

private theorem ofInt64_srl (a : Int) (k : Nat) :
    BitVec.ofInt 64 (ofU (toU a >>> k)) = BitVec.ofInt 64 a >>> k := by
  have hlt : toU a >>> k < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (toU_lt a)
  rw [ofInt64_ofU hlt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_ushiftRight, ofInt64_toNat]

private theorem ofInt64_sra (a : Int) (k : Nat) :
    BitVec.ofInt 64 (wrap a / 2 ^ k) = BitVec.sshiftRight (BitVec.ofInt 64 a) k := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, ofInt64_toInt, ofInt64_toInt]
  have hpos : (0 : Int) < (2 : Int) ^ k := Int.pow_pos (by decide)
  have h1le : (1 : Int) ≤ (2 : Int) ^ k := by omega
  have hw := ofInt64_toInt a
  have hlo : -9223372036854775808 ≤ wrap a := by
    have := (BitVec.ofInt 64 a).le_toInt; rw [hw] at this; exact this
  have hhi : wrap a < 9223372036854775808 := by
    have := (BitVec.ofInt 64 a).toInt_lt; rw [hw] at this; exact this
  have hmul_lo : -9223372036854775808 * (2 : Int) ^ k ≤ wrap a := by
    have := Int.mul_le_mul_of_nonpos_left (by decide : (-9223372036854775808 : Int) ≤ 0) h1le
    omega
  have hmul_hi : wrap a < 9223372036854775808 * (2 : Int) ^ k := by
    have := Int.mul_le_mul_of_nonneg_left h1le (by decide : (0 : Int) ≤ 9223372036854775808)
    omega
  have hdiv_lo : -9223372036854775808 ≤ wrap a / (2 : Int) ^ k := by
    have h1 := Int.ediv_le_ediv hpos hmul_lo
    rwa [Int.mul_ediv_cancel _ (by omega : (2 : Int) ^ k ≠ 0)] at h1
  have hdiv_hi : wrap a / (2 : Int) ^ k < 9223372036854775808 :=
    Int.ediv_lt_of_lt_mul hpos hmul_hi
  rw [wrap_of_inRange ⟨hdiv_lo, hdiv_hi⟩, Int.shiftRight_eq_div_pow]
  simp

private theorem cartpoleNet_inRange (x : In4) : InRange (cartpoleNet x) := by
  unfold cartpoleNet clampU U_CLAMP InRange
  split
  · omega
  · split <;> omega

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
          show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem readU64_writeU64_disjoint (mem : BitVec 64 → BitVec 8) (a b v : BitVec 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64) :
    readU64 (writeU64 mem a v) b = readU64 mem b := by
  apply readU64_of_mem_eq
  intro j hj
  apply writeU64_eq_other
  intro k hk heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

private theorem loadWordListByte_hit {base : BitVec 64} {ws : List (BitVec 32)}
    (hBase : base.toNat + 4 * ws.length < 2 ^ 64)
    {i j : Nat} (hi : i < ws.length) (hj : j < 4) :
    loadWordListByte base ws (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      some (ws[i].extractLsb' (j * 8) 8) := by
  unfold loadWordListByte
  have hlt : ¬ (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j < base) := by
    simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ite_eq_right (fun h => absurd h hlt)]
  have hsub : (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j - base).toNat = 4 * i + j := by
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  dsimp only
  rw [hsub, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega, List.getElem?_eq_getElem hi]

private theorem loadWordListByte_none_of_ge {base : BitVec 64} {ws : List (BitVec 32)}
    (_hBase : base.toNat + 4 * ws.length < 2 ^ 64)
    {a : BitVec 64} (h : base.toNat + 4 * ws.length ≤ a.toNat) :
    loadWordListByte base ws a = none := by
  unfold loadWordListByte
  split
  · rfl
  · rename_i hge
    have hle : base ≤ a := by
      simp only [BitVec.lt_def, Nat.not_lt] at hge
      exact BitVec.le_def.mpr hge
    have hsub : (a - base).toNat = a.toNat - base.toNat := BitVec.toNat_sub_of_le hle
    dsimp only
    rw [hsub, List.getElem?_eq_none (by omega)]

private theorem readU32_of_bytes {w : BitVec 32} :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  by_cases h1 : i < 16
  · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h2 : i < 24
  · simp [h0, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem initCartPoleMem_loaded (code : List (BitVec 32)) (hLen : code.length ≤ 1024)
    (x : In4) (bg : BitVec 64 → BitVec 8) :
    WordsLoaded (initCartPoleMem code x bg) CARTPOLE_ROM_PA cartpoleBootRom ∧
    WordsLoaded (initCartPoleMem code x bg) CARTPOLE_CODE_PA code ∧
    ArenaInputs (initCartPoleMem code x bg) CARTPOLE_ARENA_PA x := by
  have hRomLen : cartpoleBootRom.length = 55 := by decide
  have hWritesDisj (a : BitVec 64) (ha : a.toNat < 0x80003000) :
      initCartPoleMem code x bg a =
        match loadWordListByte CARTPOLE_ROM_PA cartpoleBootRom a with
        | some b => b
        | none =>
          match loadWordListByte CARTPOLE_CODE_PA code a with
          | some b => b
          | none => bg a := by
    unfold initCartPoleMem
    have hne (off : Nat) (hoff : off ≤ 24) : ∀ j : Nat, j < 8 →
        a ≠ CARTPOLE_ARENA_PA + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
      intro j hj heq
      have := congrArg BitVec.toNat heq
      simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    have hne0 : ∀ j : Nat, j < 8 → a ≠ CARTPOLE_ARENA_PA + BitVec.ofNat 64 j := by
      intro j hj heq
      have := congrArg BitVec.toNat heq
      simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    rw [writeU64_eq_other _ _ _ _ (hne 24 (by decide)),
        writeU64_eq_other _ _ _ _ (hne 16 (by decide)),
        writeU64_eq_other _ _ _ _ (hne 8 (by decide)),
        writeU64_eq_other _ _ _ _ hne0]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold readU32
    have hb (j : Nat) (hj : j < 4) :
        initCartPoleMem code x bg (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
          cartpoleBootRom[i].extractLsb' (j * 8) 8 := by
      have ha : (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat < 0x80003000 := by
        simp only [CARTPOLE_ROM_PA, MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hWritesDisj _ ha, loadWordListByte_hit (by simp [CARTPOLE_ROM_PA, MROM_BASE]; omega) hi hj]
    have hb0 := hb 0 (by decide); simp only [BitVec.add_zero] at hb0
    rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
    exact readU32_of_bytes
  · intro i hi
    unfold readU32
    have hb (j : Nat) (hj : j < 4) :
        initCartPoleMem code x bg (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
          code[i].extractLsb' (j * 8) 8 := by
      have ha : (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat < 0x80003000 := by
        simp only [CARTPOLE_CODE_PA, DOMA_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hNoRom : loadWordListByte CARTPOLE_ROM_PA cartpoleBootRom
          (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) = none := by
        apply loadWordListByte_none_of_ge (by simp [CARTPOLE_ROM_PA, MROM_BASE]; omega)
        simp only [CARTPOLE_ROM_PA, MROM_BASE, CARTPOLE_CODE_PA, DOMA_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hWritesDisj _ ha, hNoRom, loadWordListByte_hit (by simp [CARTPOLE_CODE_PA, DOMA_CODE_BASE]; omega) hi hj]
    have hb0 := hb 0 (by decide); simp only [BitVec.add_zero] at hb0
    rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
    exact readU32_of_bytes
  · unfold ArenaInputs initCartPoleMem
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide),
          readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide),
          readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide),
          readU64_writeU64_same]
    · rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide),
          readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide),
          readU64_writeU64_same]
    · rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide),
          readU64_writeU64_same]
    · rw [readU64_writeU64_same]

/-! ### Part 2.6: Sv39 + Locked W^X PMP Translation Proofs -/

private theorem cartPolePmp_napotOnly (st : Stage3State) (hPmp : CartPolePmpActive st) :
    PmpNapotOnly st.pmpcfg0 := by
  intro ⟨i, hi⟩
  rw [hPmp.1]
  dsimp only
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _ + 8 => omega

private theorem pmpEntryMatch_zero (p c a : BitVec 64) : pmpEntryMatch 0x00#8 p c a = false := by
  unfold pmpEntryMatch; rfl

private theorem cartPolePmp_allow8_eq (st : Stage3State) (hPmp : CartPolePmpActive st)
    (priv : BitVec 2) (a : BitVec 64) (acc : BitVec 8) :
    pmpAllow8 st priv a acc =
      if inMModeRom a then pmpCheckCfg priv 0x18#8 acc
      else if inUCode a then pmpCheckCfg priv 0x9D#8 acc
      else if inUData a then pmpCheckCfg priv 0x9B#8 acc
      else if inStage3Pt a then pmpCheckCfg priv 0x99#8 acc
      else priv == PRIV_M := by
  obtain ⟨hc, h0, h1, h2, h3⟩ := hPmp
  unfold pmpAllow8 pmpAllow8Raw
  rw [hc, h0, h1, h2, h3]
  dsimp only
  have e0 : CARTPOLE_PMPCFG0.extractLsb' 0 8 = 0x18#8 := by decide
  have e1 : CARTPOLE_PMPCFG0.extractLsb' 8 8 = 0x9D#8 := by decide
  have e2 : CARTPOLE_PMPCFG0.extractLsb' 16 8 = 0x9B#8 := by decide
  have e3 : CARTPOLE_PMPCFG0.extractLsb' 24 8 = 0x99#8 := by decide
  have e4 : CARTPOLE_PMPCFG0.extractLsb' 32 8 = 0x00#8 := by decide
  have e5 : CARTPOLE_PMPCFG0.extractLsb' 40 8 = 0x00#8 := by decide
  have e6 : CARTPOLE_PMPCFG0.extractLsb' 48 8 = 0x00#8 := by decide
  have e7 : CARTPOLE_PMPCFG0.extractLsb' 56 8 = 0x00#8 := by decide
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  have hm0 : pmpEntryMatch 0x18#8 0#64 CARTPOLE_PMPADDR0 a = inMModeRom a := by
    simpa [pmpEntryMatch, CARTPOLE_PMPADDR0, STAGE1_PMPADDR0] using stage1_napot0_iff a
  have hm1 : pmpEntryMatch 0x9D#8 CARTPOLE_PMPADDR0 CARTPOLE_PMPADDR1 a = inUCode a := by
    simpa [pmpEntryMatch, CARTPOLE_PMPADDR1, STAGE1_PMPADDR2] using stage1_napot2_iff a
  have hm2 : pmpEntryMatch 0x9B#8 CARTPOLE_PMPADDR1 CARTPOLE_PMPADDR2 a = inUData a := by
    simpa [pmpEntryMatch, CARTPOLE_PMPADDR2, STAGE1_PMPADDR3] using stage1_napot3_iff a
  have hm3 : pmpEntryMatch 0x99#8 CARTPOLE_PMPADDR2 CARTPOLE_PMPADDR3 a = inStage3Pt a := by
    simpa [pmpEntryMatch, CARTPOLE_PMPADDR3, STAGE3_PMPADDR6] using stage3_napot6_iff a
  rw [hm0, hm1, hm2, hm3, pmpEntryMatch_zero, pmpEntryMatch_zero, pmpEntryMatch_zero, pmpEntryMatch_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem cartPolePmp_allow_code (st : Stage3State) (hPmp : CartPolePmpActive st)
    (a : BitVec 64) (ha : inUCode a = true) : pmpAllow8 st PRIV_U a PMP_X = true := by
  rw [cartPolePmp_allow8_eq st hPmp]
  have hnot0 : inMModeRom a = false := by
    simp only [inUCode, inMModeRom, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at ha ⊢; omega
  rw [hnot0, ha]; simp only [Bool.false_eq_true, ↓reduceIte]; decide

private theorem cartPolePmp_allow_arena (st : Stage3State) (hPmp : CartPolePmpActive st)
    (a : BitVec 64) (ha : inUData a = true) (acc : BitVec 8) (hAcc : acc = PMP_R ∨ acc = PMP_W) :
    pmpAllow8 st PRIV_U a acc = true := by
  rw [cartPolePmp_allow8_eq st hPmp]
  have hnot0 : inMModeRom a = false := by
    simp only [inUData, inMModeRom, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at ha ⊢; omega
  have hnot1 : inUCode a = false := by
    simp only [inUData, inUCode, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at ha ⊢; omega
  rw [hnot0, hnot1, ha]; simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hAcc with rfl | rfl <;> decide

private theorem cartPolePmp_allow_pt (st : Stage3State) (hPmp : CartPolePmpActive st)
    (a : BitVec 64) (ha : inStage3Pt a = true) : pmpAllow8 st PRIV_S a PMP_R = true := by
  rw [cartPolePmp_allow8_eq st hPmp]
  have hnot0 : inMModeRom a = false := by
    simp only [inStage3Pt, inMModeRom, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at ha ⊢; omega
  have hnot1 : inUCode a = false := by
    simp only [inStage3Pt, inUCode, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at ha ⊢; omega
  have hnot2 : inUData a = false := by
    simp only [inStage3Pt, inUData, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at ha ⊢; omega
  rw [hnot0, hnot1, hnot2, ha]; simp only [Bool.false_eq_true, ↓reduceIte]; decide

private theorem inDram_of_bounds {a : BitVec 64} (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat < 0x80010000) :
    inDram a = true := by
  unfold inDram
  simp only [DRAM_BASE, RESET_PC, DRAM_SIZE, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def]
  have hlo : (0x80000000#64 : BitVec 64).toNat = 0x80000000 := by decide
  have hhi : (0x80000000#64 + 0x10000#64 : BitVec 64).toNat = 0x80010000 := by decide
  rw [hlo, hhi]; omega

private theorem cartPolePmp_pt_range (st : Stage3State) (hPmp : CartPolePmpActive st)
    (base : BitVec 64) (hLo : 0x80008000 ≤ base.toNat) (hHi : base.toNat + 8 ≤ 0x80010000) :
    pmpAllow8Range st PRIV_S base 8 PMP_R = true ∧ inDramRange base 8 = true := by
  have hpt (k : Nat) (hk : k < 8) : inStage3Pt (base + BitVec.ofNat 64 k) = true := by
    simp only [inStage3Pt, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 := hpt 0 (by decide); simp only [BitVec.add_zero] at h0
  constructor
  · unfold pmpAllow8Range
    rw [pmpSplitsDword8_of_napotOnly st (cartPolePmp_napotOnly st hPmp) base,
        cartPolePmp_allow_pt st hPmp _ h0,
        cartPolePmp_allow_pt st hPmp _ (hpt 1 (by decide)),
        cartPolePmp_allow_pt st hPmp _ (hpt 2 (by decide)),
        cartPolePmp_allow_pt st hPmp _ (hpt 3 (by decide)),
        cartPolePmp_allow_pt st hPmp _ (hpt 4 (by decide)),
        cartPolePmp_allow_pt st hPmp _ (hpt 5 (by decide)),
        cartPolePmp_allow_pt st hPmp _ (hpt 6 (by decide)),
        cartPolePmp_allow_pt st hPmp _ (hpt 7 (by decide))]
    rfl
  · unfold inDramRange
    have hd (k : Nat) (hk : k < 8) : inDram (base + BitVec.ofNat 64 k) = true :=
      inDram_of_bounds (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                       (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hd0 := hd 0 (by decide); simp only [BitVec.add_zero] at hd0
    simp only [hd0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide),
               hd 4 (by decide), hd 5 (by decide), hd 6 (by decide), hd 7 (by decide)]; rfl

private theorem cartPole_translate_code (st : Stage3State)
    (hPriv : st.privMode = PRIV_U) (hSatp : st.satp = CARTPOLE_SATP)
    (hPmp : CartPolePmpActive st) (hPt : CartPolePtValid st.mem)
    (off : Nat) (hOff : off + 4 ≤ 4096) :
    translateStage3 st (CARTPOLE_CODE_VA + BitVec.ofNat 64 off) 4 .exec =
      .ok (CARTPOLE_CODE_PA + BitVec.ofNat 64 off) ∧
    inDramRange (CARTPOLE_CODE_PA + BitVec.ofNat 64 off) 4 = true := by
  let va := CARTPOLE_CODE_VA + BitVec.ofNat 64 off
  let pa := CARTPOLE_CODE_PA + BitVec.ofNat 64 off
  have hvaNat : va.toNat = 0x80020000 + off := by
    simp only [va, CARTPOLE_CODE_VA, CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpaNat : pa.toNat = 0x80002000 + off := by
    simp only [pa, CARTPOLE_CODE_PA, DOMA_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hCan : isCanonicalSv39 va = true := by
    unfold isCanonicalSv39
    have hb38 : va.getLsbD 38 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, hvaNat, Nat.testBit_eq_decide_div_mod_eq]
      exact decide_eq_false (by omega)
    have htop : va.extractLsb' 39 25 = 0#25 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hvaNat]; simp; omega
    rw [hb38, htop]; rfl
  have hvpn2 : va.extractLsb' 30 9 = 2#9 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hvaNat]; simp; omega
  have hvpn1 : va.extractLsb' 21 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hvaNat]; simp; omega
  have hvpn0 : va.extractLsb' 12 9 = 32#9 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hvaNat]; simp; omega
  have hoff : va &&& 0xFFF#64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hvaNat]
    have hmask : (0x80020000 + off) &&& 4095 = (0x80020000 + off) % 4096 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (0x80020000 + off) 12
    rw [show 0xFFF % 2 ^ 64 = 4095 by decide, hmask]; omega
  have hleaf : leafPaOfLevel CARTPOLE_PTE_CODE va 0 = pa := by
    simp only [leafPaOfLevel]; rw [hoff]
    apply BitVec.eq_of_toNat_eq; rw [hpaNat]
    have hbase : (((ptePpn CARTPOLE_PTE_CODE).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) = 0x80002000#64 := by decide
    rw [hbase, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hdisj : 0x80002000 ||| off = 0x80002000 + off := by
      have h1 : 0x80002000 = 0x80002 * 2 ^ 12 := by decide
      rw [h1, ← Nat.shiftLeft_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt (by omega) 0x80002).symm
    rw [Nat.mod_eq_of_lt (by decide : 0x80002000 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    exact hdisj
  have hAllow : pteAllowsHw PRIV_U st.mstatus CARTPOLE_PTE_CODE .exec = true := by
    unfold pteAllowsHw pteAllowsAccess
    have hc : pteValid CARTPOLE_PTE_CODE = true ∧ pteReservedRW CARTPOLE_PTE_CODE = false ∧
        pteX CARTPOLE_PTE_CODE = true ∧ pteU CARTPOLE_PTE_CODE = true ∧ pteA CARTPOLE_PTE_CODE = true := by decide
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]; rfl
  have hptL2 := cartPolePmp_pt_range st hPmp (CARTPOLE_PT_L2_PA + 16#64) (by decide) (by decide)
  have hptL1 := cartPolePmp_pt_range st hPmp CARTPOLE_PT_L1_PA (by decide) (by decide)
  have hptL0 := cartPolePmp_pt_range st hPmp (CARTPOLE_PT_L0_PA + 256#64) (by decide) (by decide)
  have hWalk : sv39WalkStage3 st va .exec = .ok CARTPOLE_PTE_CODE pa 0 := by
    unfold sv39WalkStage3 sv39WalkCore
    dsimp only
    rw [hSatp, hPriv]
    have hsMode : satpMode CARTPOLE_SATP = SATP_MODE_SV39 := by decide
    rw [hsMode, hCan]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    rw [hvpn2]
    have ha2 : (satpPpn CARTPOLE_SATP).zeroExtend 64 <<< 12 + ((2#9).zeroExtend 64 <<< 3) = CARTPOLE_PT_L2_PA + 16#64 := by decide
    simp only [ha2, hptL2.1, hptL2.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPt.1]
    have hp2 : pteValid CARTPOLE_PTE_L2 = true ∧ pteReserved CARTPOLE_PTE_L2 = false ∧ pteIsLeaf CARTPOLE_PTE_L2 = false := by decide
    simp only [hp2.1, hp2.2.1, hp2.2.2, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hvpn1]
    have ha1 : (ptePpn CARTPOLE_PTE_L2).zeroExtend 64 <<< 12 + ((0#9).zeroExtend 64 <<< 3) = CARTPOLE_PT_L1_PA := by decide
    simp only [ha1, hptL1.1, hptL1.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPt.2.1]
    have hp1 : pteValid CARTPOLE_PTE_L1 = true ∧ pteReserved CARTPOLE_PTE_L1 = false ∧ pteIsLeaf CARTPOLE_PTE_L1 = false := by decide
    simp only [hp1.1, hp1.2.1, hp1.2.2, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hvpn0]
    have ha0 : (ptePpn CARTPOLE_PTE_L1).zeroExtend 64 <<< 12 + ((32#9).zeroExtend 64 <<< 3) = CARTPOLE_PT_L0_PA + 256#64 := by decide
    simp only [ha0, hptL0.1, hptL0.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPt.2.2.1]
    have hp0 : pteValid CARTPOLE_PTE_CODE = true ∧ pteReserved CARTPOLE_PTE_CODE = false ∧ pteIsLeaf CARTPOLE_PTE_CODE = true := by decide
    simp only [hp0.1, hp0.2.1, hp0.2.2, hAllow, hleaf, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hCross : crossesPageSv39 st va 4 = false := by
    unfold crossesPageSv39; rw [decide_eq_false (by rw [hvaNat]; omega), Bool.and_false]
  have hPmpOk : pmpAllow8Range st PRIV_U pa 4 PMP_X = true := by
    have hu (k : Nat) (hk : k < 4) : inUCode (pa + BitVec.ofNat 64 k) = true := by
      simp only [inUCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hu0 := hu 0 (by decide); simp only [BitVec.add_zero] at hu0
    unfold pmpAllow8Range
    rw [cartPolePmp_allow_code st hPmp _ hu0,
        cartPolePmp_allow_code st hPmp _ (hu 1 (by decide)),
        cartPolePmp_allow_code st hPmp _ (hu 2 (by decide)),
        cartPolePmp_allow_code st hPmp _ (hu 3 (by decide))]
    rfl
  constructor
  · change translateStage3 st va 4 .exec = .ok pa
    unfold translateStage3
    rw [hPriv, hSatp]
    have h1 : (PRIV_U == PRIV_M || satpMode CARTPOLE_SATP == SATP_MODE_BARE) = false := by decide
    rw [h1, ite_eq_right (fun h => Bool.false_ne_true h), hWalk]
    dsimp only; unfold pmpGate
    rw [hCross, ite_eq_right (fun h => Bool.false_ne_true h), hPriv, accessToPmpMask, hPmpOk]; rfl
  · change inDramRange pa 4 = true
    unfold inDramRange
    have hd (k : Nat) (hk : k < 4) : inDram (pa + BitVec.ofNat 64 k) = true :=
      inDram_of_bounds (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, hpaNat]; omega)
                       (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, hpaNat]; omega)
    have hd0 := hd 0 (by decide); simp only [BitVec.add_zero] at hd0
    simp only [hd0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide)]; rfl

private theorem cartPole_translate_arena (st : Stage3State)
    (hPriv : st.privMode = PRIV_U) (hSatp : st.satp = CARTPOLE_SATP)
    (hPmp : CartPolePmpActive st) (hPt : CartPolePtValid st.mem)
    (off : Nat) (hOff : off + 8 ≤ 4096) (acc : MemAccess) (hAcc : acc = .read ∨ acc = .write) :
    translateStage3 st.dataView (CARTPOLE_ARENA_VA + BitVec.ofNat 64 off) 8 acc =
      .ok (CARTPOLE_ARENA_PA + BitVec.ofNat 64 off) ∧
    inDramRange (CARTPOLE_ARENA_PA + BitVec.ofNat 64 off) 8 = true := by
  have hdv : st.dataView = st := by
    cases st with
    | mk pc regs mem pmpcfg0 pmpaddr0 pmpaddr1 pmpaddr2 pmpaddr3 pmpaddr4 pmpaddr5 pmpaddr6 pmpaddr7
        mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped aux =>
      simp only [Stage3State.dataView] at *
      subst hPriv
      rw [effectivePriv_of_ne_m (by decide) mstatus]
  rw [hdv]
  let va := CARTPOLE_ARENA_VA + BitVec.ofNat 64 off
  let pa := CARTPOLE_ARENA_PA + BitVec.ofNat 64 off
  have hvaNat : va.toNat = 0x80030000 + off := by
    simp only [va, CARTPOLE_ARENA_VA, ARENA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpaNat : pa.toNat = 0x80003000 + off := by
    simp only [pa, CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hCan : isCanonicalSv39 va = true := by
    unfold isCanonicalSv39
    have hb38 : va.getLsbD 38 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, hvaNat, Nat.testBit_eq_decide_div_mod_eq]
      exact decide_eq_false (by omega)
    have htop : va.extractLsb' 39 25 = 0#25 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hvaNat]; simp; omega
    rw [hb38, htop]; rfl
  have hvpn2 : va.extractLsb' 30 9 = 2#9 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hvaNat]; simp; omega
  have hvpn1 : va.extractLsb' 21 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hvaNat]; simp; omega
  have hvpn0 : va.extractLsb' 12 9 = 48#9 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hvaNat]; simp; omega
  have hoff : va &&& 0xFFF#64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hvaNat]
    have hmask : (0x80030000 + off) &&& 4095 = (0x80030000 + off) % 4096 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (0x80030000 + off) 12
    rw [show 0xFFF % 2 ^ 64 = 4095 by decide, hmask]; omega
  have hleaf : leafPaOfLevel CARTPOLE_PTE_DATA va 0 = pa := by
    simp only [leafPaOfLevel]; rw [hoff]
    apply BitVec.eq_of_toNat_eq; rw [hpaNat]
    have hbase : (((ptePpn CARTPOLE_PTE_DATA).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) = 0x80003000#64 := by decide
    rw [hbase, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hdisj : 0x80003000 ||| off = 0x80003000 + off := by
      have h1 : 0x80003000 = 0x80003 * 2 ^ 12 := by decide
      rw [h1, ← Nat.shiftLeft_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt (by omega) 0x80003).symm
    rw [Nat.mod_eq_of_lt (by decide : 0x80003000 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    exact hdisj
  have hAllow : pteAllowsHw PRIV_U st.mstatus CARTPOLE_PTE_DATA acc = true := by
    unfold pteAllowsHw pteAllowsAccess
    have hc : pteValid CARTPOLE_PTE_DATA = true ∧ pteReservedRW CARTPOLE_PTE_DATA = false ∧
        pteR CARTPOLE_PTE_DATA = true ∧ pteW CARTPOLE_PTE_DATA = true ∧
        pteU CARTPOLE_PTE_DATA = true ∧ pteA CARTPOLE_PTE_DATA = true ∧
        pteD CARTPOLE_PTE_DATA = true := by decide
    rcases hAcc with rfl | rfl <;>
      simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]
  have hptL2 := cartPolePmp_pt_range st hPmp (CARTPOLE_PT_L2_PA + 16#64) (by decide) (by decide)
  have hptL1 := cartPolePmp_pt_range st hPmp CARTPOLE_PT_L1_PA (by decide) (by decide)
  have hptL0 := cartPolePmp_pt_range st hPmp (CARTPOLE_PT_L0_PA + 384#64) (by decide) (by decide)
  have hWalk : sv39WalkStage3 st va acc = .ok CARTPOLE_PTE_DATA pa 0 := by
    unfold sv39WalkStage3 sv39WalkCore
    dsimp only
    rw [hSatp, hPriv]
    have hsMode : satpMode CARTPOLE_SATP = SATP_MODE_SV39 := by decide
    rw [hsMode, hCan]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    rw [hvpn2]
    have ha2 : (satpPpn CARTPOLE_SATP).zeroExtend 64 <<< 12 + ((2#9).zeroExtend 64 <<< 3) = CARTPOLE_PT_L2_PA + 16#64 := by decide
    simp only [ha2, hptL2.1, hptL2.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPt.1]
    have hp2 : pteValid CARTPOLE_PTE_L2 = true ∧ pteReserved CARTPOLE_PTE_L2 = false ∧ pteIsLeaf CARTPOLE_PTE_L2 = false := by decide
    simp only [hp2.1, hp2.2.1, hp2.2.2, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hvpn1]
    have ha1 : (ptePpn CARTPOLE_PTE_L2).zeroExtend 64 <<< 12 + ((0#9).zeroExtend 64 <<< 3) = CARTPOLE_PT_L1_PA := by decide
    simp only [ha1, hptL1.1, hptL1.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPt.2.1]
    have hp1 : pteValid CARTPOLE_PTE_L1 = true ∧ pteReserved CARTPOLE_PTE_L1 = false ∧ pteIsLeaf CARTPOLE_PTE_L1 = false := by decide
    simp only [hp1.1, hp1.2.1, hp1.2.2, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hvpn0]
    have ha0 : (ptePpn CARTPOLE_PTE_L1).zeroExtend 64 <<< 12 + ((48#9).zeroExtend 64 <<< 3) = CARTPOLE_PT_L0_PA + 384#64 := by decide
    simp only [ha0, hptL0.1, hptL0.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPt.2.2.2]
    have hp0 : pteValid CARTPOLE_PTE_DATA = true ∧ pteReserved CARTPOLE_PTE_DATA = false ∧ pteIsLeaf CARTPOLE_PTE_DATA = true := by decide
    simp only [hp0.1, hp0.2.1, hp0.2.2, hAllow, hleaf, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hCross : crossesPageSv39 st va 8 = false := by
    unfold crossesPageSv39; rw [decide_eq_false (by rw [hvaNat]; omega), Bool.and_false]
  have hPmpOk : pmpAllow8Range st PRIV_U pa 8 (accessToPmpMask acc) = true := by
    have hu (k : Nat) (hk : k < 8) : inUData (pa + BitVec.ofNat 64 k) = true := by
      simp only [inUData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hu0 := hu 0 (by decide); simp only [BitVec.add_zero] at hu0
    have hMask : accessToPmpMask acc = PMP_R ∨ accessToPmpMask acc = PMP_W := by
      rcases hAcc with rfl | rfl <;> simp [accessToPmpMask]
    unfold pmpAllow8Range
    rw [pmpSplitsDword8_of_napotOnly st (cartPolePmp_napotOnly st hPmp) pa,
        cartPolePmp_allow_arena st hPmp _ hu0 _ hMask,
        cartPolePmp_allow_arena st hPmp _ (hu 1 (by decide)) _ hMask,
        cartPolePmp_allow_arena st hPmp _ (hu 2 (by decide)) _ hMask,
        cartPolePmp_allow_arena st hPmp _ (hu 3 (by decide)) _ hMask,
        cartPolePmp_allow_arena st hPmp _ (hu 4 (by decide)) _ hMask,
        cartPolePmp_allow_arena st hPmp _ (hu 5 (by decide)) _ hMask,
        cartPolePmp_allow_arena st hPmp _ (hu 6 (by decide)) _ hMask,
        cartPolePmp_allow_arena st hPmp _ (hu 7 (by decide)) _ hMask]
    rfl
  constructor
  · change translateStage3 st va 8 acc = .ok pa
    unfold translateStage3
    rw [hPriv, hSatp]
    have h1 : (PRIV_U == PRIV_M || satpMode CARTPOLE_SATP == SATP_MODE_BARE) = false := by decide
    rw [h1, ite_eq_right (fun h => Bool.false_ne_true h), hWalk]
    dsimp only; unfold pmpGate
    rw [hCross, ite_eq_right (fun h => Bool.false_ne_true h), hPriv, hPmpOk]; rfl
  · change inDramRange pa 8 = true
    unfold inDramRange
    have hd (k : Nat) (hk : k < 8) : inDram (pa + BitVec.ofNat 64 k) = true :=
      inDram_of_bounds (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, hpaNat]; omega)
                       (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, hpaNat]; omega)
    have hd0 := hd 0 (by decide); simp only [BitVec.add_zero] at hd0
    simp only [hd0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide),
               hd 4 (by decide), hd 5 (by decide), hd 6 (by decide), hd 7 (by decide)]; rfl

/-! ### Part 2.7: Payload Decode Check and `Stage3Isa` ↔ `CartPoleBytecode` Bisimulation -/

private def instrMatchesStage3 (i : PhysProofOS.CartPoleBytecode.Instr) (s : Stage3Instr) : Bool :=
  match i, s with
  | .lui rd imm, .base (.lui rd' imm20) =>
      decide (rd < 32) && (BitVec.ofNat 5 rd == rd') &&
      ((imm20 ++ 0#12).signExtend 64 == BitVec.ofInt 64 imm)
  | .opi .add rd rs1 imm, .base (.addi rd' rs1' imm12) =>
      decide (rd < 32 ∧ rs1 < 32) && (BitVec.ofNat 5 rd == rd') && (BitVec.ofNat 5 rs1 == rs1') &&
      (imm12.signExtend 64 == BitVec.ofInt 64 imm)
  | .opi .xor rd rs1 imm, .base (.xori rd' rs1' imm12) =>
      decide (rd < 32 ∧ rs1 < 32) && (BitVec.ofNat 5 rd == rd') && (BitVec.ofNat 5 rs1 == rs1') &&
      (imm12.signExtend 64 == BitVec.ofInt 64 imm)
  | .opi .sll rd rs1 sh, .base (.slli rd' rs1' shamt) =>
      decide (rd < 32 ∧ rs1 < 32 ∧ sh = shamt.toNat) && (BitVec.ofNat 5 rd == rd') && (BitVec.ofNat 5 rs1 == rs1')
  | .opi .srl rd rs1 sh, .base (.srli rd' rs1' shamt) =>
      decide (rd < 32 ∧ rs1 < 32 ∧ sh = shamt.toNat) && (BitVec.ofNat 5 rd == rd') && (BitVec.ofNat 5 rs1 == rs1')
  | .opi .sra rd rs1 sh, .base (.srai rd' rs1' shamt) =>
      decide (rd < 32 ∧ rs1 < 32 ∧ sh = shamt.toNat) && (BitVec.ofNat 5 rd == rd') && (BitVec.ofNat 5 rs1 == rs1')
  | .opr .add rd rs1 rs2, .base (.add rd' rs1' rs2') =>
      decide (rd < 32 ∧ rs1 < 32 ∧ rs2 < 32) && (BitVec.ofNat 5 rd == rd') &&
      (BitVec.ofNat 5 rs1 == rs1') && (BitVec.ofNat 5 rs2 == rs2')
  | .opr .sub rd rs1 rs2, .base (.sub rd' rs1' rs2') =>
      decide (rd < 32 ∧ rs1 < 32 ∧ rs2 < 32) && (BitVec.ofNat 5 rd == rd') &&
      (BitVec.ofNat 5 rs1 == rs1') && (BitVec.ofNat 5 rs2 == rs2')
  | .opr .and rd rs1 rs2, .base (.and rd' rs1' rs2') =>
      decide (rd < 32 ∧ rs1 < 32 ∧ rs2 < 32) && (BitVec.ofNat 5 rd == rd') &&
      (BitVec.ofNat 5 rs1 == rs1') && (BitVec.ofNat 5 rs2 == rs2')
  | .opr .mul rd rs1 rs2, .mul rd' rs1' rs2' =>
      decide (rd < 32 ∧ rs1 < 32 ∧ rs2 < 32) && (BitVec.ofNat 5 rd == rd') &&
      (BitVec.ofNat 5 rs1 == rs1') && (BitVec.ofNat 5 rs2 == rs2')
  | .ld rd rs1 imm, .base (.ld rd' rs1' imm12) =>
      decide (rd < 32 ∧ rs1 < 32) && (BitVec.ofNat 5 rd == rd') && (BitVec.ofNat 5 rs1 == rs1') &&
      (imm12.signExtend 64 == BitVec.ofInt 64 imm)
  | .sd rs1 rs2 imm, .base (.sd rs1' rs2' imm12) =>
      decide (rs1 < 32 ∧ rs2 < 32) && (BitVec.ofNat 5 rs1 == rs1') && (BitVec.ofNat 5 rs2 == rs2') &&
      (imm12.signExtend 64 == BitVec.ofInt 64 imm)
  | .ecall, .base .ecall => true
  | _, _ => false

private def wordPayloadSafe (idx w : Nat) : Bool :=
  decide (w < 4294967296) &&
  match PhysProofOS.CartPoleBytecode.decode w with
  | none => false
  | some i =>
    instrMatchesStage3 i (decodeStage3 (BitVec.ofNat 32 w)) &&
    if idx == 0 then
      decide (i = PhysProofOS.CartPoleBytecode.Instr.lui 6 1073840128)
    else if idx == 1 then
      decide (i = PhysProofOS.CartPoleBytecode.Instr.opi .sll 6 6 1)
    else if idx < 241 then
      match i with
      | .lui rd _ => rd != 6
      | .opi _ rd _ _ => rd != 6
      | .opr _ rd _ _ => rd != 6
      | .ld rd rs1 imm =>
          rd != 6 && rs1 == 6 && decide (0 ≤ imm ∧ imm + 8 ≤ 4096 ∧ imm % 8 = 0)
      | .sd rs1 rs2 imm =>
          rs1 == 6 && decide (imm = 32) && decide (rs2 < 32)
      | .ecall => false
    else
      decide (i = PhysProofOS.CartPoleBytecode.Instr.ecall)

private def checkPayloadLoop : Nat → List Nat → Bool
  | _, [] => true
  | idx, w :: ws => wordPayloadSafe idx w && checkPayloadLoop (idx + 1) ws

private def codePayloadSafe (code : List Nat) : Bool :=
  decide (code.length = 242) && checkPayloadLoop 0 code

private theorem cartpoleWords_payloadSafe : codePayloadSafe cartpoleWords = true := by decide +kernel
private theorem mutantWords_payloadSafe : codePayloadSafe mutantWords = true := by decide +kernel

private theorem checkPayloadLoop_get :
    ∀ (ws : List Nat) (base i : Nat) (hi : i < ws.length),
      checkPayloadLoop base ws = true → wordPayloadSafe (base + i) ws[i] = true
  | [], _, _, hi, _ => by cases hi
  | w :: ws, base, 0, _, h => by
    simp only [checkPayloadLoop, Bool.and_eq_true] at h; simpa [Nat.add_zero] using h.1
  | _ :: ws, base, i + 1, hi, h => by
    simp only [checkPayloadLoop, Bool.and_eq_true] at h
    have := checkPayloadLoop_get ws (base + 1) i (Nat.lt_of_succ_lt_succ hi) h.2
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

private theorem nth_eq_getElem : ∀ (ws : List Nat) (i : Nat) (hi : i < ws.length),
    PhysProofOS.CartPoleBytecode.nth ws i = some ws[i]
  | [], _, hi => by cases hi
  | _ :: _, 0, _ => rfl
  | _ :: ws, i + 1, hi => nth_eq_getElem ws i (Nat.lt_of_succ_lt_succ hi)

private structure Sim (code : List Nat) (st : Stage3State) (m : Mach)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8)) (mtvec0 : BitVec 64) : Prop where
  halted : st.halted = false
  priv   : st.privMode = PRIV_U
  pc     : st.pc = BitVec.ofNat 64 m.pc
  idx    : ∃ i, i ≤ 241 ∧ m.pc = CODE_BASE + 4 * i
  x6     : (∃ i, 2 ≤ i ∧ m.pc = CODE_BASE + 4 * i) → readReg3 st 6#5 = CARTPOLE_ARENA_VA
  x6m    : m.pc = CODE_BASE + 4 → readReg3 st 6#5 = BitVec.ofInt 64 1073840128
  satp   : st.satp = CARTPOLE_SATP
  pmp    : CartPolePmpActive st
  pt     : CartPolePtValid st.mem
  codeL  : WordsLoaded st.mem CARTPOLE_CODE_PA (code.map (BitVec.ofNat 32))
  mtvec  : st.mtvec = mtvec0
  uart   : st.uartTx = uart0
  regs   : ∀ r : BitVec 5, readReg3 st r = BitVec.ofInt 64 (m.reg r.toNat)
  arena  : ∀ off : Nat, off < 4096 → off % 8 = 0 →
             readU64 st.mem (CARTPOLE_ARENA_PA + BitVec.ofNat 64 off) =
             BitVec.ofInt 64 (m.mem (ARENA_BASE + off))
  frame  : ∀ a, ¬ inOutputSlot a → st.mem a = mem0 a

private theorem readReg3_writeReg3 (st : Stage3State) (rd r : BitVec 5) (v : BitVec 64) :
    readReg3 (writeReg3 st rd v) r =
      if r == 0#5 then 0#64 else if r == rd then v else readReg3 st r := by
  unfold readReg3 writeReg3
  by_cases hr0 : r = 0#5
  · subst hr0; simp
  · by_cases hrd0 : rd = 0#5
    · subst hrd0; simp [hr0]
    · simp only [beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hrd0]
      by_cases hrr : r = rd
      · subst hrr; simp
      · simp [hrr]

private theorem mach_reg_setReg (m : Mach) (pc' : Nat) (ovf' : Bool) (rd : Nat) (hrd : rd < 32) (v : Int) (r : BitVec 5) :
    BitVec.ofInt 64 (({ m with pc := pc', regs := setReg m.regs rd v, ovf := ovf' }).reg r.toNat) =
      if r == 0#5 then 0#64 else if r == BitVec.ofNat 5 rd then BitVec.ofInt 64 v else BitVec.ofInt 64 (m.reg r.toNat) := by
  unfold Mach.reg setReg
  by_cases hr0 : r = 0#5
  · subst hr0; simp
  · have hr0n : r.toNat ≠ 0 := fun h => hr0 (BitVec.eq_of_toNat_eq h)
    simp only [beq_eq_false_iff_ne.mpr hr0, hr0n, ↓reduceIte]
    by_cases hrr : r = BitVec.ofNat 5 rd
    · subst hrr
      have htn : (BitVec.ofNat 5 rd).toNat = rd := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrd]
      simp [htn, ofInt64_wrap]
    · have htn : r.toNat ≠ rd := fun h => hrr (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrd, h]))
      simp [hrr, htn, ofInt64_wrap]

private theorem sim_x6_preserve {st stf : Stage3State} {rd : Nat} {rd' : BitVec 5} {v : BitVec 64}
    (hrd : rd < 32) (hrdEq : BitVec.ofNat 5 rd = rd') (hrd6 : rd ≠ 6)
    (hReg : readReg3 stf 6#5 = readReg3 st 6#5) (hx6 : readReg3 st 6#5 = CARTPOLE_ARENA_VA) :
    readReg3 (writeReg3 stf rd' v) 6#5 = CARTPOLE_ARENA_VA := by
  have hrd'6 : (6#5 : BitVec 5) ≠ rd' := by
    rw [← hrdEq]; intro heq; apply hrd6
    have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrd] at this; omega
  rw [readReg3_writeReg3, show (6#5 == 0#5) = false by decide, ite_eq_right (fun h => Bool.false_ne_true h),
      beq_eq_false_iff_ne.mpr hrd'6, ite_eq_right (fun h => Bool.false_ne_true h), hReg, hx6]

private theorem sim_step_helper {code : List Nat} (hSafe : codePayloadSafe code = true)
    {st : Stage3State} {m : Mach} {mem0 : BitVec 64 → BitVec 8} {uart0 : List (BitVec 8)} {mtvec0 : BitVec 64}
    (hSim : Sim code st m mem0 uart0 mtvec0) {i : Nat} (hi : i < 241) (hpc : m.pc = CODE_BASE + 4 * i) :
    ∃ m', PhysProofOS.CartPoleBytecode.step code m = .run m' ∧
      Sim code (stepStage3 st) m' mem0 uart0 mtvec0 ∧
      m'.pc = CODE_BASE + 4 * (i + 1) ∧
      irqAccess st = none ∧ clintAccess st = none := by
  simp only [codePayloadSafe, Bool.and_eq_true, decide_eq_true_eq] at hSafe
  obtain ⟨hLen, hLoop⟩ := hSafe
  have hiLen : i < code.length := by omega
  have hws := checkPayloadLoop_get code 0 i hiLen hLoop
  simp only [Nat.zero_add] at hws
  unfold wordPayloadSafe at hws
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hws
  obtain ⟨_, hws2⟩ := hws
  cases hdec : PhysProofOS.CartPoleBytecode.decode code[i] with
  | none => rw [hdec] at hws2; cases hws2
  | some ins =>
    rw [hdec] at hws2
    simp only [Bool.and_eq_true] at hws2
    obtain ⟨hMatch, hGuard⟩ := hws2
    have hpcVa : st.pc = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * i) := by
      rw [hSim.pc, hpc, CARTPOLE_CODE_VA]
      apply BitVec.eq_of_toNat_eq
      simp only [CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hTrans := cartPole_translate_code st hSim.priv hSim.satp hSim.pmp hSim.pt (4 * i) (by omega)
    have hstfFields :
        let stf := bumpWalk { st with mcycle := st.mcycle + 1 }
        stf.halted = false ∧ stf.privMode = PRIV_U ∧ stf.satp = CARTPOLE_SATP ∧
        CartPolePmpActive stf ∧ stf.mem = st.mem ∧ stf.mtvec = mtvec0 ∧
        stf.uartTx = uart0 ∧ ∀ r, readReg3 stf r = readReg3 st r := by
      unfold bumpWalk
      split <;> exact ⟨hSim.halted, hSim.priv, hSim.satp, hSim.pmp, rfl, hSim.mtvec, hSim.uart, fun _ => rfl⟩
    have hTransF : translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec =
        .ok (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * i)) := by
      have h := (cartPole_translate_code (bumpWalk { st with mcycle := st.mcycle + 1 })
        hstfFields.2.1 hstfFields.2.2.1 hstfFields.2.2.2.1
        (by rw [hstfFields.2.2.2.2.1]; exact hSim.pt) (4 * i) (by omega)).1
      rwa [← hpcVa] at h
    have hWord : readU32 st.mem (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * i)) = BitVec.ofNat 32 code[i] := by
      have hiM : i < (code.map (BitVec.ofNat 32)).length := by simp [hiLen]
      simpa [List.getElem_map] using hSim.codeL i hiM
    have hFetchS : PhysProofISA.Stage3Irq.fetchWord st = some (BitVec.ofNat 32 code[i]) := by
      unfold PhysProofISA.Stage3Irq.fetchWord
      rw [hTransF]; dsimp only; rw [hTrans.2, ite_eq_left rfl, hWord]
    have hFetchCB : PhysProofOS.CartPoleBytecode.fetch code m.pc = some code[i] := by
      unfold PhysProofOS.CartPoleBytecode.fetch
      rw [hpc]
      have hcond : CODE_BASE ≤ CODE_BASE + 4 * i ∧ (CODE_BASE + 4 * i) % 4 = 0 := by
        simp only [CODE_BASE]; omega
      rw [ite_eq_left hcond, show (CODE_BASE + 4 * i - CODE_BASE) / 4 = i by omega]
      exact nth_eq_getElem code i hiLen
    have hStepSt : stepStage3 st =
        let stf := bumpWalk { st with mcycle := st.mcycle + 1 }
        let nextPc := st.pc + 4#64
        match decodeStage3 (BitVec.ofNat 32 code[i]) with
        | .mul rd rs1 rs2 => { writeReg3 stf rd (readReg3 stf rs1 * readReg3 stf rs2) with pc := nextPc }
        | .base (.lui rd imm20) => { writeReg3 stf rd ((imm20 ++ 0#12).signExtend 64) with pc := nextPc }
        | .base (.addi rd rs1 imm12) => { writeReg3 stf rd (readReg3 stf rs1 + imm12.signExtend 64) with pc := nextPc }
        | .base (.xori rd rs1 imm12) => { writeReg3 stf rd (readReg3 stf rs1 ^^^ imm12.signExtend 64) with pc := nextPc }
        | .base (.slli rd rs1 shamt) => { writeReg3 stf rd (readReg3 stf rs1 <<< shamt.toNat) with pc := nextPc }
        | .base (.srli rd rs1 shamt) => { writeReg3 stf rd (readReg3 stf rs1 >>> shamt.toNat) with pc := nextPc }
        | .base (.srai rd rs1 shamt) => { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) shamt.toNat) with pc := nextPc }
        | .base (.add rd rs1 rs2) => { writeReg3 stf rd (readReg3 stf rs1 + readReg3 stf rs2) with pc := nextPc }
        | .base (.sub rd rs1 rs2) => { writeReg3 stf rd (readReg3 stf rs1 - readReg3 stf rs2) with pc := nextPc }
        | .base (.and rd rs1 rs2) => { writeReg3 stf rd (readReg3 stf rs1 &&& readReg3 stf rs2) with pc := nextPc }
        | .base (.ld rd rs1 imm12) => doLoad3 stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 8 false
        | .base (.sd rs1 rs2 imm12) => doStore3 stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 8
        | _ => stepStage3 st := by
      unfold stepStage3
      have hstop : st.stopped = false := hSim.halted
      rw [ite_eq_right (by rw [hstop]; decide)]; dsimp only
      rw [hTransF]; dsimp only
      rw [hTrans.2, Bool.not_true, ite_eq_right (fun h => Bool.false_ne_true h), hstfFields.2.2.2.2.1, hWord]
      generalize decodeStage3 (BitVec.ofNat 32 code[i]) = d
      cases d with
      | mul _ _ _ => rfl
      | base b => cases b <;> rfl
      | _ => rfl
    have hIrqNone : irqAccess st = none := by
      unfold irqAccess; rw [hFetchS]; dsimp only
      cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
      | base b =>
        cases b with
        | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
          simp only [csrAccessOf, hSim.priv, show (PRIV_U == PRIV_M) = false by decide, Bool.false_and]; rfl
        | _ => rfl
      | _ => rfl
    have hNextPc : st.pc + 4#64 = BitVec.ofNat 64 (m.pc + 4) := by
      rw [hSim.pc, hpc]
      apply BitVec.eq_of_toNat_eq
      simp only [CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hNextPcNat : m.pc + 4 = CODE_BASE + 4 * (i + 1) := by omega
    have hStepCB : PhysProofOS.CartPoleBytecode.step code m = execInstr ins m := by
      unfold PhysProofOS.CartPoleBytecode.step; rw [hFetchCB]; dsimp only; rw [hdec]
    have finishReg (rd : Nat) (hrd : rd < 32) (rd' : BitVec 5) (hrdEq : BitVec.ofNat 5 rd = rd')
        (vInt : Int) (ovf' : Bool)
        (hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 vInt) with pc := st.pc + 4#64 })
        (hExecEq : execInstr ins m = .run { m with pc := m.pc + 4, regs := setReg m.regs rd vInt, ovf := ovf' })
        (hx6New : (∃ k, 2 ≤ k ∧ m.pc + 4 = CODE_BASE + 4 * k) →
          readReg3 (writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 vInt)) 6#5 = CARTPOLE_ARENA_VA)
        (hx6mNew : m.pc + 4 = CODE_BASE + 4 →
          readReg3 (writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 vInt)) 6#5 = BitVec.ofInt 64 1073840128)
        (hClint : clintAccess st = none) :
        ∃ m', PhysProofOS.CartPoleBytecode.step code m = .run m' ∧
          Sim code (stepStage3 st) m' mem0 uart0 mtvec0 ∧
          m'.pc = CODE_BASE + 4 * (i + 1) ∧ irqAccess st = none ∧ clintAccess st = none := by
      refine ⟨{ m with pc := m.pc + 4, regs := setReg m.regs rd vInt, ovf := ovf' },
        hStepCB.trans hExecEq, ?_, hNextPcNat, hIrqNone, hClint⟩
      rw [hStepEq]
      have hwrFields :
          let stf := bumpWalk { st with mcycle := st.mcycle + 1 }
          let st' := { writeReg3 stf rd' (BitVec.ofInt 64 vInt) with pc := st.pc + 4#64 }
          st'.halted = false ∧ st'.privMode = PRIV_U ∧ st'.satp = CARTPOLE_SATP ∧
          CartPolePmpActive st' ∧ st'.mem = st.mem ∧ st'.mtvec = mtvec0 ∧ st'.uartTx = uart0 := by
        dsimp only; unfold writeReg3; split <;>
          exact ⟨hstfFields.1, hstfFields.2.1, hstfFields.2.2.1, hstfFields.2.2.2.1,
                 hstfFields.2.2.2.2.1, hstfFields.2.2.2.2.2.1, hstfFields.2.2.2.2.2.2.1⟩
      refine {
        halted := hwrFields.1
        priv := hwrFields.2.1
        pc := hNextPc
        idx := ⟨i + 1, by omega, hNextPcNat⟩
        x6 := fun h => hx6New h
        x6m := fun h => hx6mNew h
        satp := hwrFields.2.2.1
        pmp := hwrFields.2.2.2.1
        pt := by rw [hwrFields.2.2.2.2.1]; exact hSim.pt
        codeL := by rw [hwrFields.2.2.2.2.1]; exact hSim.codeL
        mtvec := hwrFields.2.2.2.2.2.1
        uart := hwrFields.2.2.2.2.2.2
        regs := fun r => by
          change readReg3 (writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 vInt)) r = _
          rw [readReg3_writeReg3, hstfFields.2.2.2.2.2.2.2, hSim.regs, mach_reg_setReg m (m.pc + 4) ovf' rd hrd vInt r, hrdEq]
        arena := by rw [hwrFields.2.2.2.2.1]; exact hSim.arena
        frame := by rw [hwrFields.2.2.2.2.1]; exact hSim.frame
      }
    have hNon01 (hNotLui0 : i = 0 → False) (hNotSll1 : i = 1 → False)
        {rd : Nat} (hrd : rd < 32) {rd' : BitVec 5} (hrdEq : BitVec.ofNat 5 rd = rd')
        (hrd6 : rd ≠ 6) (v : BitVec 64) :
        ((∃ k, 2 ≤ k ∧ m.pc + 4 = CODE_BASE + 4 * k) →
          readReg3 (writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' v) 6#5 = CARTPOLE_ARENA_VA) ∧
        (m.pc + 4 = CODE_BASE + 4 →
          readReg3 (writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' v) 6#5 = BitVec.ofInt 64 1073840128) := by
      refine ⟨fun ⟨k, hk2, hkeq⟩ => ?_, fun h1 => absurd (by omega) hNotLui0⟩
      have hi2 : 2 ≤ i := by
        by_cases h0 : i = 0
        · exact absurd h0 hNotLui0
        · by_cases h1 : i = 1
          · exact absurd h1 hNotSll1
          · omega
      exact sim_x6_preserve hrd hrdEq hrd6 (hstfFields.2.2.2.2.2.2.2 6#5) (hSim.x6 ⟨i, hi2, hpc⟩)
    cases ins with
    | lui rd imm =>
      cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
      | base b =>
        cases b with
        | lui rd' imm20 =>
          simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
          obtain ⟨⟨hrd, hrdEq⟩, himmEq⟩ := hMatch
          have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (wrap imm)) with pc := st.pc + 4#64 } := by
            rw [hStepSt, hd]; dsimp only; rw [himmEq, ofInt64_wrap]
          have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
          apply finishReg rd hrd rd' hrdEq (wrap imm) m.ovf hStepEq rfl ?_ ?_ hClint
          · intro ⟨k, hk2, hkeq⟩
            by_cases hi1 : i = 1
            · subst hi1; simp at hGuard
            · have hi2 : 2 ≤ i := by omega
              rw [ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega),
                  ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega), ite_eq_left hi] at hGuard
              exact sim_x6_preserve hrd hrdEq (by simpa using hGuard) (hstfFields.2.2.2.2.2.2.2 6#5) (hSim.x6 ⟨i, hi2, hpc⟩)
          · intro h1
            have hi0 : i = 0 := by omega
            subst hi0
            simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, PhysProofOS.CartPoleBytecode.Instr.lui.injEq] at hGuard
            obtain ⟨rfl, rfl⟩ := hGuard
            rw [readReg3_writeReg3, ← hrdEq]; simp [ofInt64_wrap]
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | _ => simp [instrMatchesStage3, hd] at hMatch
    | opi op rd rs1 imm =>
      cases op with
      | add =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | base b =>
          cases b with
          | addi rd' rs1' imm12 =>
            simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨⟨hrd, hrs1⟩, hrdEq⟩, hrs1Eq⟩, himmEq⟩ := hMatch
            have hVal : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' + imm12.signExtend 64 =
                BitVec.ofInt 64 (wrap (m.reg rs1 + imm)) := by
              rw [hstfFields.2.2.2.2.2.2.2, hSim.regs, ← hrs1Eq,
                  show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                  himmEq, ofInt64_wrap, BitVec.ofInt_add]
            have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (wrap (m.reg rs1 + imm))) with pc := st.pc + 4#64 } := by
              rw [hStepSt, hd]; dsimp only; rw [hVal]
            have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            have h0 : i = 0 → False := fun h => by subst h; simp at hGuard
            have h1 : i = 1 → False := fun h => by subst h; simp at hGuard
            have hrd6 : rd ≠ 6 := by
              rw [ite_eq_right (by intro hc; exact h0 (by simpa using hc)),
                  ite_eq_right (by intro hc; exact h1 (by simpa using hc)), ite_eq_left hi] at hGuard
              simpa using hGuard
            have hx := hNon01 h0 h1 hrd hrdEq hrd6 (BitVec.ofInt 64 (wrap (m.reg rs1 + imm)))
            exact finishReg rd hrd rd' hrdEq (wrap (m.reg rs1 + imm)) (m.ovf || !inRangeB (m.reg rs1 + imm)) hStepEq rfl hx.1 hx.2 hClint
          | _ => simp [instrMatchesStage3, hd] at hMatch
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | xor =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | base b =>
          cases b with
          | xori rd' rs1' imm12 =>
            simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨⟨hrd, hrs1⟩, hrdEq⟩, hrs1Eq⟩, himmEq⟩ := hMatch
            have hVal : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' ^^^ imm12.signExtend 64 =
                BitVec.ofInt 64 (bitXor (m.reg rs1) imm) := by
              rw [hstfFields.2.2.2.2.2.2.2, hSim.regs, ← hrs1Eq,
                  show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                  himmEq, ofInt64_bitXor]
            have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (bitXor (m.reg rs1) imm)) with pc := st.pc + 4#64 } := by
              rw [hStepSt, hd]; dsimp only; rw [hVal]
            have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            have h0 : i = 0 → False := fun h => by subst h; simp at hGuard
            have h1 : i = 1 → False := fun h => by subst h; simp at hGuard
            have hrd6 : rd ≠ 6 := by
              rw [ite_eq_right (by intro hc; exact h0 (by simpa using hc)),
                  ite_eq_right (by intro hc; exact h1 (by simpa using hc)), ite_eq_left hi] at hGuard
              simpa using hGuard
            have hx := hNon01 h0 h1 hrd hrdEq hrd6 (BitVec.ofInt 64 (bitXor (m.reg rs1) imm))
            exact finishReg rd hrd rd' hrdEq (bitXor (m.reg rs1) imm) (m.ovf || false) hStepEq rfl hx.1 hx.2 hClint
          | _ => simp [instrMatchesStage3, hd] at hMatch
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | sll =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | base b =>
          cases b with
          | slli rd' rs1' shamt =>
            simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨hrd, hrs1, himmSh⟩, hrdEq⟩, hrs1Eq⟩ := hMatch
            have hshMod : toU imm % 64 = shamt.toNat := by
              rw [himmSh]; unfold toU; have hs : shamt.toNat < 64 := shamt.isLt; omega
            have hVal : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' <<< shamt.toNat =
                BitVec.ofInt 64 (wrap (m.reg rs1 * 2 ^ (toU imm % 64))) := by
              rw [hstfFields.2.2.2.2.2.2.2, hSim.regs, ← hrs1Eq,
                  show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                  hshMod, ofInt64_wrap, ofInt64_sll]
            have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (wrap (m.reg rs1 * 2 ^ (toU imm % 64)))) with pc := st.pc + 4#64 } := by
              rw [hStepSt, hd]; dsimp only; rw [hVal]
            have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            apply finishReg rd hrd rd' hrdEq (wrap (m.reg rs1 * 2 ^ (toU imm % 64))) (m.ovf || !inRangeB (m.reg rs1 * 2 ^ (toU imm % 64))) hStepEq rfl ?_ ?_ hClint
            · intro ⟨k, hk2, hkeq⟩
              by_cases hi1 : i = 1
              · subst hi1
                have hG1 : PhysProofOS.CartPoleBytecode.Instr.opi .sll rd rs1 imm = .opi .sll 6 6 1 := by
                  simpa using hGuard
                cases hG1
                have hsh1 : shamt.toNat = 1 := by omega
                rw [readReg3_writeReg3, ← hrdEq]
                simp only [show (6#5 == 0#5) = false by decide, beq_self_eq_true, ↓reduceIte]
                rw [← hVal, hstfFields.2.2.2.2.2.2.2, ← hrs1Eq, hSim.x6m (by omega), hsh1]; decide
              · have hi2 : 2 ≤ i := by omega
                rw [ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega),
                    ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega), ite_eq_left hi] at hGuard
                exact sim_x6_preserve hrd hrdEq (by simpa using hGuard) (hstfFields.2.2.2.2.2.2.2 6#5) (hSim.x6 ⟨i, hi2, hpc⟩)
            · intro h1; have hi0 : i = 0 := by omega
              subst hi0; simp at hGuard
          | _ => simp [instrMatchesStage3, hd] at hMatch
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | srl =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | base b =>
          cases b with
          | srli rd' rs1' shamt =>
            simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨hrd, hrs1, himmSh⟩, hrdEq⟩, hrs1Eq⟩ := hMatch
            have hshMod : toU imm % 64 = shamt.toNat := by
              rw [himmSh]; unfold toU; have hs : shamt.toNat < 64 := shamt.isLt; omega
            have hVal : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' >>> shamt.toNat =
                BitVec.ofInt 64 (ofU (toU (m.reg rs1) >>> (toU imm % 64))) := by
              rw [hstfFields.2.2.2.2.2.2.2, hSim.regs, ← hrs1Eq,
                  show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                  hshMod, ofInt64_srl]
            have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (ofU (toU (m.reg rs1) >>> (toU imm % 64)))) with pc := st.pc + 4#64 } := by
              rw [hStepSt, hd]; dsimp only; rw [hVal]
            have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            have h0 : i = 0 → False := fun h => by subst h; simp at hGuard
            have h1 : i = 1 → False := fun h => by subst h; simp at hGuard
            have hrd6 : rd ≠ 6 := by
              rw [ite_eq_right (by intro hc; exact h0 (by simpa using hc)),
                  ite_eq_right (by intro hc; exact h1 (by simpa using hc)), ite_eq_left hi] at hGuard
              simpa using hGuard
            have hx := hNon01 h0 h1 hrd hrdEq hrd6 (BitVec.ofInt 64 (ofU (toU (m.reg rs1) >>> (toU imm % 64))))
            exact finishReg rd hrd rd' hrdEq (ofU (toU (m.reg rs1) >>> (toU imm % 64))) (m.ovf || false) hStepEq rfl hx.1 hx.2 hClint
          | _ => simp [instrMatchesStage3, hd] at hMatch
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | sra =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | base b =>
          cases b with
          | srai rd' rs1' shamt =>
            simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨hrd, hrs1, himmSh⟩, hrdEq⟩, hrs1Eq⟩ := hMatch
            have hshMod : toU imm % 64 = shamt.toNat := by
              rw [himmSh]; unfold toU; have hs : shamt.toNat < 64 := shamt.isLt; omega
            have hVal : BitVec.sshiftRight (readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1') shamt.toNat =
                BitVec.ofInt 64 (wrap (m.reg rs1) / 2 ^ (toU imm % 64)) := by
              rw [hstfFields.2.2.2.2.2.2.2, hSim.regs, ← hrs1Eq,
                  show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                  hshMod, ofInt64_sra]
            have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (wrap (m.reg rs1) / 2 ^ (toU imm % 64))) with pc := st.pc + 4#64 } := by
              rw [hStepSt, hd]; dsimp only; rw [hVal]
            have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            have h0 : i = 0 → False := fun h => by subst h; simp at hGuard
            have h1 : i = 1 → False := fun h => by subst h; simp at hGuard
            have hrd6 : rd ≠ 6 := by
              rw [ite_eq_right (by intro hc; exact h0 (by simpa using hc)),
                  ite_eq_right (by intro hc; exact h1 (by simpa using hc)), ite_eq_left hi] at hGuard
              simpa using hGuard
            have hx := hNon01 h0 h1 hrd hrdEq hrd6 (BitVec.ofInt 64 (wrap (m.reg rs1) / 2 ^ (toU imm % 64)))
            exact finishReg rd hrd rd' hrdEq (wrap (m.reg rs1) / 2 ^ (toU imm % 64)) (m.ovf || false) hStepEq rfl hx.1 hx.2 hClint
          | _ => simp [instrMatchesStage3, hd] at hMatch
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | _ => simp [instrMatchesStage3] at hMatch
    | opr op rd rs1 rs2 =>
      cases op with
      | add =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | base b =>
          cases b with
          | add rd' rs1' rs2' =>
            simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨⟨hrd, hrs1, hrs2⟩, hrdEq⟩, hrs1Eq⟩, hrs2Eq⟩ := hMatch
            have hVal : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' +
                readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs2' =
                BitVec.ofInt 64 (wrap (m.reg rs1 + m.reg rs2)) := by
              rw [hstfFields.2.2.2.2.2.2.2, hstfFields.2.2.2.2.2.2.2, hSim.regs, hSim.regs, ← hrs1Eq, ← hrs2Eq,
                  show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                  show (BitVec.ofNat 5 rs2).toNat = rs2 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs2],
                  ofInt64_wrap, BitVec.ofInt_add]
            have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (wrap (m.reg rs1 + m.reg rs2))) with pc := st.pc + 4#64 } := by
              rw [hStepSt, hd]; dsimp only; rw [hVal]
            have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            have h0 : i = 0 → False := fun h => by subst h; simp at hGuard
            have h1 : i = 1 → False := fun h => by subst h; simp at hGuard
            have hrd6 : rd ≠ 6 := by
              rw [ite_eq_right (by intro hc; exact h0 (by simpa using hc)),
                  ite_eq_right (by intro hc; exact h1 (by simpa using hc)), ite_eq_left hi] at hGuard
              simpa using hGuard
            have hx := hNon01 h0 h1 hrd hrdEq hrd6 (BitVec.ofInt 64 (wrap (m.reg rs1 + m.reg rs2)))
            exact finishReg rd hrd rd' hrdEq (wrap (m.reg rs1 + m.reg rs2)) (m.ovf || !inRangeB (m.reg rs1 + m.reg rs2)) hStepEq rfl hx.1 hx.2 hClint
          | _ => simp [instrMatchesStage3, hd] at hMatch
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | sub =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | base b =>
          cases b with
          | sub rd' rs1' rs2' =>
            simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨⟨hrd, hrs1, hrs2⟩, hrdEq⟩, hrs1Eq⟩, hrs2Eq⟩ := hMatch
            have hVal : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' -
                readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs2' =
                BitVec.ofInt 64 (wrap (m.reg rs1 - m.reg rs2)) := by
              rw [hstfFields.2.2.2.2.2.2.2, hstfFields.2.2.2.2.2.2.2, hSim.regs, hSim.regs, ← hrs1Eq, ← hrs2Eq,
                  show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                  show (BitVec.ofNat 5 rs2).toNat = rs2 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs2],
                  ofInt64_wrap, ofInt64_sub]
            have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (wrap (m.reg rs1 - m.reg rs2))) with pc := st.pc + 4#64 } := by
              rw [hStepSt, hd]; dsimp only; rw [hVal]
            have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            have h0 : i = 0 → False := fun h => by subst h; simp at hGuard
            have h1 : i = 1 → False := fun h => by subst h; simp at hGuard
            have hrd6 : rd ≠ 6 := by
              rw [ite_eq_right (by intro hc; exact h0 (by simpa using hc)),
                  ite_eq_right (by intro hc; exact h1 (by simpa using hc)), ite_eq_left hi] at hGuard
              simpa using hGuard
            have hx := hNon01 h0 h1 hrd hrdEq hrd6 (BitVec.ofInt 64 (wrap (m.reg rs1 - m.reg rs2)))
            exact finishReg rd hrd rd' hrdEq (wrap (m.reg rs1 - m.reg rs2)) (m.ovf || !inRangeB (m.reg rs1 - m.reg rs2)) hStepEq rfl hx.1 hx.2 hClint
          | _ => simp [instrMatchesStage3, hd] at hMatch
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | and =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | base b =>
          cases b with
          | and rd' rs1' rs2' =>
            simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
            obtain ⟨⟨⟨⟨hrd, hrs1, hrs2⟩, hrdEq⟩, hrs1Eq⟩, hrs2Eq⟩ := hMatch
            have hVal : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' &&&
                readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs2' =
                BitVec.ofInt 64 (bitAnd (m.reg rs1) (m.reg rs2)) := by
              rw [hstfFields.2.2.2.2.2.2.2, hstfFields.2.2.2.2.2.2.2, hSim.regs, hSim.regs, ← hrs1Eq, ← hrs2Eq,
                  show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                  show (BitVec.ofNat 5 rs2).toNat = rs2 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs2],
                  ofInt64_bitAnd]
            have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (bitAnd (m.reg rs1) (m.reg rs2))) with pc := st.pc + 4#64 } := by
              rw [hStepSt, hd]; dsimp only; rw [hVal]
            have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            have h0 : i = 0 → False := fun h => by subst h; simp at hGuard
            have h1 : i = 1 → False := fun h => by subst h; simp at hGuard
            have hrd6 : rd ≠ 6 := by
              rw [ite_eq_right (by intro hc; exact h0 (by simpa using hc)),
                  ite_eq_right (by intro hc; exact h1 (by simpa using hc)), ite_eq_left hi] at hGuard
              simpa using hGuard
            have hx := hNon01 h0 h1 hrd hrdEq hrd6 (BitVec.ofInt 64 (bitAnd (m.reg rs1) (m.reg rs2)))
            exact finishReg rd hrd rd' hrdEq (bitAnd (m.reg rs1) (m.reg rs2)) (m.ovf || false) hStepEq rfl hx.1 hx.2 hClint
          | _ => simp [instrMatchesStage3, hd] at hMatch
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | mul =>
        cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
        | mul rd' rs1' rs2' =>
          simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
          obtain ⟨⟨⟨⟨hrd, hrs1, hrs2⟩, hrdEq⟩, hrs1Eq⟩, hrs2Eq⟩ := hMatch
          have hVal : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' *
              readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs2' =
              BitVec.ofInt 64 (wrap (m.reg rs1 * m.reg rs2)) := by
            rw [hstfFields.2.2.2.2.2.2.2, hstfFields.2.2.2.2.2.2.2, hSim.regs, hSim.regs, ← hrs1Eq, ← hrs2Eq,
                show (BitVec.ofNat 5 rs1).toNat = rs1 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs1],
                show (BitVec.ofNat 5 rs2).toNat = rs2 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs2],
                ofInt64_wrap, BitVec.ofInt_mul]
          have hStepEq : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd' (BitVec.ofInt 64 (wrap (m.reg rs1 * m.reg rs2))) with pc := st.pc + 4#64 } := by
            rw [hStepSt, hd]; dsimp only; rw [hVal]
          have hClint : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
          have h0 : i = 0 → False := fun h => by subst h; simp at hGuard
          have h1 : i = 1 → False := fun h => by subst h; simp at hGuard
          have hrd6 : rd ≠ 6 := by
            rw [ite_eq_right (by intro hc; exact h0 (by simpa using hc)),
                ite_eq_right (by intro hc; exact h1 (by simpa using hc)), ite_eq_left hi] at hGuard
            simpa using hGuard
          have hx := hNon01 h0 h1 hrd hrdEq hrd6 (BitVec.ofInt 64 (wrap (m.reg rs1 * m.reg rs2)))
          exact finishReg rd hrd rd' hrdEq (wrap (m.reg rs1 * m.reg rs2)) (m.ovf || !inRangeB (m.reg rs1 * m.reg rs2)) hStepEq rfl hx.1 hx.2 hClint
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | _ => simp [instrMatchesStage3] at hMatch
    | ld rd rs1 imm =>
      cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
      | base b =>
        cases b with
        | ld rd' rs1' imm12 =>
          simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
          obtain ⟨⟨⟨⟨hrd, hrs1⟩, hrdEq⟩, hrs1Eq⟩, himmEq⟩ := hMatch
          have hi2 : 2 ≤ i := by
            by_cases h0 : i = 0
            · subst h0; simp at hGuard
            · by_cases h1 : i = 1
              · subst h1; simp at hGuard
              · omega
          rw [ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega),
              ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega), ite_eq_left hi] at hGuard
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hGuard
          obtain ⟨⟨hrd6, rfl⟩, himmGe, himmLe, himmAl⟩ := hGuard
          have hx6 : readReg3 st 6#5 = CARTPOLE_ARENA_VA := hSim.x6 ⟨i, hi2, hpc⟩
          have hx6m : m.reg 6 = (ARENA_BASE : Int) := by
            have h6 := hSim.regs 6#5; rw [hx6, show (6#5 : BitVec 5).toNat = 6 by decide] at h6
            have h6t := congrArg BitVec.toInt h6; rw [ofInt64_toInt] at h6t
            have hwrapm : wrap (m.reg 6) = m.reg 6 := by
              unfold Mach.reg; simp only [show (6 = 0) = false by decide]
              have := congrArg BitVec.toInt (ofInt64_wrap (m.regs 6))
              rw [ofInt64_toInt, ofInt64_toInt] at this; exact this
            rw [hwrapm] at h6t; simpa [CARTPOLE_ARENA_VA, ARENA_BASE] using h6t.symm
          have hAddrU : toU (m.reg 6 + imm) = ARENA_BASE + imm.toNat := by
            rw [hx6m]; unfold toU; simp only [ARENA_BASE]
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hArenaOk : arenaOK (toU (m.reg 6 + imm)) = true := by
            rw [hAddrU]; unfold arenaOK
            rw [decide_eq_true (by simp only [ARENA_BASE]; omega),
                decide_eq_true (by simp only [ARENA_BASE, ARENA_SIZE]; omega),
                decide_eq_true (by simp only [ARENA_BASE]; omega)]
            rfl
          have hVaEq : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' + imm12.signExtend 64 =
              CARTPOLE_ARENA_VA + BitVec.ofNat 64 imm.toNat := by
            rw [hstfFields.2.2.2.2.2.2.2, ← hrs1Eq, hx6, himmEq]
            congr 1; apply BitVec.eq_of_toNat_eq
            rw [ofInt64_toNat, BitVec.toNat_ofNat]; unfold toU
            rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
          have hStwFields :
              let stw := bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 })
              stw.halted = false ∧ stw.privMode = PRIV_U ∧ stw.satp = CARTPOLE_SATP ∧
              CartPolePmpActive stw ∧ stw.mem = st.mem ∧ stw.mtvec = mtvec0 ∧
              stw.uartTx = uart0 ∧ ∀ r, readReg3 stw r = readReg3 st r := by
            unfold bumpDataWalk; split <;> exact hstfFields
          have hTr := cartPole_translate_arena (bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 }))
            hStwFields.2.1 hStwFields.2.2.1 hStwFields.2.2.2.1
            (by rw [hStwFields.2.2.2.2.1]; exact hSim.pt) imm.toNat (by omega) .read (Or.inl rfl)
          have hStepEq : stepStage3 st =
              { writeReg3 (bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 })) rd'
                  (BitVec.ofInt 64 (wrap (m.mem (ARENA_BASE + imm.toNat)))) with pc := st.pc + 4#64 } := by
            rw [hStepSt, hd]; dsimp only; unfold doLoad3; dsimp only
            rw [hVaEq, hTr.1]; dsimp only
            simp only [hTr.2, ↓reduceIte, hStwFields.2.2.2.2.1,
                hSim.arena imm.toNat (by omega) (by omega), ofInt64_wrap]
          have hClint : clintAccess st = none := by
            unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; dsimp only [dataAccessOf, running]
            have hVaEq0 : readReg3 st rs1' + imm12.signExtend 64 = CARTPOLE_ARENA_VA + BitVec.ofNat 64 imm.toNat := by
              rw [← hstfFields.2.2.2.2.2.2.2 rs1', hVaEq]
            rw [hVaEq0, hTr.1]; dsimp only
            have hNotC : clintAt (CARTPOLE_ARENA_PA + BitVec.ofNat 64 imm.toNat) 8 = none := by
              unfold clintAt MTIMECMP_ADDR MTIME_ADDR
              have hne1 : CARTPOLE_ARENA_PA + BitVec.ofNat 64 imm.toNat ≠ 0x02004000#64 := by
                intro heq; have := congrArg BitVec.toNat heq
                simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
              have hne2 : CARTPOLE_ARENA_PA + BitVec.ofNat 64 imm.toNat ≠ 0x0200BFF8#64 := by
                intro heq; have := congrArg BitVec.toNat heq
                simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
              simp [hne1, hne2]
            rw [hNotC]; rfl
          have hExecEq : execInstr (.ld rd 6 imm) m =
              .run { m with pc := m.pc + 4, regs := setReg m.regs rd (wrap (m.mem (ARENA_BASE + imm.toNat))) } := by
            unfold execInstr; dsimp only; rw [hArenaOk, ite_eq_left rfl, hAddrU]
          refine ⟨{ m with pc := m.pc + 4, regs := setReg m.regs rd (wrap (m.mem (ARENA_BASE + imm.toNat))) },
            hStepCB.trans hExecEq, ?_, hNextPcNat, hIrqNone, hClint⟩
          rw [hStepEq]
          have hwrF :
              let stw := bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 })
              let st' := { writeReg3 stw rd' (BitVec.ofInt 64 (wrap (m.mem (ARENA_BASE + imm.toNat)))) with pc := st.pc + 4#64 }
              st'.halted = false ∧ st'.privMode = PRIV_U ∧ st'.satp = CARTPOLE_SATP ∧
              CartPolePmpActive st' ∧ st'.mem = st.mem ∧ st'.mtvec = mtvec0 ∧ st'.uartTx = uart0 := by
            dsimp only; unfold writeReg3; split <;>
              exact ⟨hStwFields.1, hStwFields.2.1, hStwFields.2.2.1, hStwFields.2.2.2.1,
                     hStwFields.2.2.2.2.1, hStwFields.2.2.2.2.2.1, hStwFields.2.2.2.2.2.2.1⟩
          refine {
            halted := hwrF.1
            priv := hwrF.2.1
            pc := hNextPc
            idx := ⟨i + 1, by omega, hNextPcNat⟩
            x6 := fun _ => sim_x6_preserve hrd hrdEq hrd6 (hStwFields.2.2.2.2.2.2.2 6#5) hx6
            x6m := fun h1 => by dsimp only at h1; omega
            satp := hwrF.2.2.1
            pmp := hwrF.2.2.2.1
            pt := by rw [hwrF.2.2.2.2.1]; exact hSim.pt
            codeL := by rw [hwrF.2.2.2.2.1]; exact hSim.codeL
            mtvec := hwrF.2.2.2.2.2.1
            uart := hwrF.2.2.2.2.2.2
            regs := fun r => by
              change readReg3 (writeReg3 _ rd' _) r = _
              rw [readReg3_writeReg3, hStwFields.2.2.2.2.2.2.2, hSim.regs, mach_reg_setReg m (m.pc + 4) m.ovf rd hrd _ r, hrdEq]
            arena := by rw [hwrF.2.2.2.2.1]; exact hSim.arena
            frame := by rw [hwrF.2.2.2.2.1]; exact hSim.frame
          }
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | _ => simp [instrMatchesStage3, hd] at hMatch
    | sd rs1 rs2 imm =>
      cases hd : decodeStage3 (BitVec.ofNat 32 code[i]) with
      | base b =>
        cases b with
        | sd rs1' rs2' imm12 =>
          simp only [instrMatchesStage3, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
          obtain ⟨⟨⟨⟨hrs1, hrs2⟩, hrs1Eq⟩, hrs2Eq⟩, himmEq⟩ := hMatch
          have hi2 : 2 ≤ i := by
            by_cases h0 : i = 0
            · subst h0; simp at hGuard
            · by_cases h1 : i = 1
              · subst h1; simp at hGuard
              · omega
          rw [ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega),
              ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega), ite_eq_left hi] at hGuard
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGuard
          obtain ⟨⟨rfl, rfl⟩, _⟩ := hGuard
          have hx6 : readReg3 st 6#5 = CARTPOLE_ARENA_VA := hSim.x6 ⟨i, hi2, hpc⟩
          have hx6m : m.reg 6 = (ARENA_BASE : Int) := by
            have h6 := hSim.regs 6#5; rw [hx6, show (6#5 : BitVec 5).toNat = 6 by decide] at h6
            have h6t := congrArg BitVec.toInt h6; rw [ofInt64_toInt] at h6t
            have hwrapm : wrap (m.reg 6) = m.reg 6 := by
              unfold Mach.reg; simp only [show (6 = 0) = false by decide]
              have := congrArg BitVec.toInt (ofInt64_wrap (m.regs 6))
              rw [ofInt64_toInt, ofInt64_toInt] at this; exact this
            rw [hwrapm] at h6t; simpa [CARTPOLE_ARENA_VA, ARENA_BASE] using h6t.symm
          have hAddrU : toU (m.reg 6 + 32) = ARENA_BASE + 32 := by rw [hx6m]; decide
          have hArenaOk : arenaOK (toU (m.reg 6 + 32)) = true := by rw [hAddrU]; decide
          have hVaEq : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs1' + imm12.signExtend 64 =
              CARTPOLE_ARENA_VA + BitVec.ofNat 64 32 := by
            rw [hstfFields.2.2.2.2.2.2.2, ← hrs1Eq, hx6, himmEq]; rfl
          have hValEq : readReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rs2' =
              BitVec.ofInt 64 (m.reg rs2) := by
            rw [hstfFields.2.2.2.2.2.2.2, hSim.regs, ← hrs2Eq,
                show (BitVec.ofNat 5 rs2).toNat = rs2 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs2]]
          have hStwFields :
              let stw := bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 })
              stw.halted = false ∧ stw.privMode = PRIV_U ∧ stw.satp = CARTPOLE_SATP ∧
              CartPolePmpActive stw ∧ stw.mem = st.mem ∧ stw.mtvec = mtvec0 ∧
              stw.uartTx = uart0 ∧ ∀ r, readReg3 stw r = readReg3 st r := by
            unfold bumpDataWalk; split <;> exact hstfFields
          have hTr := cartPole_translate_arena (bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 }))
            hStwFields.2.1 hStwFields.2.2.1 hStwFields.2.2.2.1
            (by rw [hStwFields.2.2.2.2.1]; exact hSim.pt) 32 (by decide) .write (Or.inr rfl)
          have hStepEq : stepStage3 st =
              { bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 }) with
                  mem := writeU64 st.mem (CARTPOLE_ARENA_PA + 32#64) (BitVec.ofInt 64 (m.reg rs2)),
                  pc := st.pc + 4#64 } := by
            rw [hStepSt, hd]; dsimp only; unfold doStore3; dsimp only
            rw [hVaEq, hTr.1]; dsimp only
            rw [hTr.2, ite_eq_left rfl, hStwFields.2.2.2.2.1, hValEq]; rfl
          have hClint : clintAccess st = none := by
            unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; dsimp only [dataAccessOf, running]
            have hVaEq0 : readReg3 st rs1' + imm12.signExtend 64 = CARTPOLE_ARENA_VA + BitVec.ofNat 64 32 := by
              rw [← hstfFields.2.2.2.2.2.2.2 rs1', hVaEq]
            rw [hVaEq0, hTr.1]; dsimp only
            have hNotC : clintAt (CARTPOLE_ARENA_PA + BitVec.ofNat 64 32) 8 = none := by decide
            rw [hNotC]; rfl
          have hExecEq : execInstr (.sd 6 rs2 32) m =
              .run { m with pc := m.pc + 4, mem := setReg m.mem (ARENA_BASE + 32) (m.reg rs2) } := by
            unfold execInstr; dsimp only; rw [hArenaOk, ite_eq_left rfl, hAddrU]
          have hOutFrame : ∀ a, ¬ inOutputSlot a →
              writeU64 st.mem (CARTPOLE_ARENA_PA + 32#64) (BitVec.ofInt 64 (m.reg rs2)) a = st.mem a := by
            intro a hNotOut
            apply writeU64_eq_other; intro j hj heq; apply hNotOut
            unfold inOutputSlot; rw [heq]
            simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          refine ⟨{ m with pc := m.pc + 4, mem := setReg m.mem (ARENA_BASE + 32) (m.reg rs2) },
            hStepCB.trans hExecEq, ?_, hNextPcNat, hIrqNone, hClint⟩
          rw [hStepEq]
          refine {
            halted := hStwFields.1
            priv := hStwFields.2.1
            pc := hNextPc
            idx := ⟨i + 1, by omega, hNextPcNat⟩
            x6 := fun _ => (hStwFields.2.2.2.2.2.2.2 6#5).trans hx6
            x6m := fun h1 => by dsimp only at h1; omega
            satp := hStwFields.2.2.1
            pmp := hStwFields.2.2.2.1
            pt := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hSim.pt.1
              · rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hSim.pt.2.1
              · rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hSim.pt.2.2.1
              · rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hSim.pt.2.2.2
            codeL := fun k hk => by
              rw [readU32_of_mem_eq (m2 := st.mem) (fun j hj => hOutFrame _ (by
                unfold inOutputSlot
                simp only [CARTPOLE_CODE_PA, DOMA_CODE_BASE, CARTPOLE_ARENA_PA, DOMA_DATA_BASE,
                  BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
                have hkLen : k < 242 := by simp [hLen] at hk; exact hk
                intro ⟨hlo, hhi⟩; omega))]
              exact hSim.codeL k hk
            mtvec := hStwFields.2.2.2.2.2.1
            uart := hStwFields.2.2.2.2.2.2.1
            regs := fun r => (hStwFields.2.2.2.2.2.2.2 r).trans (hSim.regs r)
            arena := fun off hoff hAl => by
              dsimp only
              simp only [setReg, Nat.add_left_cancel_iff]
              by_cases h32 : off = 32
              · subst h32; simp only [↓reduceIte]; exact readU64_writeU64_same _ _ _
              · simp only [h32, ↓reduceIte]
                rw [readU64_writeU64_disjoint _ _ _ _ (by
                  simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                  (by decide)
                  (by simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
                exact hSim.arena off hoff hAl
            frame := fun a hNotOut => (hOutFrame a hNotOut).trans (hSim.frame a hNotOut)
          }
        | _ => simp [instrMatchesStage3, hd] at hMatch
      | _ => simp [instrMatchesStage3, hd] at hMatch
    | ecall =>
      by_cases hi0 : i = 0
      · subst hi0; simp at hGuard
      · by_cases hi1 : i = 1
        · subst hi1; simp at hGuard
        · rw [ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega),
              ite_eq_right (by intro hc; simp only [beq_iff_eq] at hc; omega), ite_eq_left hi] at hGuard; cases hGuard

private theorem sim_run_helper {code : List Nat} (hSafe : codePayloadSafe code = true)
    (n : Nat) (hn : n ≤ 241)
    {st : Stage3State} {m : Mach} {mem0 : BitVec 64 → BitVec 8} {uart0 : List (BitVec 8)} {mtvec0 : BitVec 64}
    (hSim : Sim code st m mem0 uart0 mtvec0) {i0 : Nat} (hi0 : i0 + n ≤ 241) (hpc : m.pc = CODE_BASE + 4 * i0) :
    ∃ m', PhysProofOS.CartPoleBytecode.run code n m = .run m' ∧
      Sim code (runStage3 n st) m' mem0 uart0 mtvec0 ∧
      m'.pc = CODE_BASE + 4 * (i0 + n) ∧
      (∀ j, j < n → (runStage3 j st).halted = false ∧ irqAccess (runStage3 j st) = none ∧ clintAccess (runStage3 j st) = none) := by
  induction n generalizing st m i0 with
  | zero =>
    exact ⟨m, rfl, hSim, by simpa using hpc, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    obtain ⟨m1, hstep, hSim1, hpc1, hIrq0, hClint0⟩ := sim_step_helper hSafe hSim (by omega) hpc
    obtain ⟨m', hrun, hSim', hpc', hAll⟩ := ih (by omega) hSim1 (i0 := i0 + 1) (by omega) hpc1
    refine ⟨m', ?_, hSim', by omega, fun j hj => ?_⟩
    · unfold PhysProofOS.CartPoleBytecode.run; rw [hstep]; exact hrun
    · cases j with
      | zero => exact ⟨hSim.halted, hIrq0, hClint0⟩
      | succ j => exact hAll j (Nat.lt_of_succ_lt_succ hj)

private theorem sim_ecall_step {code : List Nat} (hSafe : codePayloadSafe code = true)
    {st : Stage3State} {m : Mach} {mem0 : BitVec 64 → BitVec 8} {uart0 : List (BitVec 8)} {mtvec0 : BitVec 64}
    (hSim : Sim code st m mem0 uart0 mtvec0) (hpc : m.pc = CODE_BASE + 4 * 241) :
    let st' := stepStage3 st
    st'.halted = false ∧
    st'.privMode = PRIV_M ∧
    st'.mcause = CAUSE_ECALL_U ∧
    st'.mepc = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241) ∧
    st'.mtval = 0#64 ∧
    st'.pc = mtvec0 &&& ~~~3#64 ∧
    st'.pmpcfg0 = CARTPOLE_PMPCFG0 ∧
    st'.pmpaddr0 = CARTPOLE_PMPADDR0 ∧
    st'.mem = st.mem ∧
    st'.uartTx = uart0 ∧
    (∀ r, readReg3 st' r = readReg3 st r) ∧
    irqAccess st = none ∧ clintAccess st = none := by
  simp only [codePayloadSafe, Bool.and_eq_true, decide_eq_true_eq] at hSafe
  obtain ⟨hLen, hLoop⟩ := hSafe
  have h241Len : 241 < code.length := by omega
  have hws := checkPayloadLoop_get code 0 241 h241Len hLoop
  simp only [Nat.zero_add] at hws
  unfold wordPayloadSafe at hws
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hws
  obtain ⟨_, hws2⟩ := hws
  cases hdec : PhysProofOS.CartPoleBytecode.decode code[241] with
  | none => rw [hdec] at hws2; cases hws2
  | some ins =>
    rw [hdec] at hws2
    simp only [Bool.and_eq_true, show (241 == 0) = false by decide, show (241 == 1) = false by decide,
      Bool.false_eq_true, show ¬ (241 < 241) by decide, ↓reduceIte, decide_eq_true_eq] at hws2
    obtain ⟨hMatch, rfl⟩ := hws2
    have hd : decodeStage3 (BitVec.ofNat 32 code[241]) = .base .ecall := by
      cases h : decodeStage3 (BitVec.ofNat 32 code[241]) with
      | base b => cases b <;> first | rfl | (simp [instrMatchesStage3, h] at hMatch)
      | _ => simp [instrMatchesStage3, h] at hMatch
    have hpcVa : st.pc = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241) := by
      rw [hSim.pc, hpc, CARTPOLE_CODE_VA]
      apply BitVec.eq_of_toNat_eq
      simp only [CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hTrans := cartPole_translate_code st hSim.priv hSim.satp hSim.pmp hSim.pt (4 * 241) (by decide)
    have hstf :
        let stf := bumpWalk { st with mcycle := st.mcycle + 1 }
        stf.halted = false ∧ stf.privMode = PRIV_U ∧ stf.satp = CARTPOLE_SATP ∧
        CartPolePmpActive stf ∧ stf.pc = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241) ∧
        stf.mtvec = mtvec0 ∧ stf.mem = st.mem ∧ stf.uartTx = uart0 ∧ ∀ r, readReg3 stf r = readReg3 st r := by
      unfold bumpWalk; split <;> exact ⟨hSim.halted, hSim.priv, hSim.satp, hSim.pmp, hpcVa, hSim.mtvec, rfl, hSim.uart, fun _ => rfl⟩
    have hTransF : translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec =
        .ok (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * 241)) := by
      have h := (cartPole_translate_code (bumpWalk { st with mcycle := st.mcycle + 1 })
        hstf.2.1 hstf.2.2.1 hstf.2.2.2.1
        (by rw [hstf.2.2.2.2.2.2.1]; exact hSim.pt) (4 * 241) (by decide)).1
      rwa [← hpcVa] at h
    have hWord : readU32 st.mem (CARTPOLE_CODE_PA + BitVec.ofNat 64 (4 * 241)) = BitVec.ofNat 32 code[241] := by
      have hiM : 241 < (code.map (BitVec.ofNat 32)).length := by simp [h241Len]
      simpa [List.getElem_map] using hSim.codeL 241 hiM
    have hFetchS : PhysProofISA.Stage3Irq.fetchWord st = some (BitVec.ofNat 32 code[241]) := by
      unfold PhysProofISA.Stage3Irq.fetchWord
      rw [hTransF]; dsimp only; rw [hTrans.2, ite_eq_left rfl, hWord]
    have hStepEq : stepStage3 st = trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_ECALL_U 0#64 := by
      unfold stepStage3
      have hstop : st.stopped = false := hSim.halted
      rw [ite_eq_right (by rw [hstop]; decide)]; dsimp only
      rw [hTransF]; dsimp only
      rw [hTrans.2, Bool.not_true, ite_eq_right (fun h => Bool.false_ne_true h), hstf.2.2.2.2.2.2.1, hWord, hd]
      simp [hstf.2.1]
    have hIrqNone : irqAccess st = none := by unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
    have hClintNone : clintAccess st = none := by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
    dsimp only; rw [hStepEq]; unfold trap3
    split <;> exact ⟨hstf.1, rfl, rfl, hstf.2.2.2.2.1, rfl, by rw [hstf.2.2.2.2.2.1],
      hstf.2.2.2.1.1, hstf.2.2.2.1.2.1, hstf.2.2.2.2.2.2.1, hstf.2.2.2.2.2.2.2.1, hstf.2.2.2.2.2.2.2.2, hIrqNone, hClintNone⟩

private theorem cb_run_add (code : List Nat) (a b : Nat) (m : Mach) :
    PhysProofOS.CartPoleBytecode.run code (a + b) m =
      match PhysProofOS.CartPoleBytecode.run code a m with
      | .run m' => PhysProofOS.CartPoleBytecode.run code b m'
      | o => o := by
  induction a generalizing m with
  | zero => simp [PhysProofOS.CartPoleBytecode.run]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    change (match PhysProofOS.CartPoleBytecode.step code m with
      | .run m' => PhysProofOS.CartPoleBytecode.run code (a + b) m' | o => o) =
      match (match PhysProofOS.CartPoleBytecode.step code m with
        | .run m' => PhysProofOS.CartPoleBytecode.run code a m' | o => o) with
      | .run m' => PhysProofOS.CartPoleBytecode.run code b m' | o => o
    cases PhysProofOS.CartPoleBytecode.step code m with
    | run m' => exact ih m'
    | halt _ => rfl
    | fault => rfl

private theorem cb_step_ecall {code : List Nat} (hSafe : codePayloadSafe code = true)
    {m mHalt : Mach} (hpc : m.pc = CODE_BASE + 4 * 241)
    (hHalt : PhysProofOS.CartPoleBytecode.step code m = .halt mHalt) :
    mHalt = m := by
  simp only [codePayloadSafe, Bool.and_eq_true, decide_eq_true_eq] at hSafe
  obtain ⟨hLen, hLoop⟩ := hSafe
  have h241Len : 241 < code.length := by omega
  have hws := checkPayloadLoop_get code 0 241 h241Len hLoop
  simp only [Nat.zero_add] at hws
  unfold wordPayloadSafe at hws
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hws
  obtain ⟨_, hws2⟩ := hws
  cases hdec : PhysProofOS.CartPoleBytecode.decode code[241] with
  | none => rw [hdec] at hws2; cases hws2
  | some ins =>
    rw [hdec] at hws2
    simp only [Bool.and_eq_true, show (241 == 0) = false by decide, show (241 == 1) = false by decide,
      Bool.false_eq_true, show ¬ (241 < 241) by decide, ↓reduceIte, decide_eq_true_eq] at hws2
    obtain ⟨_, rfl⟩ := hws2
    have hFetch : PhysProofOS.CartPoleBytecode.fetch code m.pc = some code[241] := by
      unfold PhysProofOS.CartPoleBytecode.fetch; rw [hpc]
      rw [ite_eq_left (by decide), show (CODE_BASE + 4 * 241 - CODE_BASE) / 4 = 241 by decide]
      exact nth_eq_getElem code 241 h241Len
    unfold PhysProofOS.CartPoleBytecode.step at hHalt
    rw [hFetch] at hHalt; dsimp only at hHalt; rw [hdec] at hHalt; dsimp only [execInstr] at hHalt
    by_cases h17 : m.reg 17 = 93
    · rw [ite_eq_left h17] at hHalt; exact (Out.halt.inj hHalt).symm
    · rw [ite_eq_right h17] at hHalt; cases hHalt

private theorem runStage3_add (a b : Nat) (st : Stage3State) :
    runStage3 (a + b) st = runStage3 b (runStage3 a st) := by
  induction a generalizing st with
  | zero => simp [runStage3]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, runStage3, runStage3, ih]

private theorem runStage3_halted_stays (n : Nat) {st : Stage3State} (h : st.halted = true) :
    runStage3 n st = st := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runStage3]
    have hs : stepStage3 st = st := by
      unfold stepStage3; have : st.stopped = true := h; rw [ite_eq_left this]
    rw [hs, ih]

private theorem mk_initial_sim {code : List Nat}
    {st : Stage3State}
    (hHalted : st.halted = false) (hPriv : st.privMode = PRIV_U) (hPc : st.pc = CARTPOLE_CODE_VA)
    (hSatp : st.satp = CARTPOLE_SATP) (hPmp : CartPolePmpActive st) (hPt : CartPolePtValid st.mem)
    (hCode : WordsLoaded st.mem CARTPOLE_CODE_PA (code.map (BitVec.ofNat 32))) :
    let regs0 : Nat → Int := fun r => if r < 32 then (readReg3 st (BitVec.ofNat 5 r)).toInt else 0
    let mem0 : Nat → Int := fun q =>
      if ARENA_BASE ≤ q ∧ q < ARENA_BASE + 4096 ∧ q % 8 = 0 then
        (readU64 st.mem (CARTPOLE_ARENA_PA + BitVec.ofNat 64 (q - ARENA_BASE))).toInt
      else 0
    Sim code st (initMach regs0 mem0) st.mem st.uartTx st.mtvec := by
  intro regs0 mem0
  refine {
    halted := hHalted
    priv := hPriv
    pc := hPc
    idx := ⟨0, by decide, by simp [initMach]⟩
    x6 := fun ⟨i, hi, hpc⟩ => by simp [initMach] at hpc; omega
    x6m := fun h => by simp [initMach] at h
    satp := hSatp
    pmp := hPmp
    pt := hPt
    codeL := hCode
    mtvec := rfl
    uart := rfl
    regs := fun r => by
      unfold Mach.reg initMach
      by_cases hr0 : r = 0#5
      · subst hr0; simp [readReg3]
      · have hr0n : r.toNat ≠ 0 := fun h => hr0 (BitVec.eq_of_toNat_eq h)
        have hrLt : r.toNat < 32 := r.isLt
        simp only [hr0n, ↓reduceIte, regs0, hrLt, ofInt64_wrap, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
    arena := fun off hoff hAl => by
      have hcond : ARENA_BASE ≤ ARENA_BASE + off ∧ ARENA_BASE + off < ARENA_BASE + 4096 ∧
          (ARENA_BASE + off) % 8 = 0 := by simp only [ARENA_BASE]; omega
      simp only [initMach, mem0, hcond, Nat.add_sub_cancel_left]
      exact BitVec.ofInt_toInt.symm
    frame := fun _ _ => rfl
  }

/-! ### Part 2.8: Symbolic 54-Step M-Mode Boot ROM Verifier and `wfi` Halt -/

private structure BootSym where
  idx      : Nat
  pc       : BitVec 64
  t0       : Option (BitVec 64)
  t1       : Option (BitVec 64)
  pmpcfg0  : BitVec 64
  pmpaddr0 : BitVec 64
  pmpaddr1 : BitVec 64
  pmpaddr2 : BitVec 64
  pmpaddr3 : BitVec 64
  satp     : BitVec 64
  mtvec    : BitVec 64
  mepc     : BitVec 64
  mstatus  : BitVec 64
  priv     : BitVec 2
  pteL2    : Option (BitVec 64)
  pteL1    : Option (BitVec 64)
  pteCode  : Option (BitVec 64)
  pteData  : Option (BitVec 64)
  deriving DecidableEq

private def bootSymRead (bs : BootSym) (r : BitVec 5) : Option (BitVec 64) :=
  if r == 0#5 then some 0#64
  else if r == rT0 then bs.t0
  else if r == rT1 then bs.t1
  else none

private def bootSymWrite (bs : BootSym) (r : BitVec 5) (v : BitVec 64) : Option BootSym :=
  if r == 0#5 then some bs
  else if r == rT0 then some { bs with t0 := some v }
  else if r == rT1 then some { bs with t1 := some v }
  else none

private def bootSymWriteCsr (bs : BootSym) (csr : BitVec 12) (v : BitVec 64) : Option BootSym :=
  if csr == CSR_PMPADDR0 then some { bs with pmpaddr0 := v &&& 0x003FFFFFFFFFFFFF#64 }
  else if csr == CSR_PMPADDR1 then some { bs with pmpaddr1 := v &&& 0x003FFFFFFFFFFFFF#64 }
  else if csr == CSR_PMPADDR2 then some { bs with pmpaddr2 := v &&& 0x003FFFFFFFFFFFFF#64 }
  else if csr == CSR_PMPADDR3 then some { bs with pmpaddr3 := v &&& 0x003FFFFFFFFFFFFF#64 }
  else if csr == CSR_PMPCFG0 then some { bs with pmpcfg0 := writePmpCfg0Locked bs.pmpcfg0 v }
  else if csr == CSR_SATP then some { bs with satp := legalSatp bs.satp v }
  else if csr == CSR_MTVEC then some { bs with mtvec := legalTvec bs.mtvec v }
  else if csr == CSR_MEPC then some { bs with mepc := legalEpc v }
  else if csr == CSR_MSTATUS then some { bs with mstatus := legalMstatus bs.mstatus v }
  else none

private def bootSymStep (bs : BootSym) : Option BootSym :=
  if bs.priv != PRIV_M || bs.idx >= 54 then none
  else if bs.pmpcfg0 != 0#64 && (bs.pmpcfg0 != CARTPOLE_PMPCFG0 || bs.pmpaddr0 != CARTPOLE_PMPADDR0) then none
  else if bs.mstatus.getLsbD 17 then none
  else match cartpoleBootRom[bs.idx]? with
  | none => none
  | some w =>
    let nextPc := bs.pc + 4#64
    match decodeStage3 w with
    | .base (.auipc rd imm20) =>
      match bootSymWrite bs rd (bs.pc + (imm20 ++ 0#12).signExtend 64) with
      | some bs' => some { bs' with idx := bs.idx + 1, pc := nextPc }
      | none => none
    | .base (.lui rd imm20) =>
      match bootSymWrite bs rd ((imm20 ++ 0#12).signExtend 64) with
      | some bs' => some { bs' with idx := bs.idx + 1, pc := nextPc }
      | none => none
    | .base (.addi rd rs1 imm12) =>
      match bootSymRead bs rs1 with
      | some a =>
        match bootSymWrite bs rd (a + imm12.signExtend 64) with
        | some bs' => some { bs' with idx := bs.idx + 1, pc := nextPc }
        | none => none
      | none => none
    | .base (.ori rd rs1 imm12) =>
      match bootSymRead bs rs1 with
      | some a =>
        match bootSymWrite bs rd (a ||| imm12.signExtend 64) with
        | some bs' => some { bs' with idx := bs.idx + 1, pc := nextPc }
        | none => none
      | none => none
    | .base (.slli rd rs1 shamt) =>
      match bootSymRead bs rs1 with
      | some a =>
        match bootSymWrite bs rd (a <<< shamt.toNat) with
        | some bs' => some { bs' with idx := bs.idx + 1, pc := nextPc }
        | none => none
      | none => none
    | .base (.or rd rs1 rs2) =>
      match bootSymRead bs rs1, bootSymRead bs rs2 with
      | some a, some b =>
        match bootSymWrite bs rd (a ||| b) with
        | some bs' => some { bs' with idx := bs.idx + 1, pc := nextPc }
        | none => none
      | _, _ => none
    | .base (.sd rs1 rs2 imm12) =>
      if bs.pmpcfg0 != 0#64 then none
      else match bootSymRead bs rs1, bootSymRead bs rs2 with
      | some a, some v =>
        let addr := a + imm12.signExtend 64
        if addr == CARTPOLE_PT_L2_PA + 16#64 then
          some { bs with idx := bs.idx + 1, pc := nextPc, pteL2 := some v }
        else if addr == CARTPOLE_PT_L1_PA then
          some { bs with idx := bs.idx + 1, pc := nextPc, pteL1 := some v }
        else if addr == CARTPOLE_PT_L0_PA + 256#64 then
          some { bs with idx := bs.idx + 1, pc := nextPc, pteCode := some v }
        else if addr == CARTPOLE_PT_L0_PA + 384#64 then
          some { bs with idx := bs.idx + 1, pc := nextPc, pteData := some v }
        else none
      | _, _ => none
    | .base (.csrrw rd rs1 csr) =>
      if rd != 0#5 then none
      else if (csr == CSR_PMPADDR0 || csr == CSR_PMPADDR1 || csr == CSR_PMPADDR2 || csr == CSR_PMPADDR3) &&
          bs.pmpcfg0 != 0#64 then none
      else match bootSymRead bs rs1 with
      | some nw =>
        match bootSymWriteCsr bs csr nw with
        | some bs' => some { bs' with idx := bs.idx + 1, pc := nextPc }
        | none => none
      | none => none
    | .base (.csrrc rd rs1 csr) =>
      if rd != 0#5 || csr != CSR_MSTATUS || rs1 == 0#5 then none
      else match bootSymRead bs rs1 with
      | some mask =>
        match bootSymWriteCsr bs csr (bs.mstatus &&& ~~~mask) with
        | some bs' => some { bs' with idx := bs.idx + 1, pc := nextPc }
        | none => none
      | none => none
    | .sfenceVma _ _ =>
      some { bs with idx := bs.idx + 1, pc := nextPc }
    | .base .mret =>
      let mpp := bs.mstatus.extractLsb' 11 2
      if mpp != PRIV_U then none
      else some { bs with idx := bs.idx + 1, priv := mpp, mstatus := mstatusMret bs.mstatus, pc := legalEpc bs.mepc }
    | _ => none

private def bootSymRun : Nat → BootSym → Option BootSym
  | 0, bs => some bs
  | n + 1, bs =>
    match bootSymStep bs with
    | some bs' => bootSymRun n bs'
    | none => none

private def bootSymInit : BootSym where
  idx := 0
  pc := CARTPOLE_ROM_PA
  t0 := none
  t1 := none
  pmpcfg0 := 0#64
  pmpaddr0 := 0#64
  pmpaddr1 := 0#64
  pmpaddr2 := 0#64
  pmpaddr3 := 0#64
  satp := 0#64
  mtvec := 0#64
  mepc := 0#64
  mstatus := 0x0000000A00001800#64
  priv := PRIV_M
  pteL2 := none
  pteL1 := none
  pteCode := none
  pteData := none

private def bootSymEnd : BootSym where
  idx := 54
  pc := CARTPOLE_CODE_VA
  t0 := some 0x1800#64
  t1 := some 0x00080008#64
  pmpcfg0 := CARTPOLE_PMPCFG0
  pmpaddr0 := CARTPOLE_PMPADDR0
  pmpaddr1 := CARTPOLE_PMPADDR1
  pmpaddr2 := CARTPOLE_PMPADDR2
  pmpaddr3 := CARTPOLE_PMPADDR3
  satp := CARTPOLE_SATP
  mtvec := CARTPOLE_TRAP_PA
  mepc := CARTPOLE_CODE_VA
  mstatus := mstatusMret (legalMstatus 0x0000000A00001800#64 (0x0000000A00001800#64 &&& ~~~0x1800#64))
  priv := PRIV_U
  pteL2 := some CARTPOLE_PTE_L2
  pteL1 := some CARTPOLE_PTE_L1
  pteCode := some CARTPOLE_PTE_CODE
  pteData := some CARTPOLE_PTE_DATA

private theorem bootSymRun_54 : bootSymRun 54 bootSymInit = some bootSymEnd := by decide +kernel

private structure BootMatch (bs : BootSym) (st : Stage3State) (mem0 : BitVec 64 → BitVec 8) : Prop where
  halted   : st.halted = false
  priv     : st.privMode = bs.priv
  pc       : st.pc = bs.pc
  pcIdx    : bs.priv = PRIV_M → bs.pc = CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * bs.idx)
  uart     : st.uartTx = []
  pmpcfg0  : st.pmpcfg0 = bs.pmpcfg0
  pmpaddr0 : st.pmpaddr0 = bs.pmpaddr0
  pmpaddr1 : st.pmpaddr1 = bs.pmpaddr1
  pmpaddr2 : st.pmpaddr2 = bs.pmpaddr2
  pmpaddr3 : st.pmpaddr3 = bs.pmpaddr3
  satp     : st.satp = bs.satp
  mtvec    : st.mtvec = bs.mtvec
  mepc     : st.mepc = bs.mepc
  mstatus  : st.mstatus = bs.mstatus
  t0       : ∀ v, bs.t0 = some v → readReg3 st rT0 = v
  t1       : ∀ v, bs.t1 = some v → readReg3 st rT1 = v
  pteL2    : ∀ v, bs.pteL2 = some v → readU64 st.mem (CARTPOLE_PT_L2_PA + 16#64) = v
  pteL1    : ∀ v, bs.pteL1 = some v → readU64 st.mem CARTPOLE_PT_L1_PA = v
  pteCode  : ∀ v, bs.pteCode = some v → readU64 st.mem (CARTPOLE_PT_L0_PA + 256#64) = v
  pteData  : ∀ v, bs.pteData = some v → readU64 st.mem (CARTPOLE_PT_L0_PA + 384#64) = v
  lowMem   : ∀ a, a.toNat < 0x80008000 → st.mem a = mem0 a

private theorem boot_pmp_allow_mmode_zero (st : Stage3State) (hCfg : st.pmpcfg0 = 0#64)
    (a : BitVec 64) (acc : BitVec 8) : pmpAllow8 st PRIV_M a acc = true := by
  unfold pmpAllow8 pmpAllow8Raw
  rw [hCfg]; dsimp only
  have hm8 (k : Nat) (p c : BitVec 64) : pmpEntryMatch ((0#64 : BitVec 64).extractLsb' k 8) p c a = false := by
    have : (0#64 : BitVec 64).extractLsb' k 8 = 0x00#8 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [this]; exact pmpEntryMatch_zero p c a
  rw [hm8 0, hm8 8, hm8 16, hm8 24, hm8 32, hm8 40, hm8 48, hm8 56]
  simp only [Bool.false_eq_true, ↓reduceIte]; rfl

private theorem boot_pmp_allow_mmode (st : Stage3State)
    (hCfg : st.pmpcfg0 = 0#64 ∨ (st.pmpcfg0 = CARTPOLE_PMPCFG0 ∧ st.pmpaddr0 = CARTPOLE_PMPADDR0))
    (a : BitVec 64) (ha : inMModeRom a = true) (acc : BitVec 8) :
    pmpAllow8 st PRIV_M a acc = true := by
  rcases hCfg with h0 | ⟨hc, ha0⟩
  · exact boot_pmp_allow_mmode_zero st h0 a acc
  · unfold pmpAllow8 pmpAllow8Raw
    rw [hc, ha0]; dsimp only
    have e0 : CARTPOLE_PMPCFG0.extractLsb' 0 8 = 0x18#8 := by decide
    rw [e0]
    have hm0 : pmpEntryMatch 0x18#8 0#64 CARTPOLE_PMPADDR0 a = inMModeRom a := by
      simpa [pmpEntryMatch, CARTPOLE_PMPADDR0, STAGE1_PMPADDR0] using stage1_napot0_iff a
    rw [hm0, ha, ite_eq_left rfl]
    unfold pmpCheckCfg; rfl

private theorem boot_translate_mmode_rom (st : Stage3State)
    (hPriv : st.privMode = PRIV_M)
    (hCfg : st.pmpcfg0 = 0#64 ∨ (st.pmpcfg0 = CARTPOLE_PMPCFG0 ∧ st.pmpaddr0 = CARTPOLE_PMPADDR0))
    (i : Nat) (hi : i < 55) :
    translateStage3 st (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i)) 4 .exec =
      .ok (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i)) ∧
    inDramRange (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i)) 4 = true := by
  let pa := CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i)
  have hpa : pa.toNat = 0x80000000 + 4 * i := by
    simp only [pa, CARTPOLE_ROM_PA, MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hr (k : Nat) (hk : k < 4) : inMModeRom (pa + BitVec.ofNat 64 k) = true := by
    simp only [inMModeRom, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, hpa]
    omega
  have hr0 := hr 0 (by decide); simp only [BitVec.add_zero] at hr0
  constructor
  · change translateStage3 st pa 4 .exec = .ok pa
    unfold translateStage3 pmpGate crossesPageSv39 pmpAllow8Range
    rw [hPriv]
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true]
    rw [boot_pmp_allow_mmode st hCfg _ hr0,
        boot_pmp_allow_mmode st hCfg _ (hr 1 (by decide)),
        boot_pmp_allow_mmode st hCfg _ (hr 2 (by decide)),
        boot_pmp_allow_mmode st hCfg _ (hr 3 (by decide))]
    rfl
  · change inDramRange pa 4 = true
    unfold inDramRange
    have hd (k : Nat) (hk : k < 4) : inDram (pa + BitVec.ofNat 64 k) = true :=
      inDram_of_bounds (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, hpa]; omega)
                       (by simp [BitVec.toNat_add, BitVec.toNat_ofNat, hpa]; omega)
    have hd0 := hd 0 (by decide); simp only [BitVec.add_zero] at hd0
    simp only [hd0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide)]; rfl

private theorem boot_translate_mmode_zero_sd (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hMprv : st.mstatus.getLsbD 17 = false) (hCfg : st.pmpcfg0 = 0#64)
    (pa : BitVec 64) (hLo : 0x80008000 ≤ pa.toNat) (hHi : pa.toNat + 8 ≤ 0x80010000) :
    translateStage3 st.dataView pa 8 .write = .ok pa ∧ inDramRange pa 8 = true := by
  have hdv : st.dataView = st := by
    cases st with
    | mk pc regs mem pmpcfg0 pmpaddr0 pmpaddr1 pmpaddr2 pmpaddr3 pmpaddr4 pmpaddr5 pmpaddr6 pmpaddr7
        mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped aux =>
      simp only [Stage3State.dataView] at *
      rw [effectivePriv_of_mprv hMprv]
  rw [hdv]
  have hNapot : PmpNapotOnly st.pmpcfg0 := by
    intro ⟨i, hi⟩; rw [hCfg]; dsimp only
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | _ + 8 => omega
  constructor
  · unfold translateStage3 pmpGate crossesPageSv39 pmpAllow8Range
    rw [hPriv]
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true]
    rw [pmpSplitsDword8_of_napotOnly st hNapot pa,
        boot_pmp_allow_mmode_zero st hCfg, boot_pmp_allow_mmode_zero st hCfg,
        boot_pmp_allow_mmode_zero st hCfg, boot_pmp_allow_mmode_zero st hCfg,
        boot_pmp_allow_mmode_zero st hCfg, boot_pmp_allow_mmode_zero st hCfg,
        boot_pmp_allow_mmode_zero st hCfg, boot_pmp_allow_mmode_zero st hCfg]
    rfl
  · unfold inDramRange
    have hd (k : Nat) (hk : k < 8) : inDram (pa + BitVec.ofNat 64 k) = true :=
      inDram_of_bounds (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                       (by simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hd0 := hd 0 (by decide); simp only [BitVec.add_zero] at hd0
    simp only [hd0, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide),
               hd 4 (by decide), hd 5 (by decide), hd 6 (by decide), hd 7 (by decide)]; rfl

private theorem bootSymRead_eq {bs : BootSym} {st : Stage3State} {mem0 : BitVec 64 → BitVec 8}
    (hM : BootMatch bs st mem0) {r : BitVec 5} {v : BitVec 64} (h : bootSymRead bs r = some v) :
    readReg3 st r = v := by
  unfold bootSymRead at h
  by_cases h0 : r = 0#5
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  · rw [beq_eq_false_iff_ne.mpr h0, ite_eq_right (fun h => Bool.false_ne_true h)] at h
    by_cases ht0 : r = rT0
    · subst ht0; simp only [beq_self_eq_true, ↓reduceIte] at h; exact hM.t0 v h
    · rw [beq_eq_false_iff_ne.mpr ht0, ite_eq_right (fun h => Bool.false_ne_true h)] at h
      by_cases ht1 : r = rT1
      · subst ht1; simp only [beq_self_eq_true, ↓reduceIte] at h; exact hM.t1 v h
      · rw [beq_eq_false_iff_ne.mpr ht1, ite_eq_right (fun h => Bool.false_ne_true h)] at h; cases h

private theorem bootSymWrite_match {bs bs' : BootSym} {st stf : Stage3State} {mem0 : BitVec 64 → BitVec 8}
    (hM : BootMatch bs st mem0) (hPriv : bs.priv = PRIV_M)
    (hStf : stf = { st with mcycle := st.mcycle + 1 })
    {rd : BitVec 5} {v : BitVec 64} (hW : bootSymWrite bs rd v = some bs') :
    BootMatch { bs' with idx := bs.idx + 1, pc := bs.pc + 4#64 } { writeReg3 stf rd v with pc := st.pc + 4#64 } mem0 := by
  have hpcNext : bs.pc + 4#64 = CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * (bs.idx + 1)) := by
    rw [hM.pcIdx hPriv, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  subst hStf
  unfold bootSymWrite at hW
  by_cases h0 : rd = 0#5
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    simp only [writeReg3, beq_self_eq_true, ↓reduceIte]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext }
  · rw [beq_eq_false_iff_ne.mpr h0, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
    by_cases ht0 : rd = rT0
    · subst ht0
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
      have hne1 : rT1 ≠ rT0 := by decide
      refine {
        halted := hM.halted, priv := hM.priv, pc := by rw [hM.pc], pcIdx := fun _ => hpcNext,
        uart := hM.uart, pmpcfg0 := hM.pmpcfg0, pmpaddr0 := hM.pmpaddr0, pmpaddr1 := hM.pmpaddr1,
        pmpaddr2 := hM.pmpaddr2, pmpaddr3 := hM.pmpaddr3, satp := hM.satp, mtvec := hM.mtvec,
        mepc := hM.mepc, mstatus := hM.mstatus,
        t0 := fun w hw => by
          cases hw; change readReg3 (writeReg3 { st with mcycle := st.mcycle + 1 } rT0 v) rT0 = v
          rw [readReg3_writeReg3]; rfl
        t1 := fun w hw => by
          change readReg3 (writeReg3 { st with mcycle := st.mcycle + 1 } rT0 v) rT1 = w
          rw [readReg3_writeReg3, show (rT1 == 0#5) = false by decide, show (rT1 == rT0) = false by decide]
          exact hM.t1 w hw
        pteL2 := hM.pteL2, pteL1 := hM.pteL1, pteCode := hM.pteCode, pteData := hM.pteData, lowMem := hM.lowMem
      }
    · rw [beq_eq_false_iff_ne.mpr ht0, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
      by_cases ht1 : rd = rT1
      · subst ht1
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
        refine {
          halted := hM.halted, priv := hM.priv, pc := by rw [hM.pc], pcIdx := fun _ => hpcNext,
          uart := hM.uart, pmpcfg0 := hM.pmpcfg0, pmpaddr0 := hM.pmpaddr0, pmpaddr1 := hM.pmpaddr1,
          pmpaddr2 := hM.pmpaddr2, pmpaddr3 := hM.pmpaddr3, satp := hM.satp, mtvec := hM.mtvec,
          mepc := hM.mepc, mstatus := hM.mstatus,
          t0 := fun w hw => by
            change readReg3 (writeReg3 { st with mcycle := st.mcycle + 1 } rT1 v) rT0 = w
            rw [readReg3_writeReg3, show (rT0 == 0#5) = false by decide, show (rT0 == rT1) = false by decide]
            exact hM.t0 w hw
          t1 := fun w hw => by
            cases hw; change readReg3 (writeReg3 { st with mcycle := st.mcycle + 1 } rT1 v) rT1 = v
            rw [readReg3_writeReg3]; rfl
          pteL2 := hM.pteL2, pteL1 := hM.pteL1, pteCode := hM.pteCode, pteData := hM.pteData, lowMem := hM.lowMem
        }
      · rw [beq_eq_false_iff_ne.mpr ht1, ite_eq_right (fun h => Bool.false_ne_true h)] at hW; cases hW

private theorem bootSymWriteCsr_sound {bs bs' : BootSym} {st : Stage3State} {mem0 : BitVec 64 → BitVec 8}
    (hM : BootMatch bs st mem0) (hPriv : bs.priv = PRIV_M)
    {csr : BitVec 12} {v : BitVec 64}
    (hUnlock : (csr == CSR_PMPADDR0 || csr == CSR_PMPADDR1 || csr == CSR_PMPADDR2 || csr == CSR_PMPADDR3) = true →
      bs.pmpcfg0 = 0#64)
    (hW : bootSymWriteCsr bs csr v = some bs') :
    csr ≠ CSR_MIE ∧ csr ≠ CSR_MIP ∧ csrExists csr = true ∧ csrReadOnly csr = false ∧
    PRIV_M ≥ csrPriv st.mstatus csr ∧
    BootMatch { bs' with idx := bs.idx + 1, pc := bs.pc + 4#64 }
      { writeCsr3 { st with mcycle := st.mcycle + 1 } csr v with pc := st.pc + 4#64 } mem0 := by
  have hpcNext : bs.pc + 4#64 = CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * (bs.idx + 1)) := by
    rw [hM.pcIdx hPriv, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold bootSymWriteCsr at hW
  by_cases c0 : csr = CSR_PMPADDR0
  · subst c0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    have h0 : st.pmpcfg0 = 0#64 := hM.pmpcfg0.trans (hUnlock (by decide))
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPADDR0 v =
        { st with mcycle := st.mcycle + 1, pmpaddr0 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
      unfold writeCsr3; dsimp only; rw [h0]; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpaddr0 := rfl }
  rw [beq_eq_false_iff_ne.mpr c0, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  by_cases c1 : csr = CSR_PMPADDR1
  · subst c1
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    have h0 : st.pmpcfg0 = 0#64 := hM.pmpcfg0.trans (hUnlock (by decide))
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPADDR1 v =
        { st with mcycle := st.mcycle + 1, pmpaddr1 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
      unfold writeCsr3; dsimp only; rw [h0]; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpaddr1 := rfl }
  rw [beq_eq_false_iff_ne.mpr c1, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  by_cases c2 : csr = CSR_PMPADDR2
  · subst c2
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    have h0 : st.pmpcfg0 = 0#64 := hM.pmpcfg0.trans (hUnlock (by decide))
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPADDR2 v =
        { st with mcycle := st.mcycle + 1, pmpaddr2 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
      unfold writeCsr3; dsimp only; rw [h0]; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpaddr2 := rfl }
  rw [beq_eq_false_iff_ne.mpr c2, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  by_cases c3 : csr = CSR_PMPADDR3
  · subst c3
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    have h0 : st.pmpcfg0 = 0#64 := hM.pmpcfg0.trans (hUnlock (by decide))
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPADDR3 v =
        { st with mcycle := st.mcycle + 1, pmpaddr3 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
      unfold writeCsr3; dsimp only; rw [h0]; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpaddr3 := rfl }
  rw [beq_eq_false_iff_ne.mpr c3, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  by_cases cCfg : csr = CSR_PMPCFG0
  · subst cCfg
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPCFG0 v =
        { st with mcycle := st.mcycle + 1, pmpcfg0 := writePmpCfg0Locked st.pmpcfg0 v } := by
      unfold writeCsr3; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpcfg0 := by rw [hM.pmpcfg0] }
  rw [beq_eq_false_iff_ne.mpr cCfg, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  by_cases cSatp : csr = CSR_SATP
  · subst cSatp
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_SATP v =
        { st with mcycle := st.mcycle + 1, satp := legalSatp st.satp v } := by
      unfold writeCsr3; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, satp := by rw [hM.satp] }
  rw [beq_eq_false_iff_ne.mpr cSatp, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  by_cases cTvec : csr = CSR_MTVEC
  · subst cTvec
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_MTVEC v =
        { st with mcycle := st.mcycle + 1, mtvec := legalTvec st.mtvec v } := by
      unfold writeCsr3; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, mtvec := by rw [hM.mtvec] }
  rw [beq_eq_false_iff_ne.mpr cTvec, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  by_cases cEpc : csr = CSR_MEPC
  · subst cEpc
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_MEPC v =
        { st with mcycle := st.mcycle + 1, mepc := legalEpc v } := by
      unfold writeCsr3; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, mepc := rfl }
  rw [beq_eq_false_iff_ne.mpr cEpc, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  by_cases cMs : csr = CSR_MSTATUS
  · subst cMs
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hW; subst hW
    refine ⟨by decide, by decide, by decide, by decide, by unfold csrPriv; split <;> decide, ?_⟩
    have hwc : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_MSTATUS v =
        { st with mcycle := st.mcycle + 1, mstatus := legalMstatus st.mstatus v } := by
      unfold writeCsr3; rfl
    rw [hwc]
    exact { hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, mstatus := by rw [hM.mstatus] }
  rw [beq_eq_false_iff_ne.mpr cMs, ite_eq_right (fun h => Bool.false_ne_true h)] at hW
  cases hW

private theorem bootSymStep_sound {mem0 : BitVec 64 → BitVec 8}
    (hRom : WordsLoaded mem0 CARTPOLE_ROM_PA cartpoleBootRom)
    {bs bs' : BootSym} {st : Stage3State}
    (hM : BootMatch bs st mem0) (hStep : bootSymStep bs = some bs') :
    BootMatch bs' (stepStage3 st) mem0 ∧ irqAccess st = none ∧ clintAccess st = none := by
  unfold bootSymStep at hStep
  have hPrivM : bs.priv = PRIV_M := by
    by_cases h : bs.priv = PRIV_M
    · exact h
    · rw [bne_iff_ne.mpr h, Bool.true_or, ite_eq_left rfl] at hStep; cases hStep
  have hIdxLt : bs.idx < 54 := by
    by_cases h : bs.idx < 54
    · exact h
    · have : decide (bs.idx ≥ 54) = true := decide_eq_true (by omega)
      rw [this, Bool.or_true, ite_eq_left rfl] at hStep; cases hStep
  have hCond1 : (bs.priv != PRIV_M || decide (bs.idx ≥ 54)) = false := by
    rw [hPrivM, bne_self_eq_false, decide_eq_false (by omega)]; rfl
  rw [hCond1, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
  have hCfgCond : bs.pmpcfg0 = 0#64 ∨ (bs.pmpcfg0 = CARTPOLE_PMPCFG0 ∧ bs.pmpaddr0 = CARTPOLE_PMPADDR0) := by
    by_cases h0 : bs.pmpcfg0 = 0#64
    · exact Or.inl h0
    · by_cases hc : bs.pmpcfg0 = CARTPOLE_PMPCFG0
      · by_cases ha : bs.pmpaddr0 = CARTPOLE_PMPADDR0
        · exact Or.inr ⟨hc, ha⟩
        · rw [bne_iff_ne.mpr h0, bne_iff_ne.mpr ha, Bool.or_true, Bool.and_true, ite_eq_left rfl] at hStep; cases hStep
      · rw [bne_iff_ne.mpr h0, bne_iff_ne.mpr hc, Bool.true_or, Bool.and_true, ite_eq_left rfl] at hStep; cases hStep
  have hCond2 : (bs.pmpcfg0 != 0#64 && (bs.pmpcfg0 != CARTPOLE_PMPCFG0 || bs.pmpaddr0 != CARTPOLE_PMPADDR0)) = false := by
    rcases hCfgCond with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
  rw [hCond2, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
  have hMprv : bs.mstatus.getLsbD 17 = false := by
    cases h : bs.mstatus.getLsbD 17
    · rfl
    · rw [h, ite_eq_left rfl] at hStep; cases hStep
  rw [hMprv, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
  have hRomLen : cartpoleBootRom.length = 55 := by decide
  have hIdxRom : bs.idx < cartpoleBootRom.length := by omega
  rw [List.getElem?_eq_getElem hIdxRom] at hStep
  dsimp only at hStep
  have hStPriv : st.privMode = PRIV_M := hM.priv.trans hPrivM
  have hStPc : st.pc = CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * bs.idx) := hM.pc.trans (hM.pcIdx hPrivM)
  have hStCfg : st.pmpcfg0 = 0#64 ∨ (st.pmpcfg0 = CARTPOLE_PMPCFG0 ∧ st.pmpaddr0 = CARTPOLE_PMPADDR0) := by
    rw [hM.pmpcfg0, hM.pmpaddr0]; exact hCfgCond
  have hBwEq : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; simp [hStPriv]
  have hTrans := boot_translate_mmode_rom { st with mcycle := st.mcycle + 1 } hStPriv hStCfg bs.idx (by omega)
  have hTransPc : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec =
      .ok (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * bs.idx)) := by
    rw [hStPc]; exact hTrans.1
  have hWord : readU32 st.mem (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * bs.idx)) = cartpoleBootRom[bs.idx] := by
    rw [readU32_of_mem_eq (m2 := mem0) (fun j hj => hM.lowMem _ (by
      simp only [CARTPOLE_ROM_PA, MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hRom bs.idx hIdxRom
  have hFetchS : PhysProofISA.Stage3Irq.fetchWord st = some cartpoleBootRom[bs.idx] := by
    unfold PhysProofISA.Stage3Irq.fetchWord
    rw [hBwEq, hTransPc]; dsimp only; rw [hTrans.2, ite_eq_left rfl, hWord]
  have hStepUnf : stepStage3 st =
      let stf := { st with mcycle := st.mcycle + 1 }
      let nextPc := st.pc + 4#64
      match decodeStage3 cartpoleBootRom[bs.idx] with
      | .sfenceVma _ _ => { stf with pc := nextPc }
      | .base (.auipc rd imm20) => { writeReg3 stf rd (st.pc + (imm20 ++ 0#12).signExtend 64) with pc := nextPc }
      | .base (.lui rd imm20) => { writeReg3 stf rd ((imm20 ++ 0#12).signExtend 64) with pc := nextPc }
      | .base (.addi rd rs1 imm12) => { writeReg3 stf rd (readReg3 stf rs1 + imm12.signExtend 64) with pc := nextPc }
      | .base (.ori rd rs1 imm12) => { writeReg3 stf rd (readReg3 stf rs1 ||| imm12.signExtend 64) with pc := nextPc }
      | .base (.slli rd rs1 shamt) => { writeReg3 stf rd (readReg3 stf rs1 <<< shamt.toNat) with pc := nextPc }
      | .base (.or rd rs1 rs2) => { writeReg3 stf rd (readReg3 stf rs1 ||| readReg3 stf rs2) with pc := nextPc }
      | .base (.sd rs1 rs2 imm12) => doStore3 stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 8
      | .base (.csrrw rd rs1 csr) =>
        if stf.privMode < csrPriv stf.mstatus csr || csrReadOnly csr || !csrExists csr then
          trap3 stf CAUSE_ILLEGAL_INSN (cartpoleBootRom[bs.idx].zeroExtend 64)
        else { writeCsr3 (writeReg3 stf rd (readCsr3 stf csr)) csr (readReg3 stf rs1) with pc := nextPc }
      | .base (.csrrc rd rs1 csr) =>
        if stf.privMode < csrPriv stf.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
          trap3 stf CAUSE_ILLEGAL_INSN (cartpoleBootRom[bs.idx].zeroExtend 64)
        else
          let old := readCsr3 stf csr
          let st2 := writeReg3 stf rd old
          let st3 := if rs1 != 0#5 then writeCsr3 st2 csr (old &&& ~~~readReg3 stf rs1) else st2
          { st3 with pc := nextPc }
      | .base .mret =>
        let mpp : BitVec 2 := stf.mstatus.extractLsb' 11 2
        { stf with privMode := mpp, mstatus := mstatusMret stf.mstatus, pc := legalEpc stf.mepc }
      | _ => stepStage3 st := by
    unfold stepStage3
    have hstop : st.stopped = false := hM.halted
    rw [ite_eq_right (by rw [hstop]; decide)]; dsimp only
    rw [hBwEq, hTransPc]; dsimp only
    rw [hTrans.2, Bool.not_true, ite_eq_right (fun h => Bool.false_ne_true h), hWord]
    generalize decodeStage3 cartpoleBootRom[bs.idx] = d
    cases d with
    | sfenceVma _ _ => simp [sfenceIllegal, hStPriv, PRIV_M, PRIV_U, PRIV_S]
    | base b =>
      cases b with
      | mret => simp [hStPriv]
      | _ => rfl
    | _ => rfl
  have hpcNext : bs.pc + 4#64 = CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * (bs.idx + 1)) := by
    rw [hM.pcIdx hPrivM, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  cases hd : decodeStage3 cartpoleBootRom[bs.idx] with
  | sfenceVma _ _ =>
    rw [hd] at hStep; cases hStep
    rw [hStepUnf, hd]
    refine ⟨{ hM with pc := by rw [hM.pc], pcIdx := fun _ => hpcNext }, ?_, ?_⟩
    · unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
    · unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
  | base b =>
    rw [hd] at hStep
    cases b with
    | auipc rd imm20 =>
      dsimp only at hStep
      cases hw : bootSymWrite bs rd (bs.pc + (imm20 ++ 0#12).signExtend 64) with
      | none => rw [hw] at hStep; cases hStep
      | some bs1 =>
        rw [hw] at hStep; cases hStep
        rw [← hM.pc] at hw
        rw [hStepUnf, hd]; dsimp only
        exact ⟨bootSymWrite_match hM hPrivM rfl hw,
          by unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl,
          by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl⟩
    | lui rd imm20 =>
      dsimp only at hStep
      cases hw : bootSymWrite bs rd ((imm20 ++ 0#12).signExtend 64) with
      | none => rw [hw] at hStep; cases hStep
      | some bs1 =>
        rw [hw] at hStep; cases hStep
        rw [hStepUnf, hd]; dsimp only
        exact ⟨bootSymWrite_match hM hPrivM rfl hw,
          by unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl,
          by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl⟩
    | addi rd rs1 imm12 =>
      dsimp only at hStep
      cases hr : bootSymRead bs rs1 with
      | none => rw [hr] at hStep; cases hStep
      | some a =>
        rw [hr] at hStep; dsimp only at hStep
        cases hw : bootSymWrite bs rd (a + imm12.signExtend 64) with
        | none => rw [hw] at hStep; cases hStep
        | some bs1 =>
          rw [hw] at hStep; cases hStep
          rw [hStepUnf, hd]; dsimp only
          have ha : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = a := bootSymRead_eq hM hr
          rw [ha]
          exact ⟨bootSymWrite_match hM hPrivM rfl hw,
            by unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl,
            by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl⟩
    | ori rd rs1 imm12 =>
      dsimp only at hStep
      cases hr : bootSymRead bs rs1 with
      | none => rw [hr] at hStep; cases hStep
      | some a =>
        rw [hr] at hStep; dsimp only at hStep
        cases hw : bootSymWrite bs rd (a ||| imm12.signExtend 64) with
        | none => rw [hw] at hStep; cases hStep
        | some bs1 =>
          rw [hw] at hStep; cases hStep
          rw [hStepUnf, hd]; dsimp only
          have ha : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = a := bootSymRead_eq hM hr
          rw [ha]
          exact ⟨bootSymWrite_match hM hPrivM rfl hw,
            by unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl,
            by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl⟩
    | slli rd rs1 shamt =>
      dsimp only at hStep
      cases hr : bootSymRead bs rs1 with
      | none => rw [hr] at hStep; cases hStep
      | some a =>
        rw [hr] at hStep; dsimp only at hStep
        cases hw : bootSymWrite bs rd (a <<< shamt.toNat) with
        | none => rw [hw] at hStep; cases hStep
        | some bs1 =>
          rw [hw] at hStep; cases hStep
          rw [hStepUnf, hd]; dsimp only
          have ha : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = a := bootSymRead_eq hM hr
          rw [ha]
          exact ⟨bootSymWrite_match hM hPrivM rfl hw,
            by unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl,
            by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl⟩
    | or rd rs1 rs2 =>
      dsimp only at hStep
      cases hr1 : bootSymRead bs rs1 with
      | none => rw [hr1] at hStep; cases hStep
      | some a =>
        cases hr2 : bootSymRead bs rs2 with
        | none => rw [hr1, hr2] at hStep; cases hStep
        | some b =>
          rw [hr1, hr2] at hStep; dsimp only at hStep
          cases hw : bootSymWrite bs rd (a ||| b) with
          | none => rw [hw] at hStep; cases hStep
          | some bs1 =>
            rw [hw] at hStep; cases hStep
            rw [hStepUnf, hd]; dsimp only
            have ha : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = a := bootSymRead_eq hM hr1
            have hb : readReg3 { st with mcycle := st.mcycle + 1 } rs2 = b := bootSymRead_eq hM hr2
            rw [ha, hb]
            exact ⟨bootSymWrite_match hM hPrivM rfl hw,
              by unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl,
              by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl⟩
    | sd rs1 rs2 imm12 =>
      dsimp only at hStep
      have hCfg0 : bs.pmpcfg0 = 0#64 := by
        by_cases h0 : bs.pmpcfg0 = 0#64
        · exact h0
        · rw [bne_iff_ne.mpr h0, ite_eq_left rfl] at hStep; cases hStep
      rw [hCfg0, bne_self_eq_false, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
      cases hr1 : bootSymRead bs rs1 with
      | none => rw [hr1] at hStep; cases hStep
      | some a =>
        cases hr2 : bootSymRead bs rs2 with
        | none => rw [hr1, hr2] at hStep; cases hStep
        | some v =>
          rw [hr1, hr2] at hStep
          dsimp only at hStep
          have ha : readReg3 st rs1 = a := bootSymRead_eq hM hr1
          have hv : readReg3 st rs2 = v := bootSymRead_eq hM hr2
          have hStCfg0 : st.pmpcfg0 = 0#64 := hM.pmpcfg0.trans hCfg0
          have hStMprv : st.mstatus.getLsbD 17 = false := hM.mstatus ▸ hMprv
          have hBdw : bumpDataWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
            unfold bumpDataWalk; rw [effectivePriv_of_mprv hStMprv, hStPriv]; simp
          have finishSd (addr : BitVec 64) (hEqAddr : a + imm12.signExtend 64 = addr)
              (hLo : 0x80008000 ≤ addr.toNat) (hHi : addr.toNat + 8 ≤ 0x80010000)
              (hNotC : clintAt addr 8 = none) :
              stepStage3 st = { st with mcycle := st.mcycle + 1, mem := writeU64 st.mem addr v, pc := st.pc + 4#64 } ∧
              irqAccess st = none ∧ clintAccess st = none ∧
              ∀ k, k.toNat < 0x80008000 → writeU64 st.mem addr v k = mem0 k := by
            have hTr := boot_translate_mmode_zero_sd { st with mcycle := st.mcycle + 1 } hStPriv hStMprv hStCfg0 addr hLo hHi
            have ha' : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = a := ha
            have hv' : readReg3 { st with mcycle := st.mcycle + 1 } rs2 = v := hv
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hStepUnf, hd]; dsimp only; unfold doStore3; dsimp only
              rw [hBdw, ha', hEqAddr, hTr.1]; dsimp only; simp only [hTr.2, ↓reduceIte, hv']
            · unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
            · unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; dsimp only [dataAccessOf, running]
              rw [hBwEq, hBdw, ha, hEqAddr, hTr.1]; dsimp only; rw [hNotC]; rfl
            · intro k hk
              rw [writeU64_eq_other st.mem addr k v (fun j hj heq => by
                have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
              exact hM.lowMem k hk
          by_cases e0 : a + imm12.signExtend 64 = CARTPOLE_PT_L2_PA + 16#64
          · simp only [e0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            obtain ⟨hStEq, hIrq, hCl, hLow⟩ := finishSd (CARTPOLE_PT_L2_PA + 16#64) e0 (by decide) (by decide) (by decide)
            rw [hStEq]
            refine ⟨{ hM with
              pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpcfg0 := hStCfg0,
              pteL2 := fun w hw => by cases hw; exact readU64_writeU64_same _ _ _,
              pteL1 := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hM.pteL1 w hw,
              pteCode := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hM.pteCode w hw,
              pteData := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hM.pteData w hw,
              lowMem := hLow }, hIrq, hCl⟩
          rw [beq_eq_false_iff_ne.mpr e0, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
          by_cases e1 : a + imm12.signExtend 64 = CARTPOLE_PT_L1_PA
          · simp only [e1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            obtain ⟨hStEq, hIrq, hCl, hLow⟩ := finishSd CARTPOLE_PT_L1_PA e1 (by decide) (by decide) (by decide)
            rw [hStEq]
            refine ⟨{ hM with
              pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpcfg0 := hStCfg0,
              pteL2 := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide)]; exact hM.pteL2 w hw,
              pteL1 := fun w hw => by cases hw; exact readU64_writeU64_same _ _ _,
              pteCode := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hM.pteCode w hw,
              pteData := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hM.pteData w hw,
              lowMem := hLow }, hIrq, hCl⟩
          rw [beq_eq_false_iff_ne.mpr e1, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
          by_cases e2 : a + imm12.signExtend 64 = CARTPOLE_PT_L0_PA + 256#64
          · simp only [e2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            obtain ⟨hStEq, hIrq, hCl, hLow⟩ := finishSd (CARTPOLE_PT_L0_PA + 256#64) e2 (by decide) (by decide) (by decide)
            rw [hStEq]
            refine ⟨{ hM with
              pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpcfg0 := hStCfg0,
              pteL2 := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide)]; exact hM.pteL2 w hw,
              pteL1 := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide)]; exact hM.pteL1 w hw,
              pteCode := fun w hw => by cases hw; exact readU64_writeU64_same _ _ _,
              pteData := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inl (by decide)) (by decide) (by decide)]; exact hM.pteData w hw,
              lowMem := hLow }, hIrq, hCl⟩
          rw [beq_eq_false_iff_ne.mpr e2, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
          by_cases e3 : a + imm12.signExtend 64 = CARTPOLE_PT_L0_PA + 384#64
          · simp only [e3, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
            obtain ⟨hStEq, hIrq, hCl, hLow⟩ := finishSd (CARTPOLE_PT_L0_PA + 384#64) e3 (by decide) (by decide) (by decide)
            rw [hStEq]
            refine ⟨{ hM with
              pc := by rw [hM.pc], pcIdx := fun _ => hpcNext, pmpcfg0 := hStCfg0,
              pteL2 := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide)]; exact hM.pteL2 w hw,
              pteL1 := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide)]; exact hM.pteL1 w hw,
              pteCode := fun w hw => by
                rw [readU64_writeU64_disjoint _ _ _ _ (Or.inr (by decide)) (by decide) (by decide)]; exact hM.pteCode w hw,
              pteData := fun w hw => by cases hw; exact readU64_writeU64_same _ _ _,
              lowMem := hLow }, hIrq, hCl⟩
          rw [beq_eq_false_iff_ne.mpr e3, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
          cases hStep
    | csrrw rd rs1 csr =>
      dsimp only at hStep
      have hrd0 : rd = 0#5 := by
        by_cases h : rd = 0#5
        · exact h
        · rw [bne_iff_ne.mpr h, ite_eq_left rfl] at hStep; cases hStep
      subst hrd0
      rw [bne_self_eq_false, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
      have hUnl : (csr == CSR_PMPADDR0 || csr == CSR_PMPADDR1 || csr == CSR_PMPADDR2 || csr == CSR_PMPADDR3) = true →
          bs.pmpcfg0 = 0#64 := by
        intro hc
        by_cases h0 : bs.pmpcfg0 = 0#64
        · exact h0
        · rw [hc, bne_iff_ne.mpr h0, Bool.true_and, ite_eq_left rfl] at hStep; cases hStep
      have hCondU : ((csr == CSR_PMPADDR0 || csr == CSR_PMPADDR1 || csr == CSR_PMPADDR2 || csr == CSR_PMPADDR3) &&
          bs.pmpcfg0 != 0#64) = false := by
        cases hc : (csr == CSR_PMPADDR0 || csr == CSR_PMPADDR1 || csr == CSR_PMPADDR2 || csr == CSR_PMPADDR3)
        · rfl
        · simp [hUnl hc]
      rw [hCondU, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
      cases hr : bootSymRead bs rs1 with
      | none => rw [hr] at hStep; cases hStep
      | some nw =>
        rw [hr] at hStep; dsimp only at hStep
        cases hw : bootSymWriteCsr bs csr nw with
        | none => rw [hw] at hStep; cases hStep
        | some bs1 =>
          rw [hw] at hStep; cases hStep
          obtain ⟨hNeMie, hNeMip, hEx, hRo, hPr, hBM⟩ := bootSymWriteCsr_sound hM hPrivM hUnl hw
          have hNw : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = nw := bootSymRead_eq hM hr
          have hNotIll : (({ st with mcycle := st.mcycle + 1 }).privMode < csrPriv st.mstatus csr || csrReadOnly csr || !csrExists csr) = false := by
            have hNotLt : ¬ (PRIV_M < csrPriv st.mstatus csr) := by
              simp only [BitVec.lt_def, BitVec.le_def] at hPr ⊢; omega
            rw [hStPriv, decide_eq_false hNotLt, hRo, hEx]; rfl
          rw [hStepUnf, hd]; dsimp only
          simp only [hNotIll, Bool.false_eq_true, ↓reduceIte, writeReg3, beq_self_eq_true, hNw]
          refine ⟨hBM, ?_, ?_⟩
          · unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; simp [csrAccessOf, hNeMie, hNeMip]
          · unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
    | csrrc rd rs1 csr =>
      dsimp only at hStep
      have hCondC : rd = 0#5 ∧ csr = CSR_MSTATUS ∧ rs1 ≠ 0#5 := by
        by_cases h1 : rd = 0#5
        · by_cases h2 : csr = CSR_MSTATUS
          · by_cases h3 : rs1 = 0#5
            · simp [h1, h2, h3] at hStep
            · exact ⟨h1, h2, h3⟩
          · simp [h1, h2] at hStep
        · simp [h1] at hStep
      obtain ⟨rfl, rfl, hrs1Ne⟩ := hCondC
      simp only [bne_self_eq_false, beq_eq_false_iff_ne.mpr hrs1Ne, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hr : bootSymRead bs rs1 with
      | none => rw [hr] at hStep; cases hStep
      | some mask =>
        rw [hr] at hStep; dsimp only at hStep
        cases hw : bootSymWriteCsr bs CSR_MSTATUS (bs.mstatus &&& ~~~mask) with
        | none => rw [hw] at hStep; cases hStep
        | some bs1 =>
          rw [hw] at hStep; cases hStep
          obtain ⟨hNeMie, hNeMip, hEx, hRo, hPr, hBM⟩ := bootSymWriteCsr_sound hM hPrivM (by intro hc; cases hc) hw
          have hMask : readReg3 { st with mcycle := st.mcycle + 1 } rs1 = mask := bootSymRead_eq hM hr
          have hOld : readCsr3 { st with mcycle := st.mcycle + 1 } CSR_MSTATUS = bs.mstatus := by
            unfold readCsr3; simp [hM.mstatus]
          have hNotIll : (({ st with mcycle := st.mcycle + 1 }).privMode < csrPriv st.mstatus CSR_MSTATUS ||
              (rs1 != 0#5 && csrReadOnly CSR_MSTATUS) || !csrExists CSR_MSTATUS) = false := by
            have hNotLt : ¬ (PRIV_M < csrPriv st.mstatus CSR_MSTATUS) := by
              simp only [BitVec.lt_def, BitVec.le_def] at hPr ⊢; omega
            rw [hStPriv, decide_eq_false hNotLt, hRo, hEx, Bool.and_false]; rfl
          rw [hStepUnf, hd]; dsimp only
          rw [hNotIll]
          simp only [Bool.false_eq_true, ↓reduceIte, hOld, hMask,
              writeReg3, beq_self_eq_true, bne_iff_ne.mpr hrs1Ne]
          refine ⟨hBM, ?_, ?_⟩
          · unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; simp [csrAccessOf, hNeMie, hNeMip]
          · unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
    | mret =>
      dsimp only at hStep
      have hmppU : bs.mstatus.extractLsb' 11 2 = PRIV_U := by
        by_cases h : bs.mstatus.extractLsb' 11 2 = PRIV_U
        · exact h
        · rw [bne_iff_ne.mpr h, ite_eq_left rfl] at hStep; cases hStep
      rw [hmppU, bne_self_eq_false, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
      cases hStep
      rw [hStepUnf, hd]; dsimp only
      refine ⟨{ hM with
        priv := by rw [hM.mstatus, hmppU],
        pc := by rw [hM.mepc],
        pcIdx := fun hm => by dsimp only at hm; exact absurd hm (by decide),
        mstatus := by rw [hM.mstatus] },
        by unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl,
        by unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl⟩
    | _ => dsimp only at hStep; cases hStep
  | _ => rw [hd] at hStep; dsimp only at hStep; cases hStep

private theorem bootSymRun_sound {mem0 : BitVec 64 → BitVec 8}
    (hRom : WordsLoaded mem0 CARTPOLE_ROM_PA cartpoleBootRom)
    (n : Nat) {bs bsEnd : BootSym} {st : Stage3State}
    (hM : BootMatch bs st mem0) (hRun : bootSymRun n bs = some bsEnd) :
    BootMatch bsEnd (runStage3 n st) mem0 ∧
    ∀ j, j < n → (runStage3 j st).halted = false ∧ irqAccess (runStage3 j st) = none ∧ clintAccess (runStage3 j st) = none := by
  induction n generalizing bs st with
  | zero =>
    unfold bootSymRun at hRun; cases hRun
    exact ⟨hM, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    unfold bootSymRun at hRun
    cases h1 : bootSymStep bs with
    | none => rw [h1] at hRun; cases hRun
    | some bs1 =>
      rw [h1] at hRun
      obtain ⟨hM1, hIrq0, hCl0⟩ := bootSymStep_sound hRom hM h1
      obtain ⟨hMEnd, hAll⟩ := ih hM1 hRun
      refine ⟨hMEnd, fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨hM.halted, hIrq0, hCl0⟩
      | succ j => exact hAll j (Nat.lt_of_succ_lt_succ hj)

private theorem bootSymInit_match (mem : BitVec 64 → BitVec 8) (regs : BitVec 5 → BitVec 64) :
    BootMatch bootSymInit (mkCartPoleResetState mem regs) mem where
  halted := rfl
  priv := rfl
  pc := rfl
  pcIdx := fun _ => by decide
  uart := rfl
  pmpcfg0 := rfl
  pmpaddr0 := rfl
  pmpaddr1 := rfl
  pmpaddr2 := rfl
  pmpaddr3 := rfl
  satp := rfl
  mtvec := rfl
  mepc := rfl
  mstatus := rfl
  t0 := fun _ h => by cases h
  t1 := fun _ h => by cases h
  pteL2 := fun _ h => by cases h
  pteL1 := fun _ h => by cases h
  pteCode := fun _ h => by cases h
  pteData := fun _ h => by cases h
  lowMem := fun _ _ => rfl

private theorem wfi_step_sound {st : Stage3State}
    (hHalted : st.halted = false) (hPriv : st.privMode = PRIV_M)
    (hPc : st.pc = CARTPOLE_TRAP_PA)
    (hCfg : st.pmpcfg0 = CARTPOLE_PMPCFG0) (hA0 : st.pmpaddr0 = CARTPOLE_PMPADDR0)
    (hRom : WordsLoaded st.mem CARTPOLE_ROM_PA cartpoleBootRom) :
    let st' := stepStage3 st
    st'.halted = true ∧
    st'.privMode = PRIV_M ∧
    st'.mcause = st.mcause ∧
    st'.mepc = st.mepc ∧
    st'.mem = st.mem ∧
    st'.uartTx = st.uartTx ∧
    (∀ r, readReg3 st' r = readReg3 st r) ∧
    irqAccess st = none ∧ clintAccess st = none := by
  have hBwEq : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; simp [hPriv]
  have hTrans := boot_translate_mmode_rom { st with mcycle := st.mcycle + 1 } hPriv (Or.inr ⟨hCfg, hA0⟩) 54 (by decide)
  have hTransPc : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok CARTPOLE_TRAP_PA := by
    rw [hPc]; exact hTrans.1
  have hDramTrap : inDramRange CARTPOLE_TRAP_PA 4 = true := by decide
  have hWord : readU32 st.mem CARTPOLE_TRAP_PA = encWfi := hRom 54 (by decide)
  have hd : decodeStage3 encWfi = .base .wfi := by decide
  have hFetchS : PhysProofISA.Stage3Irq.fetchWord st = some encWfi := by
    unfold PhysProofISA.Stage3Irq.fetchWord
    rw [hBwEq, hTransPc]; dsimp only; rw [hDramTrap, ite_eq_left rfl, hWord]
  have hStepEq : stepStage3 st = { st with mcycle := st.mcycle + 1, halted := true, pc := st.pc + 4#64 } := by
    unfold stepStage3
    have hstop : st.stopped = false := hHalted
    rw [ite_eq_right (by rw [hstop]; decide)]; dsimp only
    rw [hBwEq, hTransPc]; dsimp only
    rw [hDramTrap, Bool.not_true, ite_eq_right (fun h => Bool.false_ne_true h), hWord, hd]
    simp [wfiIllegal, hPriv, PRIV_M, PRIV_U, PRIV_S]
  dsimp only; rw [hStepEq]
  refine ⟨rfl, hPriv, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · unfold irqAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl
  · unfold clintAccess; rw [hFetchS]; dsimp only; rw [hd]; rfl

private theorem from_reset_payload_trace {code : List Nat} (hSafe : codePayloadSafe code = true)
    {mem : BitVec 64 → BitVec 8}
    (hRom : WordsLoaded mem CARTPOLE_ROM_PA cartpoleBootRom)
    (hCode : WordsLoaded mem CARTPOLE_CODE_PA (code.map (BitVec.ofNat 32)))
    (regs : BitVec 5 → BitVec 64) :
    let st0 := mkCartPoleResetState mem regs
    let stBoot := runStage3 CARTPOLE_BOOT_STEPS st0
    (stBoot.halted = false ∧ stBoot.privMode = PRIV_U ∧ stBoot.pc = CARTPOLE_CODE_VA ∧
     stBoot.satp = CARTPOLE_SATP ∧ CartPolePmpActive stBoot ∧ CartPolePtValid stBoot.mem ∧
     WordsLoaded stBoot.mem CARTPOLE_CODE_PA (code.map (BitVec.ofNat 32)) ∧
     stBoot.mtvec = CARTPOLE_TRAP_PA ∧ stBoot.uartTx = [] ∧
     (∀ a, a.toNat < 0x80008000 → stBoot.mem a = mem a)) ∧
    (∀ j, j < CARTPOLE_TOTAL_STEPS →
      (runStage3 j st0).halted = false ∧ irqAccess (runStage3 j st0) = none ∧ clintAccess (runStage3 j st0) = none) ∧
    (runStage3 CARTPOLE_TOTAL_STEPS st0).halted = true := by
  intro st0 stBoot
  have hBootEq : stBoot = runStage3 54 st0 := by dsimp only [stBoot, st0]; rw [show CARTPOLE_BOOT_STEPS = 54 by decide]
  rw [hBootEq]
  have hBoot := bootSymRun_sound hRom 54 (bootSymInit_match mem regs) bootSymRun_54
  obtain ⟨hEnd, hBootQuiet⟩ := hBoot
  generalize hSb : runStage3 54 st0 = sb at hEnd ⊢
  have hBootPmp : CartPolePmpActive sb :=
    ⟨hEnd.pmpcfg0, hEnd.pmpaddr0, hEnd.pmpaddr1, hEnd.pmpaddr2, hEnd.pmpaddr3⟩
  have hBootPt : CartPolePtValid sb.mem :=
    ⟨hEnd.pteL2 _ rfl, hEnd.pteL1 _ rfl, hEnd.pteCode _ rfl, hEnd.pteData _ rfl⟩
  have hLenCode : (code.map (BitVec.ofNat 32)).length = 242 := by
    simp only [codePayloadSafe, Bool.and_eq_true, decide_eq_true_eq] at hSafe
    simp [hSafe.1]
  have hBootCode : WordsLoaded sb.mem CARTPOLE_CODE_PA (code.map (BitVec.ofNat 32)) := by
    intro i hi
    rw [readU32_of_mem_eq (m2 := mem) (fun j hj => hEnd.lowMem _ (by
      rw [hLenCode] at hi
      simp only [CARTPOLE_CODE_PA, DOMA_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hCode i hi
  have hSim0 := mk_initial_sim hEnd.halted hEnd.priv hEnd.pc hEnd.satp hBootPmp hBootPt hBootCode
  obtain ⟨m241, _, hSim241, hpc241, hPayQuiet⟩ :=
    sim_run_helper hSafe 241 (by decide) hSim0 (i0 := 0) (by decide) rfl
  generalize hS241 : runStage3 241 sb = s241 at hSim241
  have hEcall := sim_ecall_step hSafe hSim241 hpc241
  generalize hS296v : stepStage3 s241 = s296 at hEcall
  have hSt296 : runStage3 296 st0 = s296 := by
    rw [show (296 : Nat) = (54 + 241) + 1 by decide, runStage3_add (54 + 241) 1, runStage3_add 54 241, hSb, hS241]
    exact hS296v
  have hRom296 : WordsLoaded s296.mem CARTPOLE_ROM_PA cartpoleBootRom := by
    rw [hEcall.2.2.2.2.2.2.2.2.1]
    intro i hi
    have hRomLen : cartpoleBootRom.length = 55 := by decide
    rw [readU32_of_mem_eq (m2 := mem) (fun j hj => by
      have hNotOut : ¬ inOutputSlot (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
        unfold inOutputSlot
        simp only [CARTPOLE_ROM_PA, MROM_BASE, CARTPOLE_ARENA_PA, DOMA_DATA_BASE,
          BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
        intro ⟨hlo, _⟩; omega
      rw [hSim241.frame _ hNotOut]
      exact hEnd.lowMem _ (by simp only [CARTPOLE_ROM_PA, MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hRom i hi
  have hPc296 : s296.pc = CARTPOLE_TRAP_PA := by
    rw [hEcall.2.2.2.2.2.1, hEnd.mtvec]; decide
  have hWfi := wfi_step_sound hEcall.1 hEcall.2.1 hPc296 hEcall.2.2.2.2.2.2.1 hEcall.2.2.2.2.2.2.2.1 hRom296
  refine ⟨⟨hEnd.halted, hEnd.priv, hEnd.pc, hEnd.satp, hBootPmp, hBootPt, hBootCode, hEnd.mtvec, hEnd.uart, hEnd.lowMem⟩,
    ?_, ?_⟩
  · intro j hj
    by_cases hj54 : j < 54
    · exact hBootQuiet j hj54
    by_cases hj295 : j < 295
    · have hjEq : j = 54 + (j - 54) := by omega
      rw [hjEq, runStage3_add 54 (j - 54), hSb]
      exact hPayQuiet (j - 54) (by omega)
    by_cases hj296 : j = 295
    · subst hj296
      rw [show (295 : Nat) = 54 + 241 by decide, runStage3_add 54 241, hSb, hS241]
      exact ⟨hSim241.halted, hEcall.2.2.2.2.2.2.2.2.2.2.2.1, hEcall.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · have hjEq : j = 296 := by simp only [CARTPOLE_TOTAL_STEPS] at hj; omega
      subst hjEq; rw [hSt296]
      exact ⟨hEcall.1, hWfi.2.2.2.2.2.2.2.1, hWfi.2.2.2.2.2.2.2.2⟩
  · rw [show CARTPOLE_TOTAL_STEPS = 296 + 1 by decide, runStage3_add 296 1, hSt296]
    exact hWfi.1

private def checkMutantXInit : Bool :=
  boxOK ⟨xInit, xInit⟩ &&
  match symRun mutantWords 242 (sInit ⟨xInit, xInit⟩) with
  | some (.halt s) =>
    match s.regs 10, s.mem (ARENA_BASE + 32) with
    | some a, some c => decide (a.e.eval xInit = 101051 ∧ c.e.eval xInit = 101051)
    | _, _ => false
  | _ => false

private theorem mutant_xInit_sym_ok : checkMutantXInit = true := by decide +kernel

private theorem mutant_xInit_general (regs mem : Nat → Int)
    (h0 : mem ARENA_BASE = xInit.1) (h1 : mem (ARENA_BASE + 8) = xInit.2.1)
    (h2 : mem (ARENA_BASE + 16) = xInit.2.2.1) (h3 : mem (ARENA_BASE + 24) = xInit.2.2.2) :
    ∃ m, PhysProofOS.CartPoleBytecode.run mutantWords 242 (initMach regs mem) = .halt m ∧
      m.reg 10 = 101051 ∧ m.mem (ARENA_BASE + 32) = 101051 := by
  have hck := mutant_xInit_sym_ok
  unfold checkMutantXInit at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨hb, hs⟩ := hck
  have hx : InBox ⟨xInit, xInit⟩ xInit := by simp only [InBox]; omega
  have hR := rel_init (regs := regs) hb hx h0 h1 h2 h3
  cases hsr : symRun mutantWords 242 (sInit ⟨xInit, xInit⟩) with
  | none => rw [hsr] at hs; cases hs
  | some out =>
    rw [hsr] at hs
    cases out with
    | run _ => cases hs
    | halt s =>
      dsimp only at hs
      cases ha : s.regs 10 with
      | none => rw [ha] at hs; cases hs
      | some a =>
        cases hc : s.mem (ARENA_BASE + 32) with
        | none => rw [ha, hc] at hs; cases hs
        | some c =>
          rw [ha, hc] at hs
          simp only [decide_eq_true_eq] at hs
          have hO := symRun_sound 242 _ _ _ hsr hR
          cases hr : PhysProofOS.CartPoleBytecode.run mutantWords 242 (initMach regs mem) with
          | run _ => rw [hr] at hO; exact hO.elim
          | fault => rw [hr] at hO; exact hO.elim
          | halt m =>
            rw [hr] at hO
            have ga := hO.regs 10 a (by decide) ha
            have gc := hO.mem (ARENA_BASE + 32) c hc
            refine ⟨m, rfl, ?_, ?_⟩
            · have hreg : m.reg 10 = m.regs 10 := by
                simp only [Mach.reg]
                exact wrap_id (good_range ga).1 (good_range ga).2
              rw [hreg, ga.1, hs.1]
            · rw [gc.1, hs.2]

/-! ### Part 3: Headline Theorems -/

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
  let regs0 : Nat → Int := fun r => if r < 32 then (readReg3 st (BitVec.ofNat 5 r)).toInt else 0
  let mem0 : Nat → Int := fun q =>
    if ARENA_BASE ≤ q ∧ q < ARENA_BASE + 4096 ∧ q % 8 = 0 then
      (readU64 st.mem (CARTPOLE_ARENA_PA + BitVec.ofNat 64 (q - ARENA_BASE))).toInt
    else 0
  have hSim0 : Sim cartpoleWords st (initMach regs0 mem0) st.mem st.uartTx st.mtvec :=
    mk_initial_sim hReady.halted hReady.priv hReady.pc hReady.satp hReady.pmp hReady.pt hReady.code
  obtain ⟨m241, hRun241, hSim241, hpc241, _⟩ :=
    sim_run_helper cartpoleWords_payloadSafe 241 (by decide) hSim0 (i0 := 0) (by decide) rfl
  have hInR : InRange x.1 ∧ InRange x.2.1 ∧ InRange x.2.2.1 ∧ InRange x.2.2.2 := by
    simp only [InBox, wideBox, InRange] at hx ⊢; omega
  have hm0 : mem0 ARENA_BASE = x.1 := by
    simp only [mem0, ARENA_BASE, show 0x80030000 ≤ 0x80030000 ∧ 0x80030000 < 0x80030000 + 4096 ∧
      0x80030000 % 8 = 0 by decide, Nat.sub_self, BitVec.add_zero]
    rw [hReady.inputs.1]; exact toInt_ofInt64_of_inRange hInR.1
  have hm8 : mem0 (ARENA_BASE + 8) = x.2.1 := by
    simp only [mem0, ARENA_BASE, show 0x80030000 ≤ 0x80030000 + 8 ∧ 0x80030000 + 8 < 0x80030000 + 4096 ∧
      (0x80030000 + 8) % 8 = 0 by decide, show 0x80030000 + 8 - 0x80030000 = 8 by decide]
    rw [hReady.inputs.2.1]; exact toInt_ofInt64_of_inRange hInR.2.1
  have hm16 : mem0 (ARENA_BASE + 16) = x.2.2.1 := by
    simp only [mem0, ARENA_BASE, show 0x80030000 ≤ 0x80030000 + 16 ∧ 0x80030000 + 16 < 0x80030000 + 4096 ∧
      (0x80030000 + 16) % 8 = 0 by decide, show 0x80030000 + 16 - 0x80030000 = 16 by decide]
    rw [hReady.inputs.2.2.1]; exact toInt_ofInt64_of_inRange hInR.2.2.1
  have hm24 : mem0 (ARENA_BASE + 24) = x.2.2.2 := by
    simp only [mem0, ARENA_BASE, show 0x80030000 ≤ 0x80030000 + 24 ∧ 0x80030000 + 24 < 0x80030000 + 4096 ∧
      (0x80030000 + 24) % 8 = 0 by decide, show 0x80030000 + 24 - 0x80030000 = 24 by decide]
    rw [hReady.inputs.2.2.2]; exact toInt_ofInt64_of_inRange hInR.2.2.2
  obtain ⟨_, mHalt, hRun242, _, hA7m, hA0m, hMem32m⟩ :=
    cartpole_bytecode_correct x hx regs0 mem0 hm0 hm8 hm16 hm24
  have hStep241 : PhysProofOS.CartPoleBytecode.step cartpoleWords m241 = .halt mHalt := by
    have h := cb_run_add cartpoleWords 241 1 (initMach regs0 mem0)
    rw [hRun242, hRun241] at h
    dsimp only at h
    unfold PhysProofOS.CartPoleBytecode.run at h
    cases hs : PhysProofOS.CartPoleBytecode.step cartpoleWords m241 with
    | run _ => rw [hs] at h; cases h
    | fault => rw [hs] at h; cases h
    | halt m' => rw [hs] at h; exact congrArg Out.halt (Out.halt.inj h.symm)
  have hmEq : mHalt = m241 := cb_step_ecall cartpoleWords_payloadSafe hpc241 hStep241
  subst hmEq
  have hPc241 : (runStage3 241 st).pc = CARTPOLE_CODE_VA + BitVec.ofNat 64 (4 * 241) := by
    rw [hSim241.pc, hpc241, CARTPOLE_CODE_VA]
    apply BitVec.eq_of_toNat_eq; simp only [CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hA7 : readReg3 (runStage3 241 st) 17#5 = 93#64 := by
    rw [hSim241.regs 17#5, show (17#5 : BitVec 5).toNat = 17 by decide, hA7m]; decide
  have hA0 : readReg3 (runStage3 241 st) 10#5 = BitVec.ofInt 64 (cartpoleNet x) := by
    rw [hSim241.regs 10#5, show (10#5 : BitVec 5).toNat = 10 by decide, hA0m]
  have hA0i : (readReg3 (runStage3 241 st) 10#5).toInt = cartpoleNet x := by
    rw [hA0]; exact toInt_ofInt64_of_inRange (cartpoleNet_inRange x)
  have hRam : readU64 (runStage3 241 st).mem (CARTPOLE_ARENA_PA + 32#64) = BitVec.ofInt 64 (cartpoleNet x) := by
    have := hSim241.arena 32 (by decide) (by decide)
    rw [hMem32m] at this; exact this
  have hRami : (readU64 (runStage3 241 st).mem (CARTPOLE_ARENA_PA + 32#64)).toInt = cartpoleNet x := by
    rw [hRam]; exact toInt_ofInt64_of_inRange (cartpoleNet_inRange x)
  have hEcall := sim_ecall_step cartpoleWords_payloadSafe hSim241 hpc241
  have h242Eq : runStage3 242 st = stepStage3 (runStage3 241 st) := by
    rw [show (242 : Nat) = 241 + 1 by decide, runStage3_add 241 1]; rfl
  refine ⟨⟨hSim241.halted, hSim241.priv, hPc241, hA7, hA0, hA0i, hRam, hRami, hSim241.uart, hSim241.frame⟩, ?_⟩
  rw [h242Eq]
  refine ⟨hEcall.1, hEcall.2.1, hEcall.2.2.1, hEcall.2.2.2.1, hEcall.2.2.2.2.1, hEcall.2.2.2.2.2.1,
    by rw [hEcall.2.2.2.2.2.2.2.2.2.2.1 17#5, hA7],
    by rw [hEcall.2.2.2.2.2.2.2.2.2.2.1 10#5, hA0],
    by rw [hEcall.2.2.2.2.2.2.2.2.2.2.1 10#5, hA0i],
    by rw [hEcall.2.2.2.2.2.2.2.2.1, hRam],
    by rw [hEcall.2.2.2.2.2.2.2.2.1, hRami],
    hEcall.2.2.2.2.2.2.2.2.2.1,
    fun a ha => by rw [hEcall.2.2.2.2.2.2.2.2.1]; exact hSim241.frame a ha⟩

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
  dsimp only
  have hTr := from_reset_payload_trace cartpoleWords_payloadSafe hMem.rom hMem.code regs
  obtain ⟨⟨hH, hPr, hPc, hSatp, hPmp, hPt, hCode, hMtvec, hUart, hLow⟩, hQuiet, _⟩ := hTr
  generalize hSb : runStage3 CARTPOLE_BOOT_STEPS (mkCartPoleResetState mem regs) = sb at hH hPr hPc hSatp hPmp hPt hCode hMtvec hUart hLow ⊢
  have hBootIn : ArenaInputs sb.mem CARTPOLE_ARENA_PA x := by
    have hLowByte (off j : Nat) (hoff : off ≤ 24) (hj : j < 8) :
        sb.mem (CARTPOLE_ARENA_PA + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        mem (CARTPOLE_ARENA_PA + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
      hLow _ (by simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [readU64_of_mem_eq (m2 := mem) (fun j hj => by simpa [BitVec.add_zero] using hLowByte 0 j (by decide) hj)]; exact hMem.inputs.1
    · rw [readU64_of_mem_eq (m2 := mem) (fun j hj => hLowByte 8 j (by decide) hj)]; exact hMem.inputs.2.1
    · rw [readU64_of_mem_eq (m2 := mem) (fun j hj => hLowByte 16 j (by decide) hj)]; exact hMem.inputs.2.2.1
    · rw [readU64_of_mem_eq (m2 := mem) (fun j hj => hLowByte 24 j (by decide) hj)]; exact hMem.inputs.2.2.2
  have hReady : CartPoleUReady sb x := ⟨hH, hPr, hPc, hSatp, hPmp, hPt, hCode, hBootIn⟩
  have hDir := cartpole_stage3_direct_correct x hx sb hReady
  obtain ⟨_, h242⟩ := hDir
  generalize hS242 : runStage3 242 sb = s242 at h242
  have hPc296 : s242.pc = CARTPOLE_TRAP_PA := by
    rw [h242.2.2.2.2.2.1, hMtvec]; decide
  have hCfg296 : s242.pmpcfg0 = CARTPOLE_PMPCFG0 ∧ s242.pmpaddr0 = CARTPOLE_PMPADDR0 := by
    have hSim0 := mk_initial_sim hReady.halted hReady.priv hReady.pc hReady.satp hReady.pmp hReady.pt hReady.code
    obtain ⟨_, _, hSim241, hpc241, _⟩ := sim_run_helper cartpoleWords_payloadSafe 241 (by decide) hSim0 (i0 := 0) (by decide) rfl
    have hEc := sim_ecall_step cartpoleWords_payloadSafe hSim241 hpc241
    have hS242Eq : s242 = stepStage3 (runStage3 241 sb) := by
      rw [← hS242, show (242 : Nat) = 241 + 1 by decide, runStage3_add 241 1]; rfl
    rw [hS242Eq]
    exact ⟨hEc.2.2.2.2.2.2.1, hEc.2.2.2.2.2.2.2.1⟩
  have hRom296 : WordsLoaded s242.mem CARTPOLE_ROM_PA cartpoleBootRom := by
    intro i hi
    have hRomLen : cartpoleBootRom.length = 55 := by decide
    rw [readU32_of_mem_eq (m2 := mem) (fun j hj => by
      have hNotOut : ¬ inOutputSlot (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
        unfold inOutputSlot
        simp only [CARTPOLE_ROM_PA, MROM_BASE, CARTPOLE_ARENA_PA, DOMA_DATA_BASE,
          BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
        intro ⟨hlo, _⟩; omega
      rw [h242.2.2.2.2.2.2.2.2.2.2.2.2 _ hNotOut]
      exact hLow _ (by simp only [CARTPOLE_ROM_PA, MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hMem.rom i hi
  have hWfi := wfi_step_sound h242.1 h242.2.1 hPc296 hCfg296.1 hCfg296.2 hRom296
  have h297Eq : runStage3 CARTPOLE_TOTAL_STEPS (mkCartPoleResetState mem regs) = stepStage3 s242 := by
    rw [show CARTPOLE_TOTAL_STEPS = (CARTPOLE_BOOT_STEPS + 242) + 1 by decide,
        runStage3_add (CARTPOLE_BOOT_STEPS + 242) 1, runStage3_add CARTPOLE_BOOT_STEPS 242, hSb, hS242]; rfl
  refine ⟨⟨hReady, hMtvec, hUart⟩, fun j hj => (hQuiet j hj).1, fun k hk => ?_⟩
  have hkEq : runStage3 k (mkCartPoleResetState mem regs) = stepStage3 s242 := by
    have : k = CARTPOLE_TOTAL_STEPS + (k - CARTPOLE_TOTAL_STEPS) := by omega
    rw [this, runStage3_add, h297Eq, runStage3_halted_stays (k - CARTPOLE_TOTAL_STEPS) hWfi.1]
  rw [hkEq]
  exact ⟨hWfi.1, hWfi.2.1,
    by rw [hWfi.2.2.1, h242.2.2.1],
    by rw [hWfi.2.2.2.1, h242.2.2.2.1],
    by rw [hWfi.2.2.2.2.2.2.1 17#5, h242.2.2.2.2.2.2.1],
    by rw [hWfi.2.2.2.2.2.2.1 10#5, h242.2.2.2.2.2.2.2.1],
    by rw [hWfi.2.2.2.2.2.2.1 10#5, h242.2.2.2.2.2.2.2.2.1],
    by rw [hWfi.2.2.2.2.1, h242.2.2.2.2.2.2.2.2.2.1],
    by rw [hWfi.2.2.2.2.1, h242.2.2.2.2.2.2.2.2.2.2.1],
    by rw [hWfi.2.2.2.2.2.1, h242.2.2.2.2.2.2.2.2.2.2.2.1, hUart]⟩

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
  have hTr := from_reset_payload_trace cartpoleWords_payloadSafe hRom hCode regs
  obtain ⟨_, hQuiet, hHalt297⟩ := hTr
  let st0 := mkCartPoleResetState mem regs
  have hAux : ∀ (n : Nat) (s : Nat → Sample) (m : ClintState) (j : Nat),
      m.irq.base = runStage3 j st0 → m.irq.mie = 0#64 →
      (runClint n s m).irq.base = runStage3 (j + n) st0 ∧ (runClint n s m).irq.mie = 0#64 := by
    intro n
    induction n with
    | zero =>
      intro s m j hb hmie
      exact ⟨by simpa [runClint] using hb, hmie⟩
    | succ n ih =>
      intro s m j hb hmie
      have hPend (l : BitVec 3) : m.irq.pending l = 0#64 := by
        unfold IrqState.pending; rw [hmie, BitVec.and_zero]
      have hTak (l : BitVec 3) : m.irq.taken l = none := by
        unfold IrqState.taken; rw [hPend l]; simp
      have hStep : (stepClint (s 0) m).irq.base = runStage3 (j + 1) st0 ∧ (stepClint (s 0) m).irq.mie = 0#64 := by
        by_cases hj : j < CARTPOLE_TOTAL_STEPS
        · obtain ⟨hNotH, hIrqN, hClN⟩ := hQuiet j hj
          have hStepC := stepClint_of_none (m := m) (i := s 0) (by rw [hb]; exact hClN)
          rw [hStepC]
          dsimp only
          unfold stepIrq
          rw [hb, hNotH, ite_eq_right (fun h => Bool.false_ne_true h)]
          have hTak' : m.irq.taken (m.lines (s 0)) = none := hTak _
          rw [hTak', hIrqN]
          exact ⟨by rw [runStage3_add j 1]; rfl, hmie⟩
        · have hjGe : CARTPOLE_TOTAL_STEPS ≤ j := by omega
          have hHaltJ : (runStage3 j st0).halted = true := by
            have : j = CARTPOLE_TOTAL_STEPS + (j - CARTPOLE_TOTAL_STEPS) := by omega
            rw [this, runStage3_add, runStage3_halted_stays _ hHalt297]; exact hHalt297
          have hStarts : m.starts (s 0) = false := by
            unfold ClintState.starts; rw [hb, hHaltJ]; rfl
          unfold stepClint
          rw [hStarts, ite_eq_right (fun h => Bool.false_ne_true h)]
          dsimp only
          unfold stepIrq
          rw [hb, hHaltJ, ite_eq_left rfl, hPend, beq_self_eq_true, ite_eq_left rfl]
          have hNext : runStage3 (j + 1) st0 = runStage3 j st0 := by
            rw [runStage3_add j 1, runStage3_halted_stays 1 hHaltJ]
          exact ⟨hb.trans hNext.symm, hmie⟩
      have hRec := ih (fun i => s (i + 1)) (stepClint (s 0) m) (j + 1) hStep.1 hStep.2
      rw [show j + 1 + n = j + (n + 1) by omega] at hRec
      exact hRec
  simpa [Nat.zero_add] using hAux k smps { irq := { base := st0 } } 0 rfl rfl

/-- **Non-vacuity:** For every Q20 state `x` and every background memory `bg`, `initCartPoleMem`
    satisfies `CartPoleResetMem` (and likewise loads `mutantCodeWords` for the negative control),
    and on the flight start state `xInit` (`InBox certBox xInit ⊆ wideBox`) the from-reset
    `Stage3Isa` execution halts with `a0 = 101132 = cartpoleNet xInit`. -/
private theorem cartpoleCodeWords_len : cartpoleCodeWords.length = 242 := by
  have h := cartpoleWords_payloadSafe
  simp only [codePayloadSafe, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold cartpoleCodeWords; rw [List.length_map]; exact h.1

private theorem mutantCodeWords_len : mutantCodeWords.length = 242 := by
  have h := mutantWords_payloadSafe
  simp only [codePayloadSafe, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold mutantCodeWords; rw [List.length_map]; exact h.1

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
  have hLoaded : ∀ x, CartPoleResetMem (initCartPoleMem cartpoleCodeWords x bg) x := fun x => by
    obtain ⟨h1, h2, h3⟩ := initCartPoleMem_loaded cartpoleCodeWords (by rw [cartpoleCodeWords_len]; decide) x bg
    exact ⟨h1, h2, h3⟩
  have hMutLoaded := initCartPoleMem_loaded mutantCodeWords (by rw [mutantCodeWords_len]; decide) xInit bg
  have hxInitWide : InBox wideBox xInit :=
    certBox_sub_wide xInit (by simp only [InBox, certBox, xInit]; decide)
  have hRun := cartpole_stage3_from_reset xInit hxInitWide _ (hLoaded xInit) regs
  obtain ⟨h1, _, _, _, _, _, h7, _, h9, _⟩ := hRun.2.2 CARTPOLE_TOTAL_STEPS (Nat.le_refl _)
  exact ⟨hLoaded, hMutLoaded, hxInitWide, h1, h7.trans net_xInit, h9.trans net_xInit⟩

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
  dsimp only
  have hTr := from_reset_payload_trace mutantWords_payloadSafe hRom hMut regs
  obtain ⟨⟨hH, hPr, hPc, hSatp, hPmp, hPt, hCode, hMtvec, hUart, hLow⟩, hQuiet, _⟩ := hTr
  generalize hSb : runStage3 CARTPOLE_BOOT_STEPS (mkCartPoleResetState mem regs) = sb at hH hPr hPc hSatp hPmp hPt hCode hMtvec hUart hLow
  let regs0 : Nat → Int := fun r => if r < 32 then (readReg3 sb (BitVec.ofNat 5 r)).toInt else 0
  let mem0 : Nat → Int := fun q =>
    if ARENA_BASE ≤ q ∧ q < ARENA_BASE + 4096 ∧ q % 8 = 0 then
      (readU64 sb.mem (CARTPOLE_ARENA_PA + BitVec.ofNat 64 (q - ARENA_BASE))).toInt
    else 0
  have hSim0 : Sim mutantWords sb (initMach regs0 mem0) sb.mem sb.uartTx sb.mtvec :=
    mk_initial_sim hH hPr hPc hSatp hPmp hPt hCode
  obtain ⟨m241, hRun241, hSim241, hpc241, _⟩ :=
    sim_run_helper mutantWords_payloadSafe 241 (by decide) hSim0 (i0 := 0) (by decide) rfl
  generalize hS241 : runStage3 241 sb = s241 at hSim241
  have hBootIn : ArenaInputs sb.mem CARTPOLE_ARENA_PA xInit := by
    have hLowByte (off j : Nat) (hoff : off ≤ 24) (hj : j < 8) :
        sb.mem (CARTPOLE_ARENA_PA + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        mem (CARTPOLE_ARENA_PA + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
      hLow _ (by simp only [CARTPOLE_ARENA_PA, DOMA_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [readU64_of_mem_eq (m2 := mem) (fun j hj => by simpa [BitVec.add_zero] using hLowByte 0 j (by decide) hj)]; exact hIn.1
    · rw [readU64_of_mem_eq (m2 := mem) (fun j hj => hLowByte 8 j (by decide) hj)]; exact hIn.2.1
    · rw [readU64_of_mem_eq (m2 := mem) (fun j hj => hLowByte 16 j (by decide) hj)]; exact hIn.2.2.1
    · rw [readU64_of_mem_eq (m2 := mem) (fun j hj => hLowByte 24 j (by decide) hj)]; exact hIn.2.2.2
  have hm0 : mem0 ARENA_BASE = xInit.1 := by
    have hIn : InRange xInit.1 := by unfold InRange xInit; dsimp only; omega
    simp only [mem0, ARENA_BASE, show 0x80030000 ≤ 0x80030000 ∧ 0x80030000 < 0x80030000 + 4096 ∧
      0x80030000 % 8 = 0 by decide, Nat.sub_self, BitVec.add_zero]
    rw [hBootIn.1]; exact toInt_ofInt64_of_inRange hIn
  have hm8 : mem0 (ARENA_BASE + 8) = xInit.2.1 := by
    have hIn : InRange xInit.2.1 := by unfold InRange xInit; dsimp only; omega
    simp only [mem0, ARENA_BASE, show 0x80030000 ≤ 0x80030000 + 8 ∧ 0x80030000 + 8 < 0x80030000 + 4096 ∧
      (0x80030000 + 8) % 8 = 0 by decide, show 0x80030000 + 8 - 0x80030000 = 8 by decide]
    rw [hBootIn.2.1]; exact toInt_ofInt64_of_inRange hIn
  have hm16 : mem0 (ARENA_BASE + 16) = xInit.2.2.1 := by
    have hIn : InRange xInit.2.2.1 := by unfold InRange xInit; dsimp only; omega
    simp only [mem0, ARENA_BASE, show 0x80030000 ≤ 0x80030000 + 16 ∧ 0x80030000 + 16 < 0x80030000 + 4096 ∧
      (0x80030000 + 16) % 8 = 0 by decide, show 0x80030000 + 16 - 0x80030000 = 16 by decide]
    rw [hBootIn.2.2.1]; exact toInt_ofInt64_of_inRange hIn
  have hm24 : mem0 (ARENA_BASE + 24) = xInit.2.2.2 := by
    have hIn : InRange xInit.2.2.2 := by unfold InRange xInit; dsimp only; omega
    simp only [mem0, ARENA_BASE, show 0x80030000 ≤ 0x80030000 + 24 ∧ 0x80030000 + 24 < 0x80030000 + 4096 ∧
      (0x80030000 + 24) % 8 = 0 by decide, show 0x80030000 + 24 - 0x80030000 = 24 by decide]
    rw [hBootIn.2.2.2]; exact toInt_ofInt64_of_inRange hIn
  obtain ⟨mHalt, hRun242, hA0m, hMem32m⟩ := mutant_xInit_general regs0 mem0 hm0 hm8 hm16 hm24
  have hStep241 : PhysProofOS.CartPoleBytecode.step mutantWords m241 = .halt mHalt := by
    have h := cb_run_add mutantWords 241 1 (initMach regs0 mem0)
    rw [hRun242, hRun241] at h
    dsimp only at h
    unfold PhysProofOS.CartPoleBytecode.run at h
    cases hs : PhysProofOS.CartPoleBytecode.step mutantWords m241 with
    | run _ => rw [hs] at h; cases h
    | fault => rw [hs] at h; cases h
    | halt m' => rw [hs] at h; exact congrArg Out.halt (Out.halt.inj h.symm)
  have hmEq : mHalt = m241 := cb_step_ecall mutantWords_payloadSafe hpc241 hStep241
  subst hmEq
  have hA0 : (readReg3 s241 10#5).toInt = 101051 := by
    rw [hSim241.regs 10#5, show (10#5 : BitVec 5).toNat = 10 by decide, hA0m]
    exact toInt_ofInt64_of_inRange (by unfold InRange; omega)
  have hRam : (readU64 s241.mem (CARTPOLE_ARENA_PA + 32#64)).toInt = 101051 := by
    have := hSim241.arena 32 (by decide) (by decide)
    rw [hMem32m] at this; rw [this]
    exact toInt_ofInt64_of_inRange (by unfold InRange; omega)
  have hEcall := sim_ecall_step mutantWords_payloadSafe hSim241 hpc241
  generalize hS296v : stepStage3 s241 = s296 at hEcall
  have hPc296 : s296.pc = CARTPOLE_TRAP_PA := by
    rw [hEcall.2.2.2.2.2.1, hMtvec]; decide
  have hRom296 : WordsLoaded s296.mem CARTPOLE_ROM_PA cartpoleBootRom := by
    rw [hEcall.2.2.2.2.2.2.2.2.1]
    intro i hi
    have hRomLen : cartpoleBootRom.length = 55 := by decide
    rw [readU32_of_mem_eq (m2 := mem) (fun j hj => by
      have hNotOut : ¬ inOutputSlot (CARTPOLE_ROM_PA + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
        unfold inOutputSlot
        simp only [CARTPOLE_ROM_PA, MROM_BASE, CARTPOLE_ARENA_PA, DOMA_DATA_BASE,
          BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
        intro ⟨hlo, _⟩; omega
      rw [hSim241.frame _ hNotOut]
      exact hLow _ (by simp only [CARTPOLE_ROM_PA, MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hRom i hi
  have hWfi := wfi_step_sound hEcall.1 hEcall.2.1 hPc296 hEcall.2.2.2.2.2.2.1 hEcall.2.2.2.2.2.2.2.1 hRom296
  have h297Eq : runStage3 CARTPOLE_TOTAL_STEPS (mkCartPoleResetState mem regs) = stepStage3 s296 := by
    rw [show CARTPOLE_TOTAL_STEPS = ((CARTPOLE_BOOT_STEPS + 241) + 1) + 1 by decide,
        runStage3_add ((CARTPOLE_BOOT_STEPS + 241) + 1) 1,
        runStage3_add (CARTPOLE_BOOT_STEPS + 241) 1,
        runStage3_add CARTPOLE_BOOT_STEPS 241, hSb, hS241]
    exact congrArg stepStage3 hS296v
  refine ⟨fun j hj => (hQuiet j hj).1, fun k hk => ?_⟩
  have hkEq : runStage3 k (mkCartPoleResetState mem regs) = stepStage3 s296 := by
    have : k = CARTPOLE_TOTAL_STEPS + (k - CARTPOLE_TOTAL_STEPS) := by omega
    rw [this, runStage3_add, h297Eq, runStage3_halted_stays (k - CARTPOLE_TOTAL_STEPS) hWfi.1]
  rw [hkEq]
  have hA0End : (readReg3 (stepStage3 s296) 10#5).toInt = 101051 := by
    rw [hWfi.2.2.2.2.2.2.1 10#5, hEcall.2.2.2.2.2.2.2.2.2.2.1 10#5, hA0]
  have hRamEnd : (readU64 (stepStage3 s296).mem (CARTPOLE_ARENA_PA + 32#64)).toInt = 101051 := by
    rw [hWfi.2.2.2.2.1, hEcall.2.2.2.2.2.2.2.2.1, hRam]
  exact ⟨hWfi.1, hA0End, hRamEnd,
    by rw [hA0End, net_xInit]; decide,
    by rw [hRamEnd, net_xInit]; decide⟩

/-- Helper for `CartPoleCore64.lean`: every pre-halt step `j < CARTPOLE_TOTAL_STEPS` from reset
    is non-halted and makes neither an `irqAccess` nor a `clintAccess`. -/
theorem cartpole_stage3_from_reset_quiet
    (mem : BitVec 64 → BitVec 8)
    (hRom : WordsLoaded mem CARTPOLE_ROM_PA cartpoleBootRom)
    (hCode : WordsLoaded mem CARTPOLE_CODE_PA cartpoleCodeWords)
    (regs : BitVec 5 → BitVec 64) :
    ∀ j, j < CARTPOLE_TOTAL_STEPS →
      (runStage3 j (mkCartPoleResetState mem regs)).halted = false ∧
      PhysProofISA.Stage3Irq.irqAccess (runStage3 j (mkCartPoleResetState mem regs)) = none ∧
      clintAccess (runStage3 j (mkCartPoleResetState mem regs)) = none :=
  (from_reset_payload_trace cartpoleWords_payloadSafe hRom hCode regs).2.1

theorem cartpoleCodeWords_length : cartpoleCodeWords.length = 242 := cartpoleCodeWords_len
theorem mutantCodeWords_length : mutantCodeWords.length = 242 := mutantCodeWords_len

end PhysProofSystem.CartPoleStage3
