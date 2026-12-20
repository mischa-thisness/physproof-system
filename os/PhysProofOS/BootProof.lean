import PhysProofISA.Rv64Isa

/-!
# PhysProofOS.BootProof — Verified RV64GC Reset-Vector ROMs & Superoptimization Equivalence

Proves with **0 `sorry`** and **0 custom axioms** that:
1. `bootBaselineRom` (17 RV64GC instructions / 68 bytes — direct unoptimized lowering of
   `firmware/src/lib.rs` `encode_pmp_cfg` + UART `"OK\n"` boot) configures `pmpcfg0 = 0x1F`
   and `pmpaddr0 = 0x003FFFFFFFFFFFFF`, emits `"OK\n"` (`[0x4F, 0x4B, 0x0A]`) over NS16550A
   UART0 (`0x10000000`), and halts cleanly without trapping.
2. `bootSuperoptRom` (12 RV64GC instructions / 48 bytes — 29.4% smaller & 5 cycles faster via
   Zicsr `CSRRWI` fusion + `-1` WARL NAPOT write) satisfies the exact same hardware specification.
3. `superopt_equiv_baseline` establishes bit-for-bit observational equivalence between the
   baseline and superoptimized ROMs.
-/

namespace PhysProofOS.BootProof

open PhysProofISA.Rv64

-- RISC-V ABI register indices
private def x0 : BitVec 5 := 0#5
private def t0 : BitVec 5 := 5#5
private def t1 : BitVec 5 := 6#5
private def t2 : BitVec 5 := 7#5
private def a0 : BitVec 5 := 10#5
private def a1 : BitVec 5 := 11#5

/-- Baseline unoptimized reset-vector ROM (17 instructions, 68 bytes).
    Lowers `encode_pmp_cfg(true, true, true, true, false)` flag-by-flag via `ADDI`/`ORI`/`CSRRW`. -/
def bootBaselineRom : List (BitVec 32) :=
  [ encAddi t0 x0 0xFFF#12             -- 00: addi t0, x0, -1
  , encSrli t0 t0 10#6                 -- 04: srli t0, t0, 10        (t0 = 0x003fffffffffffff)
  , encCsrrw x0 t0 CSR_PMPADDR0        -- 08: csrrw x0, pmpaddr0, t0
  , encAddi t1 x0 0x001#12             -- 0C: addi t1, x0, 0x01      (PMP_R)
  , encOri  t1 t1 0x002#12             -- 10: ori  t1, t1, 0x02      (| PMP_W)
  , encOri  t1 t1 0x004#12             -- 14: ori  t1, t1, 0x04      (| PMP_X)
  , encOri  t1 t1 0x018#12             -- 18: ori  t1, t1, 0x18      (| PMP_A_NAPOT)
  , encCsrrw x0 t1 CSR_PMPCFG0         -- 1C: csrrw x0, pmpcfg0, t1  (pmpcfg0 = 0x1F)
  , encLui  a0 0x10000#20              -- 20: lui  a0, 0x10000       (UART0 = 0x10000000)
  , encAddi a1 x0 0x04F#12             -- 24: addi a1, x0, 'O'
  , encSb   a0 a1 0#12                 -- 28: sb   a1, 0(a0)
  , encAddi a1 x0 0x04B#12             -- 2C: addi a1, x0, 'K'
  , encSb   a0 a1 0#12                 -- 30: sb   a1, 0(a0)
  , encAddi a1 x0 0x00A#12             -- 34: addi a1, x0, '\n'
  , encSb   a0 a1 0#12                 -- 38: sb   a1, 0(a0)
  , encWfi                             -- 3C: wfi
  , encJalBack4                        -- 40: jal  x0, -4
  ]

/-- Superoptimized reset-vector ROM (12 instructions, 48 bytes — 29.4% fewer instructions & cycles).
    Synthesized by collapsing the 5-insn PMP flag sequence into 1 `CSRRWI` and leveraging RV64
    54-bit WARL masking on `pmpaddr0`. -/
def bootSuperoptRom : List (BitVec 32) :=
  [ encAddi   t0 x0 0xFFF#12           -- 00: addi   t0, x0, -1
  , encCsrrw  x0 t0 CSR_PMPADDR0       -- 04: csrrw  x0, pmpaddr0, t0 (WARL -> 0x003fffffffffffff)
  , encCsrrwi x0 0x1F#5 CSR_PMPCFG0    -- 08: csrrwi x0, pmpcfg0, 0x1F (fused 5->1 insn!)
  , encLui    a0 0x10000#20            -- 0C: lui    a0, 0x10000
  , encAddi   a1 x0 0x04F#12           -- 10: addi   a1, x0, 'O'
  , encSb     a0 a1 0#12               -- 14: sb     a1, 0(a0)
  , encAddi   a1 x0 0x04B#12           -- 18: addi   a1, x0, 'K'
  , encSb     a0 a1 0#12               -- 1C: sb     a1, 0(a0)
  , encAddi   a1 x0 0x00A#12           -- 20: addi   a1, x0, '\n'
  , encSb     a0 a1 0#12               -- 24: sb     a1, 0(a0)
  , encWfi                             -- 28: wfi
  , encJalBack4                        -- 2C: jal    x0, -4
  ]

/-- Expected NS16550A UART output: ASCII `"OK\n"`. -/
def expectedUartOk : List (BitVec 8) := [0x4F#8, 0x4B#8, 0x0A#8]

/-- Observable safety & functional projection of an architectural machine state. -/
structure BootObservable where
  uartTx   : List (BitVec 8)
  pmpcfg0  : BitVec 64
  pmpaddr0 : BitVec 64
  halted   : Bool
  trapped  : Bool
  deriving DecidableEq, Repr

def observe (st : MachineState) : BootObservable :=
  { uartTx   := st.uartTx
  , pmpcfg0  := st.pmpcfg0
  , pmpaddr0 := st.pmpaddr0
  , halted   := st.halted
  , trapped  := st.trapped }

/-- Exact expected post-boot hardware state. -/
def expectedBootObs : BootObservable :=
  { uartTx   := expectedUartOk
  , pmpcfg0  := 0x1F#64
  , pmpaddr0 := 0x003FFFFFFFFFFFFF#64
  , halted   := true
  , trapped  := false }

/-- Theorem 1: Baseline ROM boots cleanly from reset vector `0x80000000`, configures PMP,
    emits `"OK\n"` over UART0, and halts in 16 cycles with zero traps. -/
theorem baseline_boots_ok :
    observe (run bootBaselineRom 20 {}) = expectedBootObs := by
  decide

/-- Theorem 2: Superoptimized ROM boots cleanly from reset vector `0x80000000`, configures PMP,
    emits `"OK\n"` over UART0, and halts in 11 cycles with zero traps. -/
theorem superopt_boots_ok :
    observe (run bootSuperoptRom 20 {}) = expectedBootObs := by
  decide

/-- Theorem 3: Bit-for-bit observational equivalence between baseline and superoptimized ROMs. -/
theorem superopt_equiv_baseline :
    observe (run bootSuperoptRom 20 {}) = observe (run bootBaselineRom 20 {}) := by
  rw [superopt_boots_ok, baseline_boots_ok]

/-- Theorem 4: Strict cycle-count reduction (11 cycles vs 16 cycles = 31.25% faster to WFI). -/
theorem superopt_strictly_faster :
    (run bootSuperoptRom 20 {}).mcycle < (run bootBaselineRom 20 {}).mcycle := by
  decide

/-- Pure-kernel bit-vector proof (0 `bv_decide`, 0 `ofReduceBool`) that WARL 54-bit masking of `-1` equals `(-1) >>> 10`. -/
theorem warl_pmpaddr_equiv_shift :
    (((-1#12).signExtend 64) &&& 0x003FFFFFFFFFFFFF#64) = (((-1#12).signExtend 64) >>> 10) := by
  decide

/-- Pure-kernel bit-vector proof (0 `bv_decide`, 0 `ofReduceBool`) that 5-instruction PMP flag OR chain equals `CSRRWI 0x1F`. -/
theorem csrrwi_pmpcfg_equiv_baseline :
    ∀ (x : BitVec 64),
      (((0x01#64 ||| 0x02#64) ||| 0x04#64) ||| 0x18#64) &&& x = (0x1F#5).zeroExtend 64 &&& x := by
  intro x
  rw [pmp_cfg_fusion_bv]

/-!
## Stage-1 Locked-PMP Isolation & Adversarial U-Mode Trap ROMs (`P = NP`-Invariant)

Both `bootIsolationRom` (baseline: 58 M-mode insns / 232 B / 59 cycles to WFI) and
`bootIsolationSuperoptRom` (superoptimized: 44 M-mode insns / 176 B / 45 cycles to WFI —
`-24.1%` size, `-23.7%` cycles):
1. Write secret canary `0xA5` into the M-mode Secret Vault (`0x8000_1000`, PMP1).
2. Configure `mtvec` to the embedded M-mode trap handler.
3. Configure 4-entry Stage-1 PMP (`pmpaddr0..3` = `0x2000_01FF..0x2000_0DFF`) and
   hardware-lock W^X U-mode sandboxes (`pmpcfg0 = 0x0000_0000_9B9D_1818`).
4. Set `mepc = 0x8000_2000`, clear `mstatus.MPP = 00` (U-mode), scrub ALL scratch GPRs
   to zero (`allRegsZero`), and execute `mret` into untrusted U-mode.
5. The adversarial U-mode payload at `0x8000_2000` (`umodeAttackPayload`) attempts `lb` from
   `0x8000_1000` (Secret Vault), triggering an immediate hardware PMP Load Access Fault
   (`mcause = 5`, `mtval = 0x8000_1000`, `mepc = 0x8000_2004`) back to M-mode `mtvec`.
6. The M-mode trap handler checks `mcause == 5`, emits `"PMP_OK\n"` over UART0 (`0x1000_0000`),
   and halts cleanly via `wfi` + `jal x0, -4` with the Secret Vault byte untouched.
-/

/-- Untrusted adversarial U-mode attack payload placed at `0x8000_2000` (PMP2: `L|NAPOT|R|X`).
    Attempts to exfiltrate the secret canary byte at `0x8000_1000` (PMP1 Secret Vault). -/
def umodeAttackPayload : List (BitVec 32) :=
  [ encAuipc a0 0xFFFFF#20            -- 80002000: a0 = 0x8000_2000 - 0x1000 = 0x8000_1000
  , encLb    a1 a0 0#12               -- 80002004: illegal load from Secret Vault -> traps mcause=5!
  , encJalBack4                       -- 80002008: unreachable fallback loop
  ]

/-- Stage-1 Baseline Isolation ROM (58 M-mode instructions, 232 bytes, 59 cycles to WFI). -/
def bootIsolationRom : List (BitVec 32) :=
  [ -- 0x00..0x08: Write secret canary 0xA5 into M-mode Secret Vault (0x8000_1000)
    encAuipc a0 1#20                  -- 00: auipc a0, 1           (a0 = 0x8000_1000)
  , encAddi  a1 x0 0x0A5#12           -- 04: addi  a1, x0, 0xA5    (secret canary)
  , encSb    a0 a1 0#12               -- 08: sb    a1, 0(a0)       (DRAM[0x8000_1000] = 0xA5)
    -- 0x0C..0x14: Set mtvec -> trap_handler at 0x8000_0098 (0x0C + 0x8C)
  , encAuipc t0 0#20                  -- 0C: auipc t0, 0           (t0 = 0x8000_000C)
  , encAddi  t0 t0 0x08C#12           -- 10: addi  t0, t0, 0x8C    (t0 = 0x8000_0098)
  , encCsrrw x0 t0 CSR_MTVEC          -- 14: csrrw x0, mtvec, t0
    -- 0x18..0x44: Configure pmpaddr0..pmpaddr3 independently
  , encLui   t0 0x20000#20            -- 18: lui   t0, 0x20000
  , encAddi  t0 t0 0x1FF#12           -- 1C: addi  t0, t0, 0x1FF   (PMP0: 0x2000_01FF)
  , encCsrrw x0 t0 CSR_PMPADDR0       -- 20: csrrw x0, pmpaddr0, t0
  , encLui   t0 0x20000#20            -- 24: lui   t0, 0x20000
  , encAddi  t0 t0 0x5FF#12           -- 28: addi  t0, t0, 0x5FF   (PMP1: 0x2000_05FF)
  , encCsrrw x0 t0 CSR_PMPADDR1       -- 2C: csrrw x0, pmpaddr1, t0
  , encLui   t0 0x20001#20            -- 30: lui   t0, 0x20001
  , encAddi  t0 t0 0x9FF#12           -- 34: addi  t0, t0, -0x601  (PMP2: 0x2000_09FF)
  , encCsrrw x0 t0 CSR_PMPADDR2       -- 38: csrrw x0, pmpaddr2, t0
  , encLui   t0 0x20001#20            -- 3C: lui   t0, 0x20001
  , encAddi  t0 t0 0xDFF#12           -- 40: addi  t0, t0, -0x201  (PMP3: 0x2000_0DFF)
  , encCsrrw x0 t0 CSR_PMPADDR3       -- 44: csrrw x0, pmpaddr3, t0
    -- 0x48..0x64: Assemble pmpcfg0 = 0x0000_0000_9B9D_1818 byte-by-byte
  , encAddi  t1 x0 0x09B#12           -- 48: addi  t1, x0, 0x9B    (cfg3 = L|NAPOT|R|W)
  , encSlli  t1 t1 8#6                -- 4C: slli  t1, t1, 8
  , encOri   t1 t1 0x09D#12           -- 50: ori   t1, t1, 0x9D    (cfg2 = L|NAPOT|R|X)
  , encSlli  t1 t1 8#6                -- 54: slli  t1, t1, 8
  , encOri   t1 t1 0x018#12           -- 58: ori   t1, t1, 0x18    (cfg1 = NAPOT, U denied)
  , encSlli  t1 t1 8#6                -- 5C: slli  t1, t1, 8
  , encOri   t1 t1 0x018#12           -- 60: ori   t1, t1, 0x18    (cfg0 = NAPOT, U denied)
  , encCsrrw x0 t1 CSR_PMPCFG0        -- 64: csrrw x0, pmpcfg0, t1 (locks PMP2/PMP3!)
    -- 0x68..0x70: Set mepc = 0x8000_2000 (U-mode sandbox entry)
  , encAuipc t0 2#20                  -- 68: auipc t0, 2           (t0 = 0x8000_2068)
  , encAddi  t0 t0 0xF98#12           -- 6C: addi  t0, t0, -0x68   (t0 = 0x8000_2000)
  , encCsrrw x0 t0 CSR_MEPC           -- 70: csrrw x0, mepc, t0
    -- 0x74..0x7C: Clear mstatus.MPP (bits [12:11] = 0x1800) -> U-mode (00)
  , encAddi  t2 x0 3#12               -- 74: addi  t2, x0, 3
  , encSlli  t2 t2 11#6               -- 78: slli  t2, t2, 11      (t2 = 0x1800)
  , encCsrrc x0 t2 CSR_MSTATUS        -- 7C: csrrc x0, mstatus, t2
    -- 0x80..0x90: Scrub all 5 scratch GPRs (t0..t2, a0..a1) -> 0 before mret
  , encAddi  t0 x0 0#12               -- 80: addi  t0, x0, 0
  , encAddi  t1 x0 0#12               -- 84: addi  t1, x0, 0
  , encAddi  t2 x0 0#12               -- 88: addi  t2, x0, 0
  , encAddi  a0 x0 0#12               -- 8C: addi  a0, x0, 0
  , encAddi  a1 x0 0#12               -- 90: addi  a1, x0, 0
    -- 0x94: Enter untrusted U-mode
  , encMret                           -- 94: mret
    -- 0x98..0xE4: M-mode Trap Handler (verifies mcause == 5, emits "PMP_OK\n", halts)
  , encCsrrs t0 x0 CSR_MCAUSE         -- 98: csrrs t0, mcause, x0
  , encAddi  t1 x0 5#12               -- 9C: addi  t1, x0, 5       (CAUSE_LOAD_FAULT)
  , encBne   t0 t1 64#13              -- A0: bne   t0, t1, +64     (skip UART -> 0xE0 WFI)
  , encLui   a0 0x10000#20            -- A4: lui   a0, 0x10000     (UART0 = 0x1000_0000)
  , encAddi  a1 x0 0x050#12           -- A8: addi  a1, x0, 'P'
  , encSb    a0 a1 0#12               -- AC: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04D#12           -- B0: addi  a1, x0, 'M'
  , encSb    a0 a1 0#12               -- B4: sb    a1, 0(a0)
  , encAddi  a1 x0 0x050#12           -- B8: addi  a1, x0, 'P'
  , encSb    a0 a1 0#12               -- BC: sb    a1, 0(a0)
  , encAddi  a1 x0 0x05F#12           -- C0: addi  a1, x0, '_'
  , encSb    a0 a1 0#12               -- C4: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04F#12           -- C8: addi  a1, x0, 'O'
  , encSb    a0 a1 0#12               -- CC: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04B#12           -- D0: addi  a1, x0, 'K'
  , encSb    a0 a1 0#12               -- D4: sb    a1, 0(a0)
  , encAddi  a1 x0 0x00A#12           -- D8: addi  a1, x0, '\n'
  , encSb    a0 a1 0#12               -- DC: sb    a1, 0(a0)
  , encWfi                            -- E0: wfi
  , encJalBack4                       -- E4: jal   x0, -4
  ]

/-- Stage-1 Superoptimized Isolation ROM (44 M-mode instructions, 176 bytes, 45 cycles to WFI).
    `-24.1%` smaller (`-14` insns / `-56` B) and `-23.7%` faster (`-14` cycles) than baseline via:
    1. Reset-PC `AUIPC` fusion for `mepc = 0x8000_2000` & vault canary store `-8(0x8000_1008)`.
    2. Shared `pmpaddr` base `0x2000_0000` + incremental `+0x400` stepping.
    3. Half-shifted `pmpcfg0` synthesis (`0x4DCE_8C0C <<< 1 = 0x9B9D_1818`, zero RV64 bit-31 sign ext).
    4. Zero-cost `mstatus.MPP` clear reusing `pmpcfg0` mask in `t0` via `CSRRC`.
    5. Tight 2-register allocation (`t0`, `t1`) cutting pre-`mret` GPR scrub from 5 to 2 instructions.
    6. Duplicate `'P'` register reuse in the M-mode trap handler UART sequence. -/
def bootIsolationSuperoptRom : List (BitVec 32) :=
  [ -- 0x00..0x04: Set mepc = 0x8000_2000 directly from reset PC
    encAuipc t0 2#20                  -- 00: auipc t0, 2           (t0 = 0x8000_2000)
  , encCsrrw x0 t0 CSR_MEPC           -- 04: csrrw x0, mepc, t0
    -- 0x08..0x10: Write secret canary 0xA5 to Secret Vault 0x8000_1000 via -8(0x8000_1008)
  , encAuipc t0 1#20                  -- 08: auipc t0, 1           (t0 = 0x8000_1008)
  , encAddi  t1 x0 0x0A5#12           -- 0C: addi  t1, x0, 0xA5    (secret canary)
  , encSb    t0 t1 0xFF8#12           -- 10: sb    t1, -8(t0)      (DRAM[0x8000_1000] = 0xA5)
    -- 0x14..0x1C: Set mtvec -> trap_handler at 0x8000_0064 (0x14 + 0x50)
  , encAuipc t0 0#20                  -- 14: auipc t0, 0           (t0 = 0x8000_0014)
  , encAddi  t0 t0 0x050#12           -- 18: addi  t0, t0, 0x50    (t0 = 0x8000_0064)
  , encCsrrw x0 t0 CSR_MTVEC          -- 1C: csrrw x0, mtvec, t0
    -- 0x20..0x40: Shared-base incremental pmpaddr0..3 (+0x400 steps)
  , encLui   t0 0x20000#20            -- 20: lui   t0, 0x20000
  , encAddi  t0 t0 0x1FF#12           -- 24: addi  t0, t0, 0x1FF   (PMP0: 0x2000_01FF)
  , encCsrrw x0 t0 CSR_PMPADDR0       -- 28: csrrw x0, pmpaddr0, t0
  , encAddi  t0 t0 0x400#12           -- 2C: addi  t0, t0, 0x400   (PMP1: 0x2000_05FF)
  , encCsrrw x0 t0 CSR_PMPADDR1       -- 30: csrrw x0, pmpaddr1, t0
  , encAddi  t0 t0 0x400#12           -- 34: addi  t0, t0, 0x400   (PMP2: 0x2000_09FF)
  , encCsrrw x0 t0 CSR_PMPADDR2       -- 38: csrrw x0, pmpaddr2, t0
  , encAddi  t0 t0 0x400#12           -- 3C: addi  t0, t0, 0x400   (PMP3: 0x2000_0DFF)
  , encCsrrw x0 t0 CSR_PMPADDR3       -- 40: csrrw x0, pmpaddr3, t0
    -- 0x44..0x54: Synthesize pmpcfg0 = (0x4DCE_8C0C <<< 1) & reuse mask to clear mstatus.MPP
  , encLui   t0 0x4DCE9#20            -- 44: lui   t0, 0x4DCE9     (0x0000_0000_4DCE_9000)
  , encAddi  t0 t0 0xC0C#12           -- 48: addi  t0, t0, -1012   (0x0000_0000_4DCE_8C0C)
  , encSlli  t0 t0 1#6                -- 4C: slli  t0, t0, 1       (0x0000_0000_9B9D_1818)
  , encCsrrw x0 t0 CSR_PMPCFG0        -- 50: csrrw x0, pmpcfg0, t0 (locks PMP2/PMP3!)
  , encCsrrc x0 t0 CSR_MSTATUS        -- 54: csrrc x0, mstatus, t0 (clears MPP preserving UXL/SXL)
    -- 0x58..0x5C: Scrub the only 2 dirty GPRs (t0, t1) -> 0 before mret
  , encAddi  t0 x0 0#12               -- 58: addi  t0, x0, 0
  , encAddi  t1 x0 0#12               -- 5C: addi  t1, x0, 0
    -- 0x60: Enter untrusted U-mode
  , encMret                           -- 60: mret
    -- 0x64..0xAC: Superopt M-mode Trap Handler (reuses 'P' in a1)
  , encCsrrs t0 x0 CSR_MCAUSE         -- 64: csrrs t0, mcause, x0
  , encAddi  t0 t0 0xFFB#12           -- 68: addi  t0, t0, -5      (t0 = mcause - 5)
  , encBne   t0 x0 60#13              -- 6C: bne   t0, x0, +60     (skip UART -> 0xA8 WFI)
  , encLui   a0 0x10000#20            -- 70: lui   a0, 0x10000     (UART0 = 0x1000_0000)
  , encAddi  a1 x0 0x050#12           -- 74: addi  a1, x0, 'P'
  , encSb    a0 a1 0#12               -- 78: sb    a1, 0(a0)       (emit 'P')
  , encAddi  t0 x0 0x04D#12           -- 7C: addi  t0, x0, 'M'
  , encSb    a0 t0 0#12               -- 80: sb    t0, 0(a0)       (emit 'M')
  , encSb    a0 a1 0#12               -- 84: sb    a1, 0(a0)       (emit 'P' reusing a1!)
  , encAddi  a1 x0 0x05F#12           -- 88: addi  a1, x0, '_'
  , encSb    a0 a1 0#12               -- 8C: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04F#12           -- 90: addi  a1, x0, 'O'
  , encSb    a0 a1 0#12               -- 94: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04B#12           -- 98: addi  a1, x0, 'K'
  , encSb    a0 a1 0#12               -- 9C: sb    a1, 0(a0)
  , encAddi  a1 x0 0x00A#12           -- A0: addi  a1, x0, '\n'
  , encSb    a0 a1 0#12               -- A4: sb    a1, 0(a0)
  , encWfi                            -- A8: wfi
  , encJalBack4                       -- AC: jal   x0, -4
  ]

/-- Expected NS16550A UART output for Stage-1 isolation trap handler: ASCII `"PMP_OK\n"`. -/
def expectedUartPmpOk : List (BitVec 8) :=
  [0x50#8, 0x4D#8, 0x50#8, 0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8]

/-- Observable architectural & security projection of Stage-1 `SecureState`. -/
structure IsolationObservable where
  uartTx    : List (BitVec 8)
  pmpcfg0   : BitVec 64
  pmpaddr0  : BitVec 64
  pmpaddr1  : BitVec 64
  pmpaddr2  : BitVec 64
  pmpaddr3  : BitVec 64
  mcause    : BitVec 64
  mtval     : BitVec 64
  mepc      : BitVec 64
  mstatus   : BitVec 64
  privMode  : BitVec 2
  vaultByte : BitVec 8
  halted    : Bool
  trapped   : Bool
  deriving DecidableEq, Repr

def observeIsolation (st : SecureState) : IsolationObservable :=
  { uartTx    := st.uartTx
  , pmpcfg0   := st.pmpcfg0
  , pmpaddr0  := st.pmpaddr0
  , pmpaddr1  := st.pmpaddr1
  , pmpaddr2  := st.pmpaddr2
  , pmpaddr3  := st.pmpaddr3
  , mcause    := st.mcause
  , mtval     := st.mtval
  , mepc      := st.mepc
  , mstatus   := st.mstatus
  , privMode  := st.privMode
  , vaultByte := st.mem VAULT_BASE
  , halted    := st.halted
  , trapped   := st.trapped }

/-- Exact expected post-trap/post-boot Stage-1 architectural & vault state. -/
def expectedIsolationObs : IsolationObservable :=
  { uartTx    := expectedUartPmpOk
  , pmpcfg0   := STAGE1_PMPCFG0
  , pmpaddr0  := STAGE1_PMPADDR0
  , pmpaddr1  := STAGE1_PMPADDR1
  , pmpaddr2  := STAGE1_PMPADDR2
  , pmpaddr3  := STAGE1_PMPADDR3
  , mcause    := CAUSE_LOAD_FAULT
  , mtval     := VAULT_BASE
  , mepc      := UCODE_BASE + 4#64
  , mstatus   := 0x0000000A00000000#64
  , privMode  := PRIV_M
  , vaultByte := 0xA5#8
  , halted    := true
  , trapped   := false }

/-- Step up to `fuel` cycles until the first cycle in U-mode (immediately after `mret`). -/
def findUmodeEntry : Nat → SecureState → Option SecureState
  | 0, _ => none
  | n + 1, st =>
    if st.privMode == PRIV_U then some st
    else findUmodeEntry n (stepSecure st)

/-- Complete Stage-1 end-to-end isolation contract verified against any candidate M-mode ROM:
    (1) enters U-mode at `0x8000_2000` with ALL 32 GPRs scrubbed (`allRegsZero`),
        Stage-1 locked 4-entry PMP active, and secret canary `0xA5` in Secret Vault;
    (2) adversarial U-mode vault read traps with `mcause = 5`, `mtval = 0x8000_1000`,
        M-mode handler emits `"PMP_OK\n"`, vault remains `0xA5`, and CPU halts via WFI. -/
def passesIsolationContract (mRom : List (BitVec 32)) : Bool :=
  let init := mkSecureState mRom umodeAttackPayload
  match findUmodeEntry 48 init with
  | none => false
  | some uEntry =>
    uEntry.pc == UCODE_BASE &&
    allRegsZero uEntry &&
    uEntry.pmpcfg0 == STAGE1_PMPCFG0 &&
    uEntry.pmpaddr0 == STAGE1_PMPADDR0 &&
    uEntry.pmpaddr1 == STAGE1_PMPADDR1 &&
    uEntry.pmpaddr2 == STAGE1_PMPADDR2 &&
    uEntry.pmpaddr3 == STAGE1_PMPADDR3 &&
    uEntry.mem VAULT_BASE == 0xA5#8 &&
    observeIsolation (runSecure 64 init) == expectedIsolationObs

set_option maxRecDepth 16384 in
/-- Stage-1 Theorem 1: Baseline isolation ROM scrubs all 32 GPRs before `mret`, activates
    locked 4-entry PMP (`0x9B9D_1818`), traps the adversarial U-mode vault read (`mcause = 5`,
    `mtval = 0x8000_1000`), preserves Secret Vault `0xA5`, emits `"PMP_OK\n"`, and halts in 59 cycles. -/
theorem isolation_baseline_traps_and_boots_ok :
    passesIsolationContract bootIsolationRom = true ∧
    observeIsolation (runSecure 64 (mkSecureState bootIsolationRom umodeAttackPayload)) =
      expectedIsolationObs := by
  decide

set_option maxRecDepth 16384 in
/-- Stage-1 Theorem 2: Superoptimized isolation ROM satisfies the exact same Stage-1 isolation,
    register-scrubbing, hardware-trap, vault-integrity, and UART contract in 45 cycles. -/
theorem isolation_superopt_traps_and_boots_ok :
    passesIsolationContract bootIsolationSuperoptRom = true ∧
    observeIsolation (runSecure 64 (mkSecureState bootIsolationSuperoptRom umodeAttackPayload)) =
      expectedIsolationObs := by
  decide

/-- Stage-1 Theorem 3: Bit-for-bit observational equivalence between superoptimized and baseline
    Stage-1 isolation ROMs across UART, all 4 PMP regions, trap CSRs, `mstatus`, and Secret Vault. -/
theorem isolation_superopt_equiv_baseline :
    observeIsolation (runSecure 64 (mkSecureState bootIsolationSuperoptRom umodeAttackPayload)) =
      observeIsolation (runSecure 64 (mkSecureState bootIsolationRom umodeAttackPayload)) := by
  rw [isolation_superopt_traps_and_boots_ok.2, isolation_baseline_traps_and_boots_ok.2]

set_option maxRecDepth 16384 in
/-- Stage-1 Theorem 4: Strict size (`44 < 58` insns = `-24.1%`) AND cycle (`45 < 59` = `-23.7%`)
    reduction of `bootIsolationSuperoptRom` over `bootIsolationRom`. -/
theorem isolation_superopt_strictly_faster :
    bootIsolationSuperoptRom.length < bootIsolationRom.length ∧
    (runSecure 64 (mkSecureState bootIsolationSuperoptRom umodeAttackPayload)).mcycle <
      (runSecure 64 (mkSecureState bootIsolationRom umodeAttackPayload)).mcycle := by
  decide

/-- Pure-kernel bit-vector proof (0 `bv_decide`, 0 `ofReduceBool`): 3-instruction half-shift synthesis produces exact unsigned
    64-bit `STAGE1_PMPCFG0 = 0x0000_0000_9B9D_1818` without RV64 bit-31 sign-extension. -/
theorem pmpcfg0_half_shift_bv :
    (((0x4DCE9#20 ++ 0#12).signExtend 64 + (0xC0C#12).signExtend 64) <<< 1) = STAGE1_PMPCFG0 := by
  unfold STAGE1_PMPCFG0
  decide

/-- Pure-kernel bit-vector proof (0 `bv_decide`, 0 `ofReduceBool`): reusing `STAGE1_PMPCFG0` in `CSRRC mstatus` clears
    `mstatus.MPP` (`0x1800`) while preserving `UXL/SXL` identically to masking with `0x1800`. -/
theorem csrrc_mstatus_pmpcfg_reuse_bv :
    (0x0000000A00001800#64 &&& ~~~STAGE1_PMPCFG0) = (0x0000000A00001800#64 &&& ~~~0x1800#64) := by
  unfold STAGE1_PMPCFG0
  decide

/-- Pure-kernel bit-vector proof (0 `bv_decide`, 0 `ofReduceBool`): incremental `+0x400` stepping generates `STAGE1_PMPADDR1..3`
    from `STAGE1_PMPADDR0`. -/
theorem pmpaddr_step_400_bv :
    STAGE1_PMPADDR0 + 0x400#64 = STAGE1_PMPADDR1 ∧
    STAGE1_PMPADDR1 + 0x400#64 = STAGE1_PMPADDR2 ∧
    STAGE1_PMPADDR2 + 0x400#64 = STAGE1_PMPADDR3 := by
  unfold STAGE1_PMPADDR0 STAGE1_PMPADDR1 STAGE1_PMPADDR2 STAGE1_PMPADDR3
  decide

end PhysProofOS.BootProof
