import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu

/-!
# PhysProofISA.Stage3Isa — RV64IM + Zicsr + 8-Entry Locked PMP + Live Sv39 MMU

Self-contained Stage-3 operational semantics extending `PhysProofISA.Rv64` without modifying any
Phase-1 / Stage-1 / Stage-2 definitions or proofs:

- **RV64I + all 13 instructions of RV64M + RV64W (`addiw`/`slliw`/`srliw`/`sraiw`/
  `addw`/`subw`/`sllw`/`srlw`/`sraw`) + Zicsr + Privileged (`ecall`, `ebreak`, `wfi`, `mret`, `sret`,
  `sfence.vma`)** for exact bare-metal $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC arithmetic and `rustc` RV64GC
  translation validation.
- **Full 8-Entry Priority Hardware-Locked PMP (`pmpcfg0` bytes `0..7`, `pmpaddr0..7`)** enforcing
  `L=1` immutability across all 8 entries (preserving `pmp0..3` bit-for-bit identical to Stage-1/2
  while adding Domain B code/data sandboxes `pmp4..5` and a hardware-locked read-only 32 KB
  Sv39 page-table arena `pmp6`).
- **M, S and U-mode** with the CSRs of S-mode and the fields `MPRV`, `SUM`, `MXR`, `TVM`, `TW` and `TSR` of
  `mstatus`. All traps go to M-mode.
- **Live 3-Level Sv39 Virtual-to-Physical Translation (`translateStage3`)** inside `stepStage3`:
  separates Sv39 Page Faults (`mcause = 12/13/15`) from hardware PMP Access Faults
  (`mcause = 1/5/7`).

The test in `scripts/lockstep/` compares `stepStage3` step by step with the core `PhysProofSoC.SocCore`, and the core
with its Rust version `soc-wasm`. With `--sail` it also compares `stepStage3` and `SocCore` with the simulator of the
official Sail model. CI does not run that part.
-/

namespace PhysProofISA.Stage3Isa

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu

/-! ### Stage-3 CSR & Exception Constants -/

def CSR_PMPADDR4 : BitVec 12 := 0x3B4#12
def CSR_PMPADDR5 : BitVec 12 := 0x3B5#12
def CSR_PMPADDR6 : BitVec 12 := 0x3B6#12
def CSR_PMPADDR7 : BitVec 12 := 0x3B7#12

/-- RISC-V Sv39 Synchronous Page Fault Exception Cause Codes (`mcause`). -/
def CAUSE_FETCH_PAGE_FAULT : BitVec 64 := 12#64
def CAUSE_LOAD_PAGE_FAULT  : BitVec 64 := 13#64
def CAUSE_STORE_PAGE_FAULT : BitVec 64 := 15#64

/-- RISC-V address-misaligned exception cause codes (`mcause`), raised by this model only for an
    access that crosses a 4 KiB page while Sv39 translation is active (`crossesPageSv39`). A jump to a
    misaligned address raises `CAUSE_FETCH_MISALIGNED` (cause 0, in `Rv64Isa`). -/
def CAUSE_LOAD_MISALIGNED  : BitVec 64 := 4#64
def CAUSE_STORE_MISALIGNED : BitVec 64 := 6#64

/-- Stage-3 Physical Memory Map (inside 64 KB DRAM `0x8000_0000..0x8000_FFFF`). -/
def DOMA_CODE_BASE : BitVec 64 := 0x80002000#64
def DOMA_DATA_BASE : BitVec 64 := 0x80003000#64
def DOMB_CODE_BASE : BitVec 64 := 0x80004000#64
def DOMB_DATA_BASE : BitVec 64 := 0x80005000#64
def STAGE3_PT_BASE : BitVec 64 := 0x80008000#64

def inDomACode (a : BitVec 64) : Bool := 0x80002000#64 <= a && a <= 0x80002FFF#64
def inDomAData (a : BitVec 64) : Bool := 0x80003000#64 <= a && a <= 0x80003FFF#64
def inDomBCode (a : BitVec 64) : Bool := 0x80004000#64 <= a && a <= 0x80004FFF#64
def inDomBData (a : BitVec 64) : Bool := 0x80005000#64 <= a && a <= 0x80005FFF#64
def inStage3Pt (a : BitVec 64) : Bool := 0x80008000#64 <= a && a <= 0x8000FFFF#64

/-- Stage-3 7-Entry Locked PMP Contract (`pmpcfg0 = 0x0099_9B9D_9B9D_1818`):
    - `pmp0` (`0x8000_0000`, 4 KB): `0x18` M-mode ROM + Trap/ECALL Handler
    - `pmp1` (`0x8000_1000`, 4 KB): `0x18` M-mode Secret Vault + WC Keys + IPC Mailbox
    - `pmp2` (`0x8000_2000`, 4 KB): `0x9D` Locked W^X `R|X` Domain A U-Code
    - `pmp3` (`0x8000_3000`, 4 KB): `0x9B` Locked W^X `R|W` Domain A U-Data
    - `pmp4` (`0x8000_4000`, 4 KB): `0x9D` Locked W^X `R|X` Domain B U-Code
    - `pmp5` (`0x8000_5000`, 4 KB): `0x9B` Locked W^X `R|W` Domain B U-Data
    - `pmp6` (`0x8000_8000`, 32 KB): `0x99` Locked W^X `R`-only Sv39 Page-Table Arena -/
def STAGE3_PMPADDR0 : BitVec 64 := STAGE1_PMPADDR0       -- 0x2000_01FF
def STAGE3_PMPADDR1 : BitVec 64 := STAGE1_PMPADDR1       -- 0x2000_05FF
def STAGE3_PMPADDR2 : BitVec 64 := STAGE1_PMPADDR2       -- 0x2000_09FF
def STAGE3_PMPADDR3 : BitVec 64 := STAGE1_PMPADDR3       -- 0x2000_0DFF
def STAGE3_PMPADDR4 : BitVec 64 := 0x200011FF#64         -- 0x8000_4000..0x8000_4FFF (4 KB)
def STAGE3_PMPADDR5 : BitVec 64 := 0x200015FF#64         -- 0x8000_5000..0x8000_5FFF (4 KB)
def STAGE3_PMPADDR6 : BitVec 64 := 0x20002FFF#64         -- 0x8000_8000..0x8000_FFFF (32 KB)
def STAGE3_PMPADDR7 : BitVec 64 := 0#64
def STAGE3_PMPCFG0  : BitVec 64 := 0x00999B9D9B9D1818#64

/-! ### Additional RV64M + RV64W + Privileged Encoders -/

private def encOp3 (opcode : BitVec 7) (funct7 : BitVec 7) (funct3 : BitVec 3)
    (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  funct7 ++ rs2 ++ rs1 ++ funct3 ++ rd ++ opcode

def encMul    (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0110011#7 0b0000001#7 0b000#3 rd rs1 rs2
def encMulhu  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0110011#7 0b0000001#7 0b011#3 rd rs1 rs2
def encDivu   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0110011#7 0b0000001#7 0b101#3 rd rs1 rs2
def encRemu   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0110011#7 0b0000001#7 0b111#3 rd rs1 rs2

def encAddiw  (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0011011#7
def encSlliw  (rd rs1 : BitVec 5) (shamt : BitVec 5) : BitVec 32 :=
  0b0000000#7 ++ shamt ++ rs1 ++ 0b001#3 ++ rd ++ 0b0011011#7
def encSrliw  (rd rs1 : BitVec 5) (shamt : BitVec 5) : BitVec 32 :=
  0b0000000#7 ++ shamt ++ rs1 ++ 0b101#3 ++ rd ++ 0b0011011#7
def encSraiw  (rd rs1 : BitVec 5) (shamt : BitVec 5) : BitVec 32 :=
  0b0100000#7 ++ shamt ++ rs1 ++ 0b101#3 ++ rd ++ 0b0011011#7

def encAddw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0111011#7 0b0000000#7 0b000#3 rd rs1 rs2
def encSubw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0111011#7 0b0100000#7 0b000#3 rd rs1 rs2
def encSllw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0111011#7 0b0000000#7 0b001#3 rd rs1 rs2
def encSrlw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0111011#7 0b0000000#7 0b101#3 rd rs1 rs2
def encSraw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp3 0b0111011#7 0b0100000#7 0b101#3 rd rs1 rs2

/-- `SFENCE.VMA rs1, rs2` (RISC-V Privileged Spec §4.2.1). `sfence.vma x0, x0 = 0x12000073`. -/
def encSfenceVma (rs1 rs2 : BitVec 5 := 0#5) : BitVec 32 :=
  0b0001001#7 ++ rs2 ++ rs1 ++ 0b000#3 ++ 0#5 ++ 0b1110011#7

/-- The RV64M instructions besides `mul`, `mulhu`, `divu` and `remu`, which have constructors of their own. -/
inductive MulDivOp where
  | mulh | mulhsu | div | rem | mulw | divw | divuw | remw | remuw
  deriving DecidableEq, Repr

/-- The multiplications. `Zkt` requires a latency for them that does not depend on the operands; the others may take
    a time that does. -/
def MulDivOp.isMul : MulDivOp → Bool
  | .mulh | .mulhsu | .mulw => true
  | .div | .rem | .divw | .divuw | .remw | .remuw => false

/-- The value for `rd`. Division by zero gives a quotient with all bits set and the dividend as the remainder; the
    smallest number divided by `-1` gives itself with remainder 0 (Unprivileged ISA, "M" extension). -/
def MulDivOp.eval (op : MulDivOp) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .mulh   => (a.signExtend 128 * b.signExtend 128).extractLsb' 64 64
  | .mulhsu => (a.signExtend 128 * b.zeroExtend 128).extractLsb' 64 64
  | .div    =>
    if b == 0#64 then 0xFFFFFFFFFFFFFFFF#64
    else if a == 0x8000000000000000#64 && b == 0xFFFFFFFFFFFFFFFF#64 then a
    else BitVec.sdiv a b
  | .rem    =>
    if b == 0#64 then a
    else if a == 0x8000000000000000#64 && b == 0xFFFFFFFFFFFFFFFF#64 then 0#64
    else BitVec.srem a b
  | .mulw   => (a.extractLsb' 0 32 * b.extractLsb' 0 32).signExtend 64
  | .divw   =>
    let a32 : BitVec 32 := a.extractLsb' 0 32
    let b32 : BitVec 32 := b.extractLsb' 0 32
    let r32 : BitVec 32 :=
      if b32 == 0#32 then 0xFFFFFFFF#32
      else if a32 == 0x80000000#32 && b32 == 0xFFFFFFFF#32 then a32
      else BitVec.sdiv a32 b32
    r32.signExtend 64
  | .divuw  =>
    let a32 : BitVec 32 := a.extractLsb' 0 32
    let b32 : BitVec 32 := b.extractLsb' 0 32
    let r32 : BitVec 32 := if b32 == 0#32 then 0xFFFFFFFF#32 else BitVec.ofNat 32 (a32.toNat / b32.toNat)
    r32.signExtend 64
  | .remw   =>
    let a32 : BitVec 32 := a.extractLsb' 0 32
    let b32 : BitVec 32 := b.extractLsb' 0 32
    let r32 : BitVec 32 :=
      if b32 == 0#32 then a32
      else if a32 == 0x80000000#32 && b32 == 0xFFFFFFFF#32 then 0#32
      else BitVec.srem a32 b32
    r32.signExtend 64
  | .remuw  =>
    let a32 : BitVec 32 := a.extractLsb' 0 32
    let b32 : BitVec 32 := b.extractLsb' 0 32
    let r32 : BitVec 32 := if b32 == 0#32 then a32 else BitVec.ofNat 32 (a32.toNat % b32.toNat)
    r32.signExtend 64

private def encM (opcode : BitVec 7) (funct3 : BitVec 3) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  0b0000001#7 ++ rs2 ++ rs1 ++ funct3 ++ rd ++ opcode

/-- The word of an instruction in `MulDivOp`. -/
def encMulDiv (op : MulDivOp) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  match op with
  | .mulh   => encM 0b0110011#7 0b001#3 rd rs1 rs2
  | .mulhsu => encM 0b0110011#7 0b010#3 rd rs1 rs2
  | .div    => encM 0b0110011#7 0b100#3 rd rs1 rs2
  | .rem    => encM 0b0110011#7 0b110#3 rd rs1 rs2
  | .mulw   => encM 0b0111011#7 0b000#3 rd rs1 rs2
  | .divw   => encM 0b0111011#7 0b100#3 rd rs1 rs2
  | .divuw  => encM 0b0111011#7 0b101#3 rd rs1 rs2
  | .remw   => encM 0b0111011#7 0b110#3 rd rs1 rs2
  | .remuw  => encM 0b0111011#7 0b111#3 rd rs1 rs2

def encMulh   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .mulh rd rs1 rs2
def encMulhsu (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .mulhsu rd rs1 rs2
def encDiv    (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .div rd rs1 rs2
def encRem    (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .rem rd rs1 rs2
def encMulw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .mulw rd rs1 rs2
def encDivw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .divw rd rs1 rs2
def encDivuw  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .divuw rd rs1 rs2
def encRemw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .remw rd rs1 rs2
def encRemuw  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encMulDiv .remuw rd rs1 rs2

/-- Supervisor trap return `SRET` (`0x1020_0073`, RISC-V Privileged Spec §3.3.2). -/
def encSret : BitVec 32 := 0x10200073#32

/-! ### Decoded Stage-3 RV64IM (I + M + Zicsr + Priv) AST & Exact Decoder -/

inductive Stage3Instr where
  | base      (i : Instr)
  | mul       (rd rs1 rs2 : BitVec 5)
  | mulhu     (rd rs1 rs2 : BitVec 5)
  | divu      (rd rs1 rs2 : BitVec 5)
  | remu      (rd rs1 rs2 : BitVec 5)
  | mulDiv    (op : MulDivOp) (rd rs1 rs2 : BitVec 5)
  | addiw     (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | slliw     (rd rs1 : BitVec 5) (shamt : BitVec 5)
  | srliw     (rd rs1 : BitVec 5) (shamt : BitVec 5)
  | sraiw     (rd rs1 : BitVec 5) (shamt : BitVec 5)
  | addw      (rd rs1 rs2 : BitVec 5)
  | subw      (rd rs1 rs2 : BitVec 5)
  | sllw      (rd rs1 rs2 : BitVec 5)
  | srlw      (rd rs1 rs2 : BitVec 5)
  | sraw      (rd rs1 rs2 : BitVec 5)
  | sfenceVma (rs1 rs2 : BitVec 5)
  | fence
  | sret
  deriving DecidableEq, Repr

/-- Exact 32-bit Stage-3 RV64IM decoder extending `PhysProofISA.Rv64.decode`. -/
def decodeStage3 (w : BitVec 32) : Stage3Instr :=
  let opcode := w.extractLsb' 0 7
  let rd     := w.extractLsb' 7 5
  let funct3 := w.extractLsb' 12 3
  let rs1    := w.extractLsb' 15 5
  let rs2    := w.extractLsb' 20 5
  let funct7 := w.extractLsb' 25 7
  if opcode == 0b0001111#7 then
    -- `fence` and `fence.i`; the other values of `funct3` are reserved or belong to absent extensions
    if funct3 == 0b000#3 || funct3 == 0b001#3 then .fence else .base (.illegal w)
  else if opcode == 0b1110011#7 && funct3 == 0#3 && funct7 == 0b0001001#7 && rd == 0#5 then
    .sfenceVma rs1 rs2
  else if w == encSret then .sret
  else if opcode == 0b0110011#7 && funct7 == 0b0000001#7 then
    if funct3 == 0b000#3 then .mul rd rs1 rs2
    else if funct3 == 0b011#3 then .mulhu rd rs1 rs2
    else if funct3 == 0b101#3 then .divu rd rs1 rs2
    else if funct3 == 0b111#3 then .remu rd rs1 rs2
    else if funct3 == 0b001#3 then .mulDiv .mulh rd rs1 rs2
    else if funct3 == 0b010#3 then .mulDiv .mulhsu rd rs1 rs2
    else if funct3 == 0b100#3 then .mulDiv .div rd rs1 rs2
    else .mulDiv .rem rd rs1 rs2
  else if opcode == 0b0011011#7 then
    let imm12 := w.extractLsb' 20 12
    let shamt := w.extractLsb' 20 5
    if funct3 == 0b000#3 then .addiw rd rs1 imm12
    else if funct3 == 0b001#3 && funct7 == 0b0000000#7 then .slliw rd rs1 shamt
    else if funct3 == 0b101#3 && funct7 == 0b0000000#7 then .srliw rd rs1 shamt
    else if funct3 == 0b101#3 && funct7 == 0b0100000#7 then .sraiw rd rs1 shamt
    else .base (.illegal w)
  else if opcode == 0b0111011#7 then
    if funct7 == 0b0000000#7 then
      if funct3 == 0b000#3 then .addw rd rs1 rs2
      else if funct3 == 0b001#3 then .sllw rd rs1 rs2
      else if funct3 == 0b101#3 then .srlw rd rs1 rs2
      else .base (.illegal w)
    else if funct7 == 0b0100000#7 then
      if funct3 == 0b000#3 then .subw rd rs1 rs2
      else if funct3 == 0b101#3 then .sraw rd rs1 rs2
      else .base (.illegal w)
    else if funct7 == 0b0000001#7 then
      if funct3 == 0b000#3 then .mulDiv .mulw rd rs1 rs2
      else if funct3 == 0b100#3 then .mulDiv .divw rd rs1 rs2
      else if funct3 == 0b101#3 then .mulDiv .divuw rd rs1 rs2
      else if funct3 == 0b110#3 then .mulDiv .remw rd rs1 rs2
      else if funct3 == 0b111#3 then .mulDiv .remuw rd rs1 rs2
      else .base (.illegal w)
    else .base (.illegal w)
  else
    .base (decode w)

/-! ### Stage-3 Machine State (8-Entry Locked PMP + Live Sv39 MMU) -/

structure Stage3State where
  pc       : BitVec 64 := RESET_PC
  regs     : BitVec 5 → BitVec 64 := fun _ => 0#64
  mem      : BitVec 64 → BitVec 8 := fun _ => 0#8
  pmpcfg0  : BitVec 64 := 0#64
  pmpaddr0 : BitVec 64 := 0#64
  pmpaddr1 : BitVec 64 := 0#64
  pmpaddr2 : BitVec 64 := 0#64
  pmpaddr3 : BitVec 64 := 0#64
  pmpaddr4 : BitVec 64 := 0#64
  pmpaddr5 : BitVec 64 := 0#64
  pmpaddr6 : BitVec 64 := 0#64
  pmpaddr7 : BitVec 64 := 0#64
  mstatus  : BitVec 64 := 0x0000000A00001800#64
  mtvec    : BitVec 64 := 0#64
  mepc     : BitVec 64 := 0#64
  mcause   : BitVec 64 := 0#64
  mtval    : BitVec 64 := 0#64
  satp     : BitVec 64 := 0#64
  mcycle   : Nat := 0
  mmuWalks : Nat := 0
  privMode : BitVec 2 := PRIV_M
  uartTx   : List (BitVec 8) := []
  halted   : Bool := false
  trapped  : Bool := false
  aux      : Stage3Aux := {}

/-- No further step changes the machine. Only `wfi` stops it; `trapped` is a record, not a stop. -/
def Stage3State.stopped (st : Stage3State) : Bool := st.halted

def stage3PmpActive (st : Stage3State) : Prop :=
  st.pmpcfg0  = STAGE3_PMPCFG0 ∧
  st.pmpaddr0 = STAGE3_PMPADDR0 ∧
  st.pmpaddr1 = STAGE3_PMPADDR1 ∧
  st.pmpaddr2 = STAGE3_PMPADDR2 ∧
  st.pmpaddr3 = STAGE3_PMPADDR3 ∧
  st.pmpaddr4 = STAGE3_PMPADDR4 ∧
  st.pmpaddr5 = STAGE3_PMPADDR5 ∧
  st.pmpaddr6 = STAGE3_PMPADDR6 ∧
  st.pmpaddr7 = STAGE3_PMPADDR7

def readReg3 (st : Stage3State) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else st.regs r

def writeReg3 (st : Stage3State) (r : BitVec 5) (v : BitVec 64) : Stage3State :=
  if r == 0#5 then st
  else { st with regs := fun k => if k == r then v else st.regs k }

def pmpCfgByte8 (pmpcfg0 : BitVec 64) (idx : Fin 8) : BitVec 8 :=
  match idx with
  | ⟨0, _⟩ => pmpcfg0.extractLsb' 0 8
  | ⟨1, _⟩ => pmpcfg0.extractLsb' 8 8
  | ⟨2, _⟩ => pmpcfg0.extractLsb' 16 8
  | ⟨3, _⟩ => pmpcfg0.extractLsb' 24 8
  | ⟨4, _⟩ => pmpcfg0.extractLsb' 32 8
  | ⟨5, _⟩ => pmpcfg0.extractLsb' 40 8
  | ⟨6, _⟩ => pmpcfg0.extractLsb' 48 8
  | ⟨7, _⟩ => pmpcfg0.extractLsb' 56 8

def pmpEntryLocked8 (pmpcfg0 : BitVec 64) (idx : Fin 8) : Bool :=
  (pmpCfgByte8 pmpcfg0 idx &&& PMP_L) != 0#8

/-- Writes to `pmpaddr_idx` are ignored: entry `idx` is locked, or entry `idx + 1` is a locked TOR
    entry, which uses `pmpaddr_idx` as its lower bound. For `idx = 7` the second part is false. -/
def pmpAddrLocked8 (pmpcfg0 : BitVec 64) (idx : Fin 8) : Bool :=
  pmpEntryLocked8 pmpcfg0 idx || pmpTorLocked (pmpcfg0.extractLsb' (8 * (idx.val + 1)) 8)

theorem pmpAddrLocked8_of_locked {pmpcfg0 : BitVec 64} {idx : Fin 8}
    (h : pmpEntryLocked8 pmpcfg0 idx = true) : pmpAddrLocked8 pmpcfg0 idx = true := by
  rw [pmpAddrLocked8, h, Bool.true_or]

def readCsr3 (st : Stage3State) (csr : BitVec 12) : BitVec 64 :=
  if csr == CSR_MSTATUS then st.mstatus
  else if csr == CSR_MISA then MISA_VALUE
  else if csr == CSR_MTVEC then st.mtvec
  else if csr == CSR_MEPC then st.mepc
  else if csr == CSR_MCAUSE then st.mcause
  else if csr == CSR_MTVAL then st.mtval
  else if csr == CSR_PMPCFG0 then st.pmpcfg0
  else if csr == CSR_PMPADDR0 then st.pmpaddr0
  else if csr == CSR_PMPADDR1 then st.pmpaddr1
  else if csr == CSR_PMPADDR2 then st.pmpaddr2
  else if csr == CSR_PMPADDR3 then st.pmpaddr3
  else if csr == CSR_PMPADDR4 then st.pmpaddr4
  else if csr == CSR_PMPADDR5 then st.pmpaddr5
  else if csr == CSR_PMPADDR6 then st.pmpaddr6
  else if csr == CSR_PMPADDR7 then st.pmpaddr7
  else if csr == CSR_SATP then st.satp
  else if csr == CSR_MCYCLE then BitVec.ofNat 64 st.mcycle + st.aux.cycleOff
  else if csr == CSR_MINSTRET then BitVec.ofNat 64 st.mcycle + st.aux.instretOff
  else if csr == CSR_SSTATUS then st.mstatus &&& SSTATUS_MASK
  else readAux st.aux csr

def writeCsr3 (st : Stage3State) (csr : BitVec 12) (v : BitVec 64) : Stage3State :=
  let mask54 : BitVec 64 := 0x003FFFFFFFFFFFFF#64
  if csr == CSR_MSTATUS then { st with mstatus := legalMstatus st.mstatus v }
  else if csr == CSR_MTVEC then { st with mtvec := legalTvec st.mtvec v }
  else if csr == CSR_MEPC then { st with mepc := legalEpc v }
  else if csr == CSR_MCAUSE then { st with mcause := v }
  else if csr == CSR_MTVAL then { st with mtval := v }
  else if csr == CSR_PMPCFG0 then
    { st with pmpcfg0 := writePmpCfg0Locked st.pmpcfg0 v }
  else if csr == CSR_PMPADDR0 then
    if pmpAddrLocked8 st.pmpcfg0 ⟨0, by decide⟩ then st else { st with pmpaddr0 := v &&& mask54 }
  else if csr == CSR_PMPADDR1 then
    if pmpAddrLocked8 st.pmpcfg0 ⟨1, by decide⟩ then st else { st with pmpaddr1 := v &&& mask54 }
  else if csr == CSR_PMPADDR2 then
    if pmpAddrLocked8 st.pmpcfg0 ⟨2, by decide⟩ then st else { st with pmpaddr2 := v &&& mask54 }
  else if csr == CSR_PMPADDR3 then
    if pmpAddrLocked8 st.pmpcfg0 ⟨3, by decide⟩ then st else { st with pmpaddr3 := v &&& mask54 }
  else if csr == CSR_PMPADDR4 then
    if pmpAddrLocked8 st.pmpcfg0 ⟨4, by decide⟩ then st else { st with pmpaddr4 := v &&& mask54 }
  else if csr == CSR_PMPADDR5 then
    if pmpAddrLocked8 st.pmpcfg0 ⟨5, by decide⟩ then st else { st with pmpaddr5 := v &&& mask54 }
  else if csr == CSR_PMPADDR6 then
    if pmpAddrLocked8 st.pmpcfg0 ⟨6, by decide⟩ then st else { st with pmpaddr6 := v &&& mask54 }
  else if csr == CSR_PMPADDR7 then
    if pmpAddrLocked8 st.pmpcfg0 ⟨7, by decide⟩ then st else { st with pmpaddr7 := v &&& mask54 }
  else if csr == CSR_SATP then { st with satp := legalSatp st.satp v }
  else if csr == CSR_SSTATUS then
    { st with mstatus := legalMstatus st.mstatus ((st.mstatus &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK)) }
  else { st with aux := writeAux st.aux (BitVec.ofNat 64 st.mcycle) csr v }

/-- Full 8-entry priority PMP check (`pmp0..pmp7`). -/
def pmpAllow8Raw (priv : BitVec 2)
    (pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 paddr : BitVec 64)
    (accessMask : BitVec 8) : Bool :=
  let cfg0 := pmpcfg0.extractLsb' 0 8
  let cfg1 := pmpcfg0.extractLsb' 8 8
  let cfg2 := pmpcfg0.extractLsb' 16 8
  let cfg3 := pmpcfg0.extractLsb' 24 8
  let cfg4 := pmpcfg0.extractLsb' 32 8
  let cfg5 := pmpcfg0.extractLsb' 40 8
  let cfg6 := pmpcfg0.extractLsb' 48 8
  let cfg7 := pmpcfg0.extractLsb' 56 8
  if pmpEntryMatch cfg0 0#64 a0 paddr then pmpCheckCfg priv cfg0 accessMask
  else if pmpEntryMatch cfg1 a0 a1 paddr then pmpCheckCfg priv cfg1 accessMask
  else if pmpEntryMatch cfg2 a1 a2 paddr then pmpCheckCfg priv cfg2 accessMask
  else if pmpEntryMatch cfg3 a2 a3 paddr then pmpCheckCfg priv cfg3 accessMask
  else if pmpEntryMatch cfg4 a3 a4 paddr then pmpCheckCfg priv cfg4 accessMask
  else if pmpEntryMatch cfg5 a4 a5 paddr then pmpCheckCfg priv cfg5 accessMask
  else if pmpEntryMatch cfg6 a5 a6 paddr then pmpCheckCfg priv cfg6 accessMask
  else if pmpEntryMatch cfg7 a6 a7 paddr then pmpCheckCfg priv cfg7 accessMask
  else priv == PRIV_M

def pmpAllow8 (st : Stage3State) (priv : BitVec 2) (paddr : BitVec 64) (accessMask : BitVec 8) : Bool :=
  pmpAllow8Raw priv st.pmpcfg0
    st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3
    st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 st.pmpaddr7
    paddr accessMask

/-- Index of the lowest-numbered of the 8 entries that matches `paddr`, `none` if no entry does. -/
def pmpFirstMatch8 (pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 paddr : BitVec 64) : Option Nat :=
  if pmpEntryMatch (pmpcfg0.extractLsb' 0 8) 0#64 a0 paddr then some 0
  else if pmpEntryMatch (pmpcfg0.extractLsb' 8 8) a0 a1 paddr then some 1
  else if pmpEntryMatch (pmpcfg0.extractLsb' 16 8) a1 a2 paddr then some 2
  else if pmpEntryMatch (pmpcfg0.extractLsb' 24 8) a2 a3 paddr then some 3
  else if pmpEntryMatch (pmpcfg0.extractLsb' 32 8) a3 a4 paddr then some 4
  else if pmpEntryMatch (pmpcfg0.extractLsb' 40 8) a4 a5 paddr then some 5
  else if pmpEntryMatch (pmpcfg0.extractLsb' 48 8) a5 a6 paddr then some 6
  else if pmpEntryMatch (pmpcfg0.extractLsb' 56 8) a6 a7 paddr then some 7
  else none

/-- `base` is 8-byte aligned and the two halves of the doubleword there are decided by different
    entries, so the access has to fail whatever the permissions are (Privileged Spec §3.7.1). See
    `PhysProofISA.Rv64.pmpSplitsDword` for why only this case needs a check. -/
def pmpSplitsDword8 (st : Stage3State) (base : BitVec 64) : Bool :=
  let first := pmpFirstMatch8 st.pmpcfg0 st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3
    st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 st.pmpaddr7
  (base &&& 7#64) == 0#64 && first base != first (base + 4#64)

/-- Every entry is off or NAPOT. This holds for all PMP configurations in this repository. -/
def PmpNapotOnly (pmpcfg0 : BitVec 64) : Prop :=
  ∀ i : Fin 8, (pmpcfg0.extractLsb' (8 * i.val) 8 >>> 3) &&& 3#8 = 0#8 ∨
    (pmpcfg0.extractLsb' (8 * i.val) 8 >>> 3) &&& 3#8 = 3#8

/-- With only NAPOT entries no aligned doubleword is split. -/
theorem pmpSplitsDword8_of_napotOnly (st : Stage3State) (h : PmpNapotOnly st.pmpcfg0)
    (base : BitVec 64) : pmpSplitsDword8 st base = false := by
  unfold pmpSplitsDword8
  dsimp only
  cases hAl : (base &&& 7#64) == 0#64
  · rfl
  · have hAl' : base &&& 7#64 = 0#64 := beq_iff_eq.mp hAl
    have hE : ∀ (cfg : BitVec 8) (p c : BitVec 64),
        ((cfg >>> 3) &&& 3#8 = 0#8 ∨ (cfg >>> 3) &&& 3#8 = 3#8) →
        pmpEntryMatch cfg p c (base + 4#64) = pmpEntryMatch cfg p c base :=
      fun cfg p c hc => pmpEntryMatch_dword cfg p c base hc hAl'
    unfold pmpFirstMatch8
    rw [hE (st.pmpcfg0.extractLsb' 0 8) _ _ (h ⟨0, by decide⟩),
        hE (st.pmpcfg0.extractLsb' 8 8) _ _ (h ⟨1, by decide⟩),
        hE (st.pmpcfg0.extractLsb' 16 8) _ _ (h ⟨2, by decide⟩),
        hE (st.pmpcfg0.extractLsb' 24 8) _ _ (h ⟨3, by decide⟩),
        hE (st.pmpcfg0.extractLsb' 32 8) _ _ (h ⟨4, by decide⟩),
        hE (st.pmpcfg0.extractLsb' 40 8) _ _ (h ⟨5, by decide⟩),
        hE (st.pmpcfg0.extractLsb' 48 8) _ _ (h ⟨6, by decide⟩),
        hE (st.pmpcfg0.extractLsb' 56 8) _ _ (h ⟨7, by decide⟩),
        bne_self_eq_false, Bool.and_false]

/-- Multi-byte PMP check: every byte of a `1/2/4/8`-byte access must satisfy PMP, and an aligned
    8-byte access must not be split between entries. -/
def pmpAllow8Range (st : Stage3State) (priv : BitVec 2) (base : BitVec 64) (width : Nat)
    (accessMask : BitVec 8) : Bool :=
  match width with
  | 0 => true
  | 1 => pmpAllow8 st priv base accessMask
  | 2 => pmpAllow8 st priv base accessMask && pmpAllow8 st priv (base + 1#64) accessMask
  | 4 => pmpAllow8 st priv base accessMask && pmpAllow8 st priv (base + 1#64) accessMask &&
         pmpAllow8 st priv (base + 2#64) accessMask && pmpAllow8 st priv (base + 3#64) accessMask
  | 8 => pmpAllow8 st priv base accessMask && pmpAllow8 st priv (base + 1#64) accessMask &&
         pmpAllow8 st priv (base + 2#64) accessMask && pmpAllow8 st priv (base + 3#64) accessMask &&
         pmpAllow8 st priv (base + 4#64) accessMask && pmpAllow8 st priv (base + 5#64) accessMask &&
         pmpAllow8 st priv (base + 6#64) accessMask && pmpAllow8 st priv (base + 7#64) accessMask &&
         !pmpSplitsDword8 st base
  | _ => false

/-! ### Live 3-Level Sv39 Translation with Distinct Page vs Access Faults -/

inductive TransResult where
  | ok (pa : BitVec 64)
  | pageFault
  | accessFault
  | misaligned
  deriving DecidableEq, Repr

/-- The access `va .. va + width - 1` touches two 4 KiB pages while Sv39 translation is active.

    `translateStage3` translates only the first byte of an access, and the load, store and fetch
    paths then use consecutive physical bytes. That is right within one page. The next virtual page
    can be mapped elsewhere, or not at all, so an access that crosses a page is refused with an
    address-misaligned exception, which the privileged specification permits for any misaligned
    access. -/
def crossesPageSv39 (st : Stage3State) (va : BitVec 64) (width : Nat) : Bool :=
  st.privMode != PRIV_M && satpMode st.satp == SATP_MODE_SV39 &&
  decide (4096 < va.toNat % 4096 + width)

/-- With `MXR = 1` a load may also read a page that is only executable. -/
def pteMxrRead (priv : BitVec 2) (mstatus pte : BitVec 64) (acc : MemAccess) : Bool :=
  match acc with
  | .read => mstatus.getLsbD 19 && pteX pte && !pteReservedRW pte &&
      pteAllowsAccess priv (mstatus.getLsbD 18) (pte ||| PTE_R) .read
  | _ => false

/-- Check of the entry that maps the page: the permissions with `SUM` and `MXR`, the Accessed bit, and for a
    store the Dirty bit. -/
def pteAllowsHw (priv : BitVec 2) (mstatus pte : BitVec 64) (acc : MemAccess) : Bool :=
  (pteAllowsAccess priv (mstatus.getLsbD 18) pte acc || pteMxrRead priv mstatus pte acc) &&
  pteA pte &&
  (match acc with | .write => pteD pte | _ => true)

/-- Final checks on the translated address `pa` of the first byte. An access inside one page must pass
    PMP for all its bytes. An access that crosses a page has no single physical range: PMP checks its
    first byte only, and the access is refused either way. Page and access faults on the first byte
    thus come before address-misaligned; the specification leaves that priority to the
    implementation. -/
private def pmpGate (st : Stage3State) (va pa : BitVec 64) (width : Nat) (acc : MemAccess) : TransResult :=
  if crossesPageSv39 st va width then
    if pmpAllow8 st st.privMode pa (accessToPmpMask acc) then .misaligned else .accessFault
  else if pmpAllow8Range st st.privMode pa width (accessToPmpMask acc) then .ok pa
  else .accessFault

private theorem pmpGate_eq_ok_implies (st : Stage3State) (va pa pa' : BitVec 64) (width : Nat) (acc : MemAccess)
    (h : pmpGate st va pa width acc = .ok pa') :
    pa' = pa ∧ pmpAllow8Range st st.privMode pa width (accessToPmpMask acc) = true ∧
    crossesPageSv39 st va width = false := by
  unfold pmpGate at h
  cases hx : crossesPageSv39 st va width
  · cases hc : pmpAllow8Range st st.privMode pa width (accessToPmpMask acc)
    · rw [hx, hc] at h; cases h
    · rw [hx, hc] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rw [hx] at h
    cases hb : pmpAllow8 st st.privMode pa (accessToPmpMask acc) <;> (rw [hb] at h; cases h)

/-- Pure 3-level Sv39 walk returning raw physical address before final PMP defense-in-depth gate. -/
private def sv39RawWalk3 (st : Stage3State) (va : BitVec 64) (acc : MemAccess) : TransResult :=
  if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then
    .ok va
  else if satpMode st.satp != SATP_MODE_SV39 then
    .accessFault
  else if !isCanonicalSv39 va then
    .pageFault
  else
    let l2Base   : BitVec 64 := (satpPpn st.satp).zeroExtend 64 <<< 12
    let vpn2     : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
    let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
    if !(pmpAllow8Range st PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then
      .accessFault
    else
      let pte2 := readU64 st.mem pteAddr2
      if !pteValid pte2 || pteReserved pte2 then .pageFault
      else if pteIsLeaf pte2 then
        if (ptePpn pte2).extractLsb' 0 18 != 0#18 then .pageFault
        else if !pteAllowsHw st.privMode st.mstatus pte2 acc then .pageFault
        else
          let ppn64 : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          .ok ((ppn64 &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
      else
        let l1Base   : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
        let vpn1     : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
        let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
        if !(pmpAllow8Range st PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then
          .accessFault
        else
          let pte1 := readU64 st.mem pteAddr1
          if !pteValid pte1 || pteReserved pte1 then .pageFault
          else if pteIsLeaf pte1 then
            if (ptePpn pte1).extractLsb' 0 9 != 0#9 then .pageFault
            else if !pteAllowsHw st.privMode st.mstatus pte1 acc then .pageFault
            else
              let ppn64 : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              .ok ((ppn64 &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
          else
            let l0Base   : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
            let vpn0     : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
            let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
            if !(pmpAllow8Range st PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then
              .accessFault
            else
              let pte0 := readU64 st.mem pteAddr0
              if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 then .pageFault
              else if !pteAllowsHw st.privMode st.mstatus pte0 acc then .pageFault
              else
                let ppn64 : BitVec 64 := (ptePpn pte0).zeroExtend 64 <<< 12
                .ok ((ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64))

/-- Live 3-level Sv39 walk + 8-entry PMP defense-in-depth + refusal of page-crossing accesses.
    Implicit PTW PTE reads are checked against PMP using `PRIV_S` per RISC-V Priv Spec §3.7.1. -/
def translateStage3 (st : Stage3State) (va : BitVec 64) (width : Nat) (acc : MemAccess) :
    TransResult :=
  match sv39RawWalk3 st va acc with
  | .ok pa       => pmpGate st va pa width acc
  | .pageFault   => .pageFault
  | .accessFault => .accessFault
  | .misaligned  => .misaligned

def bumpWalk (st : Stage3State) : Stage3State :=
  if st.privMode != PRIV_M && satpMode st.satp == SATP_MODE_SV39 then
    { st with mmuWalks := st.mmuWalks + 1 }
  else st

/-- The machine as loads and stores see it: the privilege is the effective one. -/
def Stage3State.dataView (st : Stage3State) : Stage3State :=
  { st with privMode := effectivePriv st.privMode st.mstatus }

/-- `bumpWalk` for a load or store. -/
def bumpDataWalk (st : Stage3State) : Stage3State :=
  if effectivePriv st.privMode st.mstatus != PRIV_M && satpMode st.satp == SATP_MODE_SV39 then
    { st with mmuWalks := st.mmuWalks + 1 }
  else st

/-- Synchronous trap to M-mode, as `PhysProofISA.Rv64.trapSecure`. It does not count in `minstret`. -/
def trap3 (st : Stage3State) (cause tval : BitVec 64) : Stage3State :=
  let st' :=
    { st with
        mepc := st.pc, mcause := cause, mtval := tval,
        aux := { st.aux with instretOff := st.aux.instretOff - 1#64 },
        privMode := PRIV_M, mstatus := mstatusTrap st.mstatus st.privMode, pc := st.mtvec &&& ~~~3#64 }
  if st.mtvec != 0#64 then st' else { st' with trapped := true }

/-- Build Stage-3 initial DRAM with M-mode ROM (`0x8000_0000`), Domain A code (`0x8000_2000`),
    and Domain B code (`0x8000_4000`). -/
def initStage3Mem (mRom domACode domBCode : List (BitVec 32)) : BitVec 64 → BitVec 8 :=
  fun addr =>
    match loadWordListByte MROM_BASE mRom addr with
    | some b => b
    | none =>
      match loadWordListByte DOMA_CODE_BASE domACode addr with
      | some b => b
      | none =>
        match loadWordListByte DOMB_CODE_BASE domBCode addr with
        | some b => b
        | none => 0#8

def mkStage3State (mRom domACode domBCode : List (BitVec 32)) : Stage3State :=
  { mem := initStage3Mem mRom domACode domBCode }

def loadBytePhys3 (st : Stage3State) (pa : BitVec 64) : Option (BitVec 8) :=
  if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
    some (if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8)
  else if inDram pa then
    some (st.mem pa)
  else none

def storeBytePhys3 (st : Stage3State) (pa : BitVec 64) (v : BitVec 8) : Option Stage3State :=
  if pa == UART0_BASE then
    some { st with uartTx := st.uartTx ++ [v] }
  else if UART0_BASE < pa && pa < UART0_BASE + 8#64 then
    some st
  else if inDram pa then
    some { st with mem := writeByte st.mem pa v }
  else none

/-- `mtval` after an access fault of a load or store of `width` bytes at `va` (see `accessFaultAddr`). If the first
    byte cannot be translated or PMP refuses it, or the access is aligned, the value is `va`. -/
def accessFaultAddr3 (st : Stage3State) (va : BitVec 64) (width : Nat) (acc : MemAccess) : BitVec 64 :=
  if va &&& BitVec.ofNat 64 (width - 1) == 0#64 then va
  else match translateStage3 st va 1 acc with
    | .ok pa => accessFaultAddr (pmpAllow8 st st.privMode · (accessToPmpMask acc)) va pa width
    | _ => va

theorem accessFaultAddr3_aligned (st : Stage3State) (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (h : va &&& BitVec.ofNat 64 (width - 1) = 0#64) : accessFaultAddr3 st va width acc = va := by
  simp only [accessFaultAddr3, h, beq_self_eq_true, ↓reduceIte]

theorem accessFaultAddr3_first (st : Stage3State) (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (h : ∀ pa, translateStage3 st va 1 acc ≠ .ok pa) : accessFaultAddr3 st va width acc = va := by
  unfold accessFaultAddr3
  split
  · rfl
  · split
    · rename_i pa hpa; exact absurd hpa (h pa)
    · rfl

def doLoad3 (st1 : Stage3State) (nextPc : BitVec 64) (rd : BitVec 5)
    (va : BitVec 64) (width : Nat) (signed : Bool) : Stage3State :=
  let stw := bumpDataWalk st1
  match translateStage3 stw.dataView va width .read with
  | .pageFault   => trap3 stw CAUSE_LOAD_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_LOAD_FAULT (accessFaultAddr3 stw.dataView va width .read)
  | .misaligned  => trap3 stw CAUSE_LOAD_MISALIGNED va
  | .ok pa =>
    match width with
    | 1 =>
      match loadBytePhys3 stw pa with
      | some b =>
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      | none => trap3 stw CAUSE_LOAD_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        let u := readU16 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        let u := readU32 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { writeReg3 stw rd (readU64 stw.mem pa) with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | _ => trap3 stw CAUSE_LOAD_FAULT va

def doStore3 (st1 : Stage3State) (nextPc : BitVec 64)
    (va : BitVec 64) (val : BitVec 64) (width : Nat) : Stage3State :=
  let stw := bumpDataWalk st1
  match translateStage3 stw.dataView va width .write with
  | .pageFault   => trap3 stw CAUSE_STORE_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_STORE_FAULT (accessFaultAddr3 stw.dataView va width .write)
  | .misaligned  => trap3 stw CAUSE_STORE_MISALIGNED va
  | .ok pa =>
    match width with
    | 1 =>
      match storeBytePhys3 stw pa (val.extractLsb' 0 8) with
      | some st2 => { st2 with pc := nextPc }
      | none     => trap3 stw CAUSE_STORE_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        { stw with mem := writeU16 stw.mem pa (val.extractLsb' 0 16), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        { stw with mem := writeU32 stw.mem pa (val.extractLsb' 0 32), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { stw with mem := writeU64 stw.mem pa val, pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | _ => trap3 stw CAUSE_STORE_FAULT va

/-- Execute one Stage-3 RV64IM hardware cycle (with live Sv39 + 8-entry PMP + RV64M/W). -/
def stepStage3 (st : Stage3State) : Stage3State :=
  if st.stopped then st
  else
    let stf := bumpWalk { st with mcycle := st.mcycle + 1 }
    match translateStage3 stf st.pc 4 .exec with
    | .pageFault   => trap3 stf CAUSE_FETCH_PAGE_FAULT st.pc
    | .accessFault => trap3 stf CAUSE_FETCH_FAULT st.pc
    | .misaligned  => trap3 stf CAUSE_FETCH_MISALIGNED st.pc
    | .ok pcPa =>
      if !inDramRange pcPa 4 then
        trap3 stf CAUSE_FETCH_FAULT st.pc
      else
        let word := readU32 stf.mem pcPa
        let nextPc := st.pc + 4#64
        match decodeStage3 word with
        | .fence => { stf with pc := nextPc }
        | .sfenceVma _ _ =>
          if sfenceIllegal stf.privMode stf.mstatus then
            trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
          else
            { stf with pc := nextPc }
        | .sret =>
          if sretIllegal stf.privMode stf.mstatus then
            trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
          else
            let spp : BitVec 2 := if stf.mstatus.getLsbD 8 then PRIV_S else PRIV_U
            { stf with privMode := spp, mstatus := mstatusSret stf.mstatus, pc := legalEpc stf.aux.sepc }
        | .mul rd rs1 rs2 =>
          let val := readReg3 stf rs1 * readReg3 stf rs2
          { writeReg3 stf rd val with pc := nextPc }
        | .mulhu rd rs1 rs2 =>
          let a : Nat := (readReg3 stf rs1).toNat
          let b : Nat := (readReg3 stf rs2).toNat
          let val := BitVec.ofNat 64 ((a * b) >>> 64)
          { writeReg3 stf rd val with pc := nextPc }
        | .divu rd rs1 rs2 =>
          let a := readReg3 stf rs1
          let b := readReg3 stf rs2
          let val := if b == 0#64 then 0xFFFFFFFFFFFFFFFF#64 else BitVec.ofNat 64 (a.toNat / b.toNat)
          { writeReg3 stf rd val with pc := nextPc }
        | .remu rd rs1 rs2 =>
          let a := readReg3 stf rs1
          let b := readReg3 stf rs2
          let val := if b == 0#64 then a else BitVec.ofNat 64 (a.toNat % b.toNat)
          { writeReg3 stf rd val with pc := nextPc }
        | .mulDiv op rd rs1 rs2 =>
          { writeReg3 stf rd (op.eval (readReg3 stf rs1) (readReg3 stf rs2)) with pc := nextPc }
        | .addiw rd rs1 imm12 =>
          let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
          let r32 : BitVec 32 := a32 + imm12.signExtend 32
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .slliw rd rs1 shamt =>
          let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
          let r32 : BitVec 32 := a32 <<< shamt.toNat
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .srliw rd rs1 shamt =>
          let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
          let r32 : BitVec 32 := a32 >>> shamt.toNat
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .sraiw rd rs1 shamt =>
          let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
          let r32 : BitVec 32 := BitVec.sshiftRight a32 shamt.toNat
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .addw rd rs1 rs2 =>
          let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 + (readReg3 stf rs2).extractLsb' 0 32
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .subw rd rs1 rs2 =>
          let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 - (readReg3 stf rs2).extractLsb' 0 32
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .sllw rd rs1 rs2 =>
          let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
          let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 <<< sh
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .srlw rd rs1 rs2 =>
          let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
          let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 >>> sh
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .sraw rd rs1 rs2 =>
          let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
          let r32 : BitVec 32 := BitVec.sshiftRight ((readReg3 stf rs1).extractLsb' 0 32) sh
          { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
        | .base insn =>
          match insn with
          | .lui rd imm20 =>
            { writeReg3 stf rd ((imm20 ++ 0#12).signExtend 64) with pc := nextPc }
          | .auipc rd imm20 =>
            { writeReg3 stf rd (st.pc + (imm20 ++ 0#12).signExtend 64) with pc := nextPc }
          | .jal rd off =>
            let target := st.pc + off.signExtend 64
            if jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
            else { writeReg3 stf rd nextPc with pc := target }
          | .jalr rd rs1 imm12 =>
            let target := (readReg3 stf rs1 + imm12.signExtend 64) &&& ~~~1#64
            if jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
            else { writeReg3 stf rd nextPc with pc := target }
          | .beq rs1 rs2 off =>
            let take := readReg3 stf rs1 == readReg3 stf rs2
            let target := st.pc + off.signExtend 64
            if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
            else { stf with pc := if take then target else nextPc }
          | .bne rs1 rs2 off =>
            let take := readReg3 stf rs1 != readReg3 stf rs2
            let target := st.pc + off.signExtend 64
            if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
            else { stf with pc := if take then target else nextPc }
          | .blt rs1 rs2 off =>
            let take := BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2)
            let target := st.pc + off.signExtend 64
            if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
            else { stf with pc := if take then target else nextPc }
          | .bge rs1 rs2 off =>
            let take := !BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2)
            let target := st.pc + off.signExtend 64
            if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
            else { stf with pc := if take then target else nextPc }
          | .bltu rs1 rs2 off =>
            let take := BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2)
            let target := st.pc + off.signExtend 64
            if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
            else { stf with pc := if take then target else nextPc }
          | .bgeu rs1 rs2 off =>
            let take := !BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2)
            let target := st.pc + off.signExtend 64
            if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
            else { stf with pc := if take then target else nextPc }
          | .lb  rd rs1 imm12 => doLoad3 stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 true
          | .lbu rd rs1 imm12 => doLoad3 stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 false
          | .lh  rd rs1 imm12 => doLoad3 stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 true
          | .lhu rd rs1 imm12 => doLoad3 stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 false
          | .lw  rd rs1 imm12 => doLoad3 stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 true
          | .lwu rd rs1 imm12 => doLoad3 stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 false
          | .ld  rd rs1 imm12 => doLoad3 stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 8 false
          | .sb rs1 rs2 imm12 => doStore3 stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 1
          | .sh rs1 rs2 imm12 => doStore3 stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 2
          | .sw rs1 rs2 imm12 => doStore3 stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 4
          | .sd rs1 rs2 imm12 => doStore3 stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 8
          | .addi rd rs1 imm12 =>
            { writeReg3 stf rd (readReg3 stf rs1 + imm12.signExtend 64) with pc := nextPc }
          | .slti rd rs1 imm12 =>
            let v : BitVec 64 := if BitVec.slt (readReg3 stf rs1) (imm12.signExtend 64) then 1#64 else 0#64
            { writeReg3 stf rd v with pc := nextPc }
          | .sltiu rd rs1 imm12 =>
            let v : BitVec 64 := if BitVec.ult (readReg3 stf rs1) (imm12.signExtend 64) then 1#64 else 0#64
            { writeReg3 stf rd v with pc := nextPc }
          | .xori rd rs1 imm12 =>
            { writeReg3 stf rd (readReg3 stf rs1 ^^^ imm12.signExtend 64) with pc := nextPc }
          | .ori rd rs1 imm12 =>
            { writeReg3 stf rd (readReg3 stf rs1 ||| imm12.signExtend 64) with pc := nextPc }
          | .andi rd rs1 imm12 =>
            { writeReg3 stf rd (readReg3 stf rs1 &&& imm12.signExtend 64) with pc := nextPc }
          | .slli rd rs1 shamt =>
            { writeReg3 stf rd (readReg3 stf rs1 <<< shamt.toNat) with pc := nextPc }
          | .srli rd rs1 shamt =>
            { writeReg3 stf rd (readReg3 stf rs1 >>> shamt.toNat) with pc := nextPc }
          | .srai rd rs1 shamt =>
            { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) shamt.toNat) with pc := nextPc }
          | .add rd rs1 rs2 =>
            { writeReg3 stf rd (readReg3 stf rs1 + readReg3 stf rs2) with pc := nextPc }
          | .sub rd rs1 rs2 =>
            { writeReg3 stf rd (readReg3 stf rs1 - readReg3 stf rs2) with pc := nextPc }
          | .sll rd rs1 rs2 =>
            let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
            { writeReg3 stf rd (readReg3 stf rs1 <<< sh) with pc := nextPc }
          | .slt rd rs1 rs2 =>
            let v : BitVec 64 := if BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2) then 1#64 else 0#64
            { writeReg3 stf rd v with pc := nextPc }
          | .sltu rd rs1 rs2 =>
            let v : BitVec 64 := if BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2) then 1#64 else 0#64
            { writeReg3 stf rd v with pc := nextPc }
          | .xor rd rs1 rs2 =>
            { writeReg3 stf rd (readReg3 stf rs1 ^^^ readReg3 stf rs2) with pc := nextPc }
          | .srl rd rs1 rs2 =>
            let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
            { writeReg3 stf rd (readReg3 stf rs1 >>> sh) with pc := nextPc }
          | .sra rd rs1 rs2 =>
            let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
            { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) sh) with pc := nextPc }
          | .or rd rs1 rs2 =>
            { writeReg3 stf rd (readReg3 stf rs1 ||| readReg3 stf rs2) with pc := nextPc }
          | .and rd rs1 rs2 =>
            { writeReg3 stf rd (readReg3 stf rs1 &&& readReg3 stf rs2) with pc := nextPc }
          | .csrrw rd rs1 csr =>
            if stf.privMode < csrPriv stf.mstatus csr || csrReadOnly csr || !csrExists csr then
              trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
            else
              let old := readCsr3 stf csr
              let nw  := readReg3 stf rs1
              { writeCsr3 (writeReg3 stf rd old) csr nw with pc := nextPc }
          | .csrrs rd rs1 csr =>
            if stf.privMode < csrPriv stf.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
              trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
            else
              let old  := readCsr3 stf csr
              let mask := readReg3 stf rs1
              let st2  := writeReg3 stf rd old
              let st3  := if rs1 != 0#5 then writeCsr3 st2 csr (old ||| mask) else st2
              { st3 with pc := nextPc }
          | .csrrc rd rs1 csr =>
            if stf.privMode < csrPriv stf.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
              trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
            else
              let old  := readCsr3 stf csr
              let mask := readReg3 stf rs1
              let st2  := writeReg3 stf rd old
              let st3  := if rs1 != 0#5 then writeCsr3 st2 csr (old &&& ~~~mask) else st2
              { st3 with pc := nextPc }
          | .csrrwi rd zimm csr =>
            if stf.privMode < csrPriv stf.mstatus csr || csrReadOnly csr || !csrExists csr then
              trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
            else
              let old := readCsr3 stf csr
              { writeCsr3 (writeReg3 stf rd old) csr (zimm.zeroExtend 64) with pc := nextPc }
          | .csrrsi rd zimm csr =>
            if stf.privMode < csrPriv stf.mstatus csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr then
              trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
            else
              let old := readCsr3 stf csr
              let st2 := writeReg3 stf rd old
              let st3 := if zimm != 0#5 then writeCsr3 st2 csr (old ||| zimm.zeroExtend 64) else st2
              { st3 with pc := nextPc }
          | .csrrci rd zimm csr =>
            if stf.privMode < csrPriv stf.mstatus csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr then
              trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
            else
              let old := readCsr3 stf csr
              let st2 := writeReg3 stf rd old
              let st3 := if zimm != 0#5 then writeCsr3 st2 csr (old &&& ~~~(zimm.zeroExtend 64)) else st2
              { st3 with pc := nextPc }
          | .ecall =>
            let cause :=
              if stf.privMode == PRIV_U then CAUSE_ECALL_U
              else if stf.privMode == PRIV_S then CAUSE_ECALL_S
              else CAUSE_ECALL_M
            trap3 stf cause 0#64
          | .ebreak =>
            trap3 stf CAUSE_BREAKPOINT 0#64
          | .wfi =>
            if wfiIllegal stf.privMode stf.mstatus then
              trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
            else
              { stf with halted := true, pc := nextPc }
          | .mret =>
            if stf.privMode != PRIV_M then
              trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
            else
              let mpp : BitVec 2 := stf.mstatus.extractLsb' 11 2
              { stf with privMode := mpp, mstatus := mstatusMret stf.mstatus, pc := legalEpc stf.mepc }
          | .illegal _ =>
            trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)

def runStage3 : Nat → Stage3State → Stage3State
  | 0, st => st
  | n + 1, st => runStage3 n (stepStage3 st)

/-! ### The program counter stays a multiple of 4 -/

private theorem bumpWalk_pc (st : Stage3State) : (bumpWalk st).pc = st.pc := by
  unfold bumpWalk; split <;> rfl

private theorem bumpDataWalk_pc (st : Stage3State) : (bumpDataWalk st).pc = st.pc := by
  unfold bumpDataWalk; split <;> rfl

private theorem trap3_pc_aligned (st : Stage3State) (cause tval : BitVec 64) :
    jumpMisaligned (trap3 st cause tval).pc = false := by
  unfold trap3
  split <;> exact jumpMisaligned_mask _

private theorem doLoad3_pc_aligned (st : Stage3State) (nextPc va : BitVec 64) (rd : BitVec 5)
    (width : Nat) (signed : Bool) (hn : jumpMisaligned nextPc = false) :
    jumpMisaligned (doLoad3 st nextPc rd va width signed).pc = false := by
  unfold doLoad3
  dsimp only
  repeat' split
  all_goals first | exact hn | exact trap3_pc_aligned _ _ _

private theorem doStore3_pc_aligned (st : Stage3State) (nextPc va val : BitVec 64) (width : Nat)
    (hn : jumpMisaligned nextPc = false) : jumpMisaligned (doStore3 st nextPc va val width).pc = false := by
  unfold doStore3
  dsimp only
  repeat' split
  all_goals first | exact hn | exact trap3_pc_aligned _ _ _

/-- If the program counter is a multiple of 4, it still is after one step: jumps and taken branches to
    other addresses trap, and traps, `mret` and `sret` mask their target. The machine starts at an aligned
    address, so every program counter it reaches is a multiple of 4. -/
theorem stepStage3_pc_aligned (st : Stage3State) (h : jumpMisaligned st.pc = false) :
    jumpMisaligned (stepStage3 st).pc = false := by
  have hn := jumpMisaligned_next h
  unfold stepStage3
  dsimp only
  split
  · exact h
  · split
    · exact trap3_pc_aligned _ _ _
    · exact trap3_pc_aligned _ _ _
    · exact trap3_pc_aligned _ _ _
    · split
      · exact trap3_pc_aligned _ _ _
      · generalize decodeStage3 _ = ins
        cases ins with
        | sfenceVma _ _ =>
          dsimp only
          split
          · exact trap3_pc_aligned _ _ _
          · exact hn
        | sret =>
          dsimp only
          split
          · exact trap3_pc_aligned _ _ _
          · exact jumpMisaligned_mask _
        | base insn =>
          cases insn with
          | jal _ _ | jalr _ _ _ =>
            dsimp only
            split
            · exact trap3_pc_aligned _ _ _
            · next hj => exact Bool.eq_false_iff.mpr hj
          | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
            dsimp only
            split
            · exact trap3_pc_aligned _ _ _
            · next hj =>
              dsimp only
              split
              · next ht => rw [ht, Bool.true_and] at hj; exact Bool.eq_false_iff.mpr hj
              · exact hn
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
            exact doLoad3_pc_aligned _ _ _ _ _ _ hn
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => exact doStore3_pc_aligned _ _ _ _ _ hn
          | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ | wfi =>
            dsimp only
            split
            · exact trap3_pc_aligned _ _ _
            · exact hn
          | ecall | ebreak | illegal _ => exact trap3_pc_aligned _ _ _
          | mret =>
            dsimp only
            split
            · exact trap3_pc_aligned _ _ _
            · exact jumpMisaligned_mask (bumpWalk { st with mcycle := st.mcycle + 1 }).mepc
          | _ => exact hn
        | _ => exact hn

/-- The program counter is a multiple of 4 after any number of steps. -/
theorem runStage3_pc_aligned (n : Nat) (st : Stage3State) (h : jumpMisaligned st.pc = false) :
    jumpMisaligned (runStage3 n st).pc = false := by
  induction n generalizing st with
  | zero => exact h
  | succ n ih => exact ih _ (stepStage3_pc_aligned st h)

/-! ### Kernel-Verified Stage-3 PMP Invariants (Zero `sorryAx`, Zero `ofReduceBool`) -/

/-- Backward compatibility: when `pmpcfg0` upper bytes `4..7` are `0` (OFF), `pmpAllow8Raw`
    reduces identically to 4-entry `pmpAllowRaw`. -/
theorem pmpAllow8_eq_pmpAllowRaw_when_hi_off (priv : BitVec 2)
    (pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 paddr : BitVec 64) (accessMask : BitVec 8)
    (h4 : pmpcfg0.extractLsb' 32 8 = 0#8)
    (h5 : pmpcfg0.extractLsb' 40 8 = 0#8)
    (h6 : pmpcfg0.extractLsb' 48 8 = 0#8)
    (h7 : pmpcfg0.extractLsb' 56 8 = 0#8) :
    pmpAllow8Raw priv pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 paddr accessMask =
      pmpAllowRaw priv pmpcfg0 a0 a1 a2 a3 paddr accessMask := by
  unfold pmpAllow8Raw pmpAllowRaw
  rw [h4, h5, h6, h7]; rfl

/-- Pure kernel-checked bit-vector identity: clearing low `k` bits equals `(x.toNat / 2^k) * 2^k`. -/
private theorem bv64_and_not_mask_toNat (x : BitVec 64) (k : Nat) (_hk : k ≤ 64) :
    (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat = (x.toNat / 2 ^ k) * 2 ^ k := by
  have hEq : (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))) = (x >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
               BitVec.getLsbD_ushiftRight, hi]
    by_cases hlt : i < k
    · have hbit : (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hlt
      have hge : ¬ (k ≤ i) := by omega
      simp [hbit, hge]
    · have hge : k ≤ i := by omega
      have hbit : (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        exact Nat.testBit_lt_two_pow (by omega)
      simp [hbit, hge]
  rw [hEq]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
             Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hmul : x.toNat / 2 ^ k * 2 ^ k ≤ x.toNat := Nat.div_mul_le_self x.toNat (2 ^ k)
  rw [Nat.mod_eq_of_lt (by omega)]

theorem stage3_napot4_iff (a : BitVec 64) :
    napotMatch STAGE3_PMPADDR4 a = inDomBCode a := by
  exact Bits.masked_page_iff 12 52 0x80004000 0x80004FFF a 0x800047FC#64 0xFFFFFFFFFFFFF000#64 rfl rfl rfl rfl

theorem stage3_napot5_iff (a : BitVec 64) :
    napotMatch STAGE3_PMPADDR5 a = inDomBData a := by
  exact Bits.masked_page_iff 12 52 0x80005000 0x80005FFF a 0x800057FC#64 0xFFFFFFFFFFFFF000#64 rfl rfl rfl rfl

theorem stage3_napot6_iff (a : BitVec 64) :
    napotMatch STAGE3_PMPADDR6 a = inStage3Pt a := by
  exact Bits.masked_page_iff 15 49 0x80008000 0x8000FFFF a 0x8000BFFC#64 0xFFFFFFFFFFFF8000#64 rfl rfl rfl rfl

/-- Stage-3 Hardware Defense-in-Depth: under `stage3PmpActive`, NO non-M-mode access (`PRIV_S` or
    `PRIV_U`) can EVER read, write, or execute any byte of M-mode ROM (`0x8000_0000..0x8000_0FFF`)
    or Secret Vault (`0x8000_1000..0x8000_1FFF`), regardless of Sv39 page tables. -/
theorem stage3_pmp_denies_rom_and_vault (st : Stage3State) (priv : BitVec 2)
    (hPmp : stage3PmpActive st) (hNotM : priv ≠ PRIV_M) (a : BitVec 64) (acc : BitVec 8)
    (hAcc : acc = PMP_R ∨ acc = PMP_W ∨ acc = PMP_X)
    (hProt : inMModeRom a = true ∨ inVault a = true) :
    pmpAllow8 st priv a acc = false := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8 pmpAllow8Raw
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  dsimp only
  have hPrivNe : (priv == PRIV_M) = false := beq_false_of_ne hNotM
  have h0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = inMModeRom a := by
    change napotMatch STAGE1_PMPADDR0 a = inMModeRom a
    exact stage1_napot0_iff a
  have h1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = inVault a := by
    change napotMatch STAGE1_PMPADDR1 a = inVault a
    exact stage1_napot1_iff a
  rw [h0, h1]
  rcases hProt with hRom | hVault
  · rw [hRom]; simp only [ite_true]
    unfold pmpCheckCfg; rw [hPrivNe]
    rcases hAcc with rfl | rfl | rfl <;> decide
  · by_cases hRom : inMModeRom a = true
    · rw [hRom]; simp only [ite_true]
      unfold pmpCheckCfg; rw [hPrivNe]
      rcases hAcc with rfl | rfl | rfl <;> decide
    · have hRomF : inMModeRom a = false := Bool.eq_false_iff.mpr hRom
      rw [hRomF, hVault]; simp only [Bool.false_eq_true, ite_false, ite_true]
      unfold pmpCheckCfg; rw [hPrivNe]
      rcases hAcc with rfl | rfl | rfl <;> decide

/-- Stage-3 Hardware Page-Table Immutability: under `stage3PmpActive`, NO privilege mode
    (not even M-mode, because `pmp6` has `L = 1` and `W = 0`!) can EVER write to or execute
    any byte in the 32 KB Sv39 Page-Table Arena (`0x8000_8000..0x8000_FFFF`). -/
theorem stage3_pt_arena_locked_read_only (st : Stage3State) (priv : BitVec 2)
    (hPmp : stage3PmpActive st) (a : BitVec 64) (hPt : inStage3Pt a = true)
    (acc : BitVec 8) (hAcc : acc = PMP_W ∨ acc = PMP_X) :
    pmpAllow8 st priv a acc = false := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8 pmpAllow8Raw
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  dsimp only
  have hPtNat : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFFF := by
    unfold inStage3Pt at hPt
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hPt
    omega
  have hm0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = false := by
    change napotMatch STAGE1_PMPADDR0 a = false
    rw [stage1_napot0_iff]; unfold inMModeRom
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = false := by
    change napotMatch STAGE1_PMPADDR1 a = false
    rw [stage1_napot1_iff]; unfold inVault
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm2 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 16 8) STAGE3_PMPADDR1 STAGE3_PMPADDR2 a = false := by
    change napotMatch STAGE1_PMPADDR2 a = false
    rw [stage1_napot2_iff]; unfold inUCode
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm3 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 24 8) STAGE3_PMPADDR2 STAGE3_PMPADDR3 a = false := by
    change napotMatch STAGE1_PMPADDR3 a = false
    rw [stage1_napot3_iff]; unfold inUData
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm4 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 32 8) STAGE3_PMPADDR3 STAGE3_PMPADDR4 a = false := by
    change napotMatch STAGE3_PMPADDR4 a = false
    rw [stage3_napot4_iff]; unfold inDomBCode
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm5 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 40 8) STAGE3_PMPADDR4 STAGE3_PMPADDR5 a = false := by
    change napotMatch STAGE3_PMPADDR5 a = false
    rw [stage3_napot5_iff]; unfold inDomBData
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm6 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 48 8) STAGE3_PMPADDR5 STAGE3_PMPADDR6 a = true := by
    change napotMatch STAGE3_PMPADDR6 a = true
    rw [stage3_napot6_iff]; exact hPt
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  unfold pmpCheckCfg
  have hLock : (((STAGE3_PMPCFG0.extractLsb' 48 8) &&& PMP_L) == 0#8) = false := by decide
  rw [hLock, Bool.and_false]
  rcases hAcc with rfl | rfl <;> decide

/-- The locked Stage-3 PMP uses NAPOT entries only. -/
theorem stage3Pmp_napotOnly (st : Stage3State) (hPmp : stage3PmpActive st) :
    PmpNapotOnly st.pmpcfg0 := by
  rw [hPmp.1]; unfold PmpNapotOnly; decide

/-- An aligned 8-byte access whose halves are decided by different PMP entries is refused in every
    privilege mode, whatever the entries allow. -/
theorem pmpAllow8Range_split_dword (st : Stage3State) (priv : BitVec 2) (base : BitVec 64)
    (mask : BitVec 8) (h : pmpSplitsDword8 st base = true) :
    pmpAllow8Range st priv base 8 mask = false := by
  simp only [pmpAllow8Range, h, Bool.not_true, Bool.and_false]

/-- Concrete case: entry 0 is a 4-byte region at the start of the 4 KiB region of entry 1, both
    readable. Every byte is readable on its own, and so are the 4-byte halves, but the aligned
    8-byte load is refused. -/
theorem pmp_split_dword_access_fault :
    let st : Stage3State :=
      { mem := fun _ => 0#8, privMode := PRIV_U, pmpcfg0 := 0x9991#64,
        pmpaddr0 := 0x20000C00#64, pmpaddr1 := 0x20000DFF#64 }
    translateStage3 st 0x80003000#64 8 .read = .accessFault ∧
    translateStage3 st 0x80003000#64 4 .read = .ok 0x80003000#64 ∧
    translateStage3 st 0x80003004#64 4 .read = .ok 0x80003004#64 ∧
    translateStage3 st 0x80003008#64 8 .read = .ok 0x80003008#64 := by
  decide

/-- Every successful `translateStage3` result satisfies `pmpAllow8Range` for the resulting `pa`. -/
theorem translateStage3_ok_implies_pmp (st : Stage3State) (va pa : BitVec 64) (width : Nat)
    (acc : MemAccess) (hOk : translateStage3 st va width acc = .ok pa) :
    pmpAllow8Range st st.privMode pa width (accessToPmpMask acc) = true := by
  unfold translateStage3 at hOk
  cases hw : sv39RawWalk3 st va acc
  · rw [hw] at hOk
    rcases pmpGate_eq_ok_implies _ _ _ _ _ _ hOk with ⟨rfl, hp, _⟩
    exact hp
  all_goals rw [hw] at hOk; cases hOk

private theorem ite_proj {α : Type} (f : Stage3State → α) {c : Prop} [Decidable c]
    {a b : Stage3State} {x : α} (ha : c → f a = x) (hb : ¬c → f b = x) :
    f (if c then a else b) = x := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- No CSR write changes `pmpaddr_i` while entry `i` is locked or entry `i + 1` is a locked TOR entry.
    So both bounds of a locked TOR region stay fixed. -/
theorem writeCsr3_pmpaddr_locked (st : Stage3State) (csr : BitVec 12) (v : BitVec 64) :
    (pmpAddrLocked8 st.pmpcfg0 ⟨0, by decide⟩ = true → (writeCsr3 st csr v).pmpaddr0 = st.pmpaddr0) ∧
    (pmpAddrLocked8 st.pmpcfg0 ⟨1, by decide⟩ = true → (writeCsr3 st csr v).pmpaddr1 = st.pmpaddr1) ∧
    (pmpAddrLocked8 st.pmpcfg0 ⟨2, by decide⟩ = true → (writeCsr3 st csr v).pmpaddr2 = st.pmpaddr2) ∧
    (pmpAddrLocked8 st.pmpcfg0 ⟨3, by decide⟩ = true → (writeCsr3 st csr v).pmpaddr3 = st.pmpaddr3) ∧
    (pmpAddrLocked8 st.pmpcfg0 ⟨4, by decide⟩ = true → (writeCsr3 st csr v).pmpaddr4 = st.pmpaddr4) ∧
    (pmpAddrLocked8 st.pmpcfg0 ⟨5, by decide⟩ = true → (writeCsr3 st csr v).pmpaddr5 = st.pmpaddr5) ∧
    (pmpAddrLocked8 st.pmpcfg0 ⟨6, by decide⟩ = true → (writeCsr3 st csr v).pmpaddr6 = st.pmpaddr6) ∧
    (pmpAddrLocked8 st.pmpcfg0 ⟨7, by decide⟩ = true → (writeCsr3 st csr v).pmpaddr7 = st.pmpaddr7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> unfold writeCsr3 <;> dsimp only
  · refine ite_proj (·.pmpaddr0) ?_ ?_
    repeat' first
      | exact fun hn => absurd h hn
      | (intro _; refine ite_proj (·.pmpaddr0) ?_ ?_)
      | exact fun _ => rfl
  · refine ite_proj (·.pmpaddr1) ?_ ?_
    repeat' first
      | exact fun hn => absurd h hn
      | (intro _; refine ite_proj (·.pmpaddr1) ?_ ?_)
      | exact fun _ => rfl
  · refine ite_proj (·.pmpaddr2) ?_ ?_
    repeat' first
      | exact fun hn => absurd h hn
      | (intro _; refine ite_proj (·.pmpaddr2) ?_ ?_)
      | exact fun _ => rfl
  · refine ite_proj (·.pmpaddr3) ?_ ?_
    repeat' first
      | exact fun hn => absurd h hn
      | (intro _; refine ite_proj (·.pmpaddr3) ?_ ?_)
      | exact fun _ => rfl
  · refine ite_proj (·.pmpaddr4) ?_ ?_
    repeat' first
      | exact fun hn => absurd h hn
      | (intro _; refine ite_proj (·.pmpaddr4) ?_ ?_)
      | exact fun _ => rfl
  · refine ite_proj (·.pmpaddr5) ?_ ?_
    repeat' first
      | exact fun hn => absurd h hn
      | (intro _; refine ite_proj (·.pmpaddr5) ?_ ?_)
      | exact fun _ => rfl
  · refine ite_proj (·.pmpaddr6) ?_ ?_
    repeat' first
      | exact fun hn => absurd h hn
      | (intro _; refine ite_proj (·.pmpaddr6) ?_ ?_)
      | exact fun _ => rfl
  · refine ite_proj (·.pmpaddr7) ?_ ?_
    repeat' first
      | exact fun hn => absurd h hn
      | (intro _; refine ite_proj (·.pmpaddr7) ?_ ?_)
      | exact fun _ => rfl

/-- A locked TOR entry `i + 1` locks `pmpaddr_i`. Shown for entry 1: `pmpaddr0` is its lower bound. -/
example (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (h : st.pmpcfg0.extractLsb' 8 8 = 0x8F#8) : (writeCsr3 st csr v).pmpaddr0 = st.pmpaddr0 := by
  refine (writeCsr3_pmpaddr_locked st csr v).1 ?_
  unfold pmpAddrLocked8
  rw [show 8 * ((⟨0, by decide⟩ : Fin 8).val + 1) = 8 from rfl, h, Bool.or_eq_true]
  exact Or.inr (by decide)

/-- `misa` reports RV64 (`MXL = 2`) with exactly the letters I, M, S and U. -/
theorem readCsr3_misa (st : Stage3State) :
    readCsr3 st CSR_MISA = 2#2 ++ 0#36 ++ (1#26 <<< 8 ||| 1#26 <<< 12 ||| 1#26 <<< 18 ||| 1#26 <<< 20) := by
  change MISA_VALUE = _
  decide

/-- `ebreak` raises a breakpoint exception (cause 3) in every privilege mode. -/
theorem stepStage3_ebreak (st : Stage3State) (pcPa : BitVec 64)
    (hRun : st.stopped = false)
    (hTr : translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec = .ok pcPa)
    (hDram : inDramRange pcPa 4 = true)
    (hWord : readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pcPa = encEbreak) :
    stepStage3 st =
      trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_BREAKPOINT 0#64 := by
  have hDec : decodeStage3 encEbreak = .base .ebreak := by decide
  unfold stepStage3
  simp only [hRun, Bool.false_eq_true, ↓reduceIte, hTr, hDram, Bool.not_true, hWord, hDec]

/-- A successful access under active Sv39 translation stays inside one 4 KiB page. -/
theorem translateStage3_ok_no_page_cross (st : Stage3State) (va pa : BitVec 64) (width : Nat)
    (acc : MemAccess) (hNotM : st.privMode ≠ PRIV_M) (hSv39 : satpMode st.satp = SATP_MODE_SV39)
    (hOk : translateStage3 st va width acc = .ok pa) :
    va.toNat % 4096 + width ≤ 4096 := by
  unfold translateStage3 at hOk
  cases hw : sv39RawWalk3 st va acc
  · rw [hw] at hOk
    have hx := (pmpGate_eq_ok_implies _ _ _ _ _ _ hOk).2.2
    have hPriv : (st.privMode != PRIV_M) = true := by rw [bne_iff_ne]; exact hNotM
    simp only [crossesPageSv39, hPriv, hSv39, beq_self_eq_true, Bool.true_and,
               decide_eq_false_iff_not] at hx
    omega
  all_goals rw [hw] at hOk; cases hOk

private theorem bv64_page_offset_or (p v : BitVec 64) (n : Nat) (hn : n ≤ 64) :
    ((p &&& ~~~(BitVec.ofNat 64 (2 ^ n - 1))) ||| (v &&& BitVec.ofNat 64 (2 ^ n - 1))).toNat =
      2 ^ n * (p.toNat / 2 ^ n) + v.toNat % 2 ^ n := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have hle : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hn
  rw [BitVec.toNat_or, bv64_and_not_mask_toNat p n hn, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_comm (p.toNat / 2 ^ n), Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ hpos)]

/-- Within one page, the raw Sv39 walk maps the `k`-th byte after `va` to the `k`-th byte after the
    physical address of `va`. -/
private theorem sv39RawWalk3_add (st : Stage3State) (va pa : BitVec 64) (acc : MemAccess) (k : Nat)
    (hk : st.privMode ≠ PRIV_M → satpMode st.satp = SATP_MODE_SV39 → va.toNat % 4096 + k < 4096)
    (hOk : sv39RawWalk3 st va acc = .ok pa) :
    sv39RawWalk3 st (va + BitVec.ofNat 64 k) acc = .ok (pa + BitVec.ofNat 64 k) := by
  by_cases hBare : (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = true
  · unfold sv39RawWalk3 at hOk ⊢
    rw [ite_eq_left hBare] at hOk ⊢
    cases hOk; rfl
  · by_cases hMode : (satpMode st.satp != SATP_MODE_SV39) = true
    · unfold sv39RawWalk3 at hOk
      rw [ite_eq_right hBare, ite_eq_left hMode] at hOk; cases hOk
    · have hNotM : st.privMode ≠ PRIV_M := by
        intro h; apply hBare; rw [h]; rfl
      have hSv : satpMode st.satp = SATP_MODE_SV39 := by
        rw [bne_iff_ne] at hMode; exact Classical.not_not.mp hMode
      have hIn := hk hNotM hSv
      have hLt := va.isLt
      have hNat : (va + BitVec.ofNat 64 k).toNat = va.toNat + k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hHigh : ∀ s w, 12 ≤ s →
          (va + BitVec.ofNat 64 k).extractLsb' s w = va.extractLsb' s w := by
        intro s w hs
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, hNat, Nat.shiftRight_eq_div_pow,
            Nat.shiftRight_eq_div_pow, show 2 ^ s = 2 ^ 12 * 2 ^ (s - 12) by
              rw [← Nat.pow_add]; congr 1; omega,
            ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            show (va.toNat + k) / 2 ^ 12 = va.toNat / 2 ^ 12 by omega]
      have hBit : (va + BitVec.ofNat 64 k).getLsbD 38 = va.getLsbD 38 := by
        have h := congrArg (fun x : BitVec 1 => x.getLsbD 0) (hHigh 38 1 (by omega))
        simpa only [BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
                    Nat.add_zero] using h
      have hCan : isCanonicalSv39 (va + BitVec.ofNat 64 k) = isCanonicalSv39 va := by
        unfold isCanonicalSv39; rw [hBit, hHigh 39 25 (by omega)]
      have hOff : ∀ p : BitVec 64, ∀ n, n = 12 ∨ n = 21 ∨ n = 30 →
          ((p &&& ~~~(BitVec.ofNat 64 (2 ^ n - 1))) |||
            ((va + BitVec.ofNat 64 k) &&& BitVec.ofNat 64 (2 ^ n - 1))) =
          ((p &&& ~~~(BitVec.ofNat 64 (2 ^ n - 1))) ||| (va &&& BitVec.ofNat 64 (2 ^ n - 1))) +
            BitVec.ofNat 64 k := by
        intro p n hn
        have hp := p.isLt
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_page_offset_or p _ n (by omega), bv64_page_offset_or p va n (by omega),
            hNat, BitVec.toNat_ofNat]
        rcases hn with rfl | rfl | rfl <;> omega
      have h30 := fun p => hOff p 30 (Or.inr (Or.inr rfl))
      have h21 := fun p => hOff p 21 (Or.inr (Or.inl rfl))
      have h12 := fun p => hOff p 12 (Or.inl rfl)
      change ∀ p : BitVec 64, ((p &&& ~~~0x3FFFFFFF#64) ||| ((va + BitVec.ofNat 64 k) &&& 0x3FFFFFFF#64)) =
        ((p &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64)) + BitVec.ofNat 64 k at h30
      change ∀ p : BitVec 64, ((p &&& ~~~0x1FFFFF#64) ||| ((va + BitVec.ofNat 64 k) &&& 0x1FFFFF#64)) =
        ((p &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64)) + BitVec.ofNat 64 k at h21
      change ∀ p : BitVec 64, ((p &&& ~~~0xFFF#64) ||| ((va + BitVec.ofNat 64 k) &&& 0xFFF#64)) =
        ((p &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)) + BitVec.ofNat 64 k at h12
      unfold sv39RawWalk3 at hOk ⊢
      rw [ite_eq_right hBare, ite_eq_right hMode] at hOk ⊢
      rw [hCan]
      simp only [hHigh 30 9 (by omega), hHigh 21 9 (by omega), hHigh 12 9 (by omega), h30, h21, h12]
      revert hOk
      have hIte : ∀ (c : Prop) [Decidable c] (x y x' y' : TransResult),
          (x = .ok pa → x' = .ok (pa + BitVec.ofNat 64 k)) →
          (y = .ok pa → y' = .ok (pa + BitVec.ofNat 64 k)) →
          (if c then x else y) = .ok pa → (if c then x' else y') = .ok (pa + BitVec.ofNat 64 k) := by
        intro c _ x y x' y' h1 h2 h
        by_cases hc : c <;> simp only [hc, ↓reduceIte] at h ⊢
        · exact h1 h
        · exact h2 h
      repeat' apply hIte
      all_goals (intro h; cases h <;> rfl)

/-- A successful access reads or writes exactly the bytes that one-byte accesses at the same virtual
    addresses would: each byte of it is separately mapped, with the same permission, to the physical
    byte the access uses. Before `crossesPageSv39` this was false for an access that crosses a page. -/
theorem translateStage3_ok_bytewise (st : Stage3State) (va pa : BitVec 64) (width : Nat)
    (acc : MemAccess) (hOk : translateStage3 st va width acc = .ok pa)
    (hW : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (k : Nat) (hk : k < width) :
    translateStage3 st (va + BitVec.ofNat 64 k) 1 acc = .ok (pa + BitVec.ofNat 64 k) := by
  have hPmp := translateStage3_ok_implies_pmp st va pa width acc hOk
  have hRaw : sv39RawWalk3 st va acc = .ok pa := by
    unfold translateStage3 at hOk
    cases hw : sv39RawWalk3 st va acc
    · rw [hw] at hOk
      rw [(pmpGate_eq_ok_implies _ _ _ _ _ _ hOk).1]
    all_goals rw [hw] at hOk; cases hOk
  have hByte : pmpAllow8 st st.privMode (pa + BitVec.ofNat 64 k) (accessToPmpMask acc) = true := by
    have h0 : pa + BitVec.ofNat 64 0 = pa := BitVec.add_zero pa
    rcases hW with rfl | rfl | rfl | rfl <;>
      simp only [pmpAllow8Range, Bool.and_eq_true] at hPmp
    · obtain rfl : k = 0 := by omega
      rw [h0]; exact hPmp
    · match k, hk with
      | 0, _ => rw [h0]; exact hPmp.1
      | 1, _ => exact hPmp.2
    · match k, hk with
      | 0, _ => rw [h0]; exact hPmp.1.1.1
      | 1, _ => exact hPmp.1.1.2
      | 2, _ => exact hPmp.1.2
      | 3, _ => exact hPmp.2
    · match k, hk with
      | 0, _ => rw [h0]; exact hPmp.1.1.1.1.1.1.1.1
      | 1, _ => exact hPmp.1.1.1.1.1.1.1.2
      | 2, _ => exact hPmp.1.1.1.1.1.1.2
      | 3, _ => exact hPmp.1.1.1.1.1.2
      | 4, _ => exact hPmp.1.1.1.1.2
      | 5, _ => exact hPmp.1.1.1.2
      | 6, _ => exact hPmp.1.1.2
      | 7, _ => exact hPmp.1.2
  have hIn : st.privMode ≠ PRIV_M → satpMode st.satp = SATP_MODE_SV39 → va.toNat % 4096 + k < 4096 := by
    intro h1 h2
    have := translateStage3_ok_no_page_cross st va pa width acc h1 h2 hOk
    omega
  have hNoX : crossesPageSv39 st (va + BitVec.ofNat 64 k) 1 = false := by
    unfold crossesPageSv39
    rw [decide_eq_false (by omega), Bool.and_false]
  unfold translateStage3
  rw [sv39RawWalk3_add st va pa acc k hIn hRaw]
  simp only [pmpGate, pmpAllow8Range, hByte, hNoX, ↓reduceIte, Bool.false_eq_true]

/-- Stage-3 Defense-in-Depth Translation Theorem: under `stage3PmpActive`, `translateStage3`
    NEVER translates ANY virtual address in S-mode or U-mode to any physical byte inside
    M-mode ROM or Secret Vault — regardless of `satp` or adversarial Sv39 page tables! -/
theorem translateStage3_denies_rom_and_vault (st : Stage3State)
    (hPmp : stage3PmpActive st) (hNotM : st.privMode ≠ PRIV_M)
    (va pa : BitVec 64) (width : Nat) (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (acc : MemAccess)
    (hProt : inMModeRom pa = true ∨ inVault pa = true) :
    translateStage3 st va width acc ≠ .ok pa := by
  intro hOk
  have hAllow := translateStage3_ok_implies_pmp st va pa width acc hOk
  have hDenyByte : pmpAllow8 st st.privMode pa (accessToPmpMask acc) = false := by
    apply stage3_pmp_denies_rom_and_vault st st.privMode hPmp hNotM pa (accessToPmpMask acc)
    · cases acc <;> simp [accessToPmpMask]
    · exact hProt
  rcases hWidth with rfl | rfl | rfl | rfl <;>
    simp [pmpAllow8Range, hDenyByte] at hAllow

/-- Stage-3 Hardware Page-Table Arena Read Permission: under `stage3PmpActive`, any byte inside
    the 32 KB Sv39 Page-Table Arena (`0x8000_8000..0x8000_FFFF`, `pmp6 = 0x99`) is readable (`PMP_R`)
    by every privilege mode (including the hardware S-mode PTW). -/
theorem stage3_pt_arena_read_ok (st : Stage3State) (priv : BitVec 2)
    (hPmp : stage3PmpActive st) (a : BitVec 64) (hPt : inStage3Pt a = true) :
    pmpAllow8 st priv a PMP_R = true := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8 pmpAllow8Raw
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  dsimp only
  have hPtNat : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFFF := by
    unfold inStage3Pt at hPt
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hPt
    omega
  have hm0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = false := by
    change napotMatch STAGE1_PMPADDR0 a = false
    rw [stage1_napot0_iff]; unfold inMModeRom
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = false := by
    change napotMatch STAGE1_PMPADDR1 a = false
    rw [stage1_napot1_iff]; unfold inVault
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm2 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 16 8) STAGE3_PMPADDR1 STAGE3_PMPADDR2 a = false := by
    change napotMatch STAGE1_PMPADDR2 a = false
    rw [stage1_napot2_iff]; unfold inUCode
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm3 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 24 8) STAGE3_PMPADDR2 STAGE3_PMPADDR3 a = false := by
    change napotMatch STAGE1_PMPADDR3 a = false
    rw [stage1_napot3_iff]; unfold inUData
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm4 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 32 8) STAGE3_PMPADDR3 STAGE3_PMPADDR4 a = false := by
    change napotMatch STAGE3_PMPADDR4 a = false
    rw [stage3_napot4_iff]; unfold inDomBCode
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm5 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 40 8) STAGE3_PMPADDR4 STAGE3_PMPADDR5 a = false := by
    change napotMatch STAGE3_PMPADDR5 a = false
    rw [stage3_napot5_iff]; unfold inDomBData
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm6 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 48 8) STAGE3_PMPADDR5 STAGE3_PMPADDR6 a = true := by
    change napotMatch STAGE3_PMPADDR6 a = true
    rw [stage3_napot6_iff]; exact hPt
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  unfold pmpCheckCfg
  have hLock : (((STAGE3_PMPCFG0.extractLsb' 48 8) &&& PMP_L) == 0#8) = false := by decide
  rw [hLock, Bool.and_false]
  decide

/-! ### CSRs hold only legal values, and reserved encodings are refused

The specification gives every WARL field a set of legal values. `CsrLegal` says that the CSRs of the model
hold such values, those in `aux` included. It is true after reset, and no step makes it false. `mscratch`, `sscratch`,
`mcause`, `scause`, `mtval`, `stval` and the counters have no clause, because they may hold every value here. -/

/-- Values that the registers in `aux` can hold. -/
structure AuxValuesLegal (a : Stage3Aux) : Prop where
  /-- `stvec` has the mode Direct or Vectored. -/
  stvec : a.stvec.getLsbD 1 = false
  /-- `sepc` is a multiple of 4. -/
  sepc : jumpMisaligned a.sepc = false
  /-- `menvcfg` has no bit except `FIOM` set. -/
  menvcfg : a.menvcfg &&& ~~~ENVCFG_MASK = 0#64
  /-- Nor has `senvcfg`. -/
  senvcfg : a.senvcfg &&& ~~~ENVCFG_MASK = 0#64

/-- Values that the registers of a machine with M, S and U-mode, Sv39 and without the C extension can hold. -/
structure CsrValuesLegal (priv : BitVec 2) (mstatus mtvec mepc satp pmpcfg0 : BitVec 64)
    (pmpaddrs : List (BitVec 64)) (regs : Stage3Aux) : Prop where
  /-- The privilege mode is U, S or M. -/
  priv : priv ≠ 2#2
  /-- So is the mode to which `mret` returns. -/
  mpp : mstatus.extractLsb' 11 2 ≠ 2#2
  /-- The other bits of `mstatus` are constant: 64-bit S-mode and U-mode, little-endian, no F and no V. -/
  mstatus : mstatus &&& ~~~MSTATUS_FIELDS = 0xA00000000#64
  /-- `mtvec` has the mode Direct or Vectored. -/
  mtvec : mtvec.getLsbD 1 = false
  /-- `mepc` is a multiple of 4. -/
  mepc : jumpMisaligned mepc = false
  /-- `satp` has the mode Bare or Sv39. -/
  satp : satpMode satp = SATP_MODE_BARE ∨ satpMode satp = SATP_MODE_SV39
  /-- No byte of `pmpcfg0` has a reserved bit set, or `W` without `R`. -/
  pmpcfg : ∀ i : Fin 8, legalPmpCfg (pmpCfgByte8 pmpcfg0 i) = pmpCfgByte8 pmpcfg0 i
  /-- The bits `[63:54]` of every `pmpaddr` register are 0. -/
  pmpaddr : ∀ a ∈ pmpaddrs, a.extractLsb' 54 10 = 0#10
  /-- `stvec`, `sepc`, `menvcfg` and `senvcfg` have legal values. -/
  aux : AuxValuesLegal regs

/-- The CSRs and the privilege mode of `st` have legal values. This covers every CSR that has a register and cannot
    hold all values. -/
def CsrLegal (st : Stage3State) : Prop :=
  CsrValuesLegal st.privMode st.mstatus st.mtvec st.mepc st.satp st.pmpcfg0
    [st.pmpaddr0, st.pmpaddr1, st.pmpaddr2, st.pmpaddr3, st.pmpaddr4, st.pmpaddr5, st.pmpaddr6, st.pmpaddr7] st.aux

/-- The machine starts with legal values. -/
theorem csrLegal_reset (mRom domACode domBCode : List (BitVec 32)) :
    CsrLegal (mkStage3State mRom domACode domBCode) :=
  show CsrValuesLegal PRIV_M 0x0000000A00001800#64 0#64 0#64 0#64 0#64 (List.replicate 8 0#64) {} from
    ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide), by decide,
      fun _ ha => List.eq_of_mem_replicate ha ▸ rfl, ⟨by decide, by decide, by decide, by decide⟩⟩

private theorem legalPmpCfg_idem (b : BitVec 8) : legalPmpCfg (legalPmpCfg b) = legalPmpCfg b := by
  revert b; decide

private theorem extract_byte_of_pack (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) (i : Fin 8) :
    pmpCfgByte8 (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) i =
      match i with
      | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
      | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [pmpCfgByte8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
    repeat' split
    all_goals first | omega | (congr 1; omega)

private theorem mergePmpCfgByte_legal {old : BitVec 8} (new : BitVec 8) (h : legalPmpCfg old = old) :
    legalPmpCfg (mergePmpCfgByte old new) = mergePmpCfgByte old new := by
  unfold mergePmpCfgByte
  split
  · exact h
  · exact legalPmpCfg_idem new

private theorem writePmpCfg0Locked_legal {old : BitVec 64} (new : BitVec 64)
    (h : ∀ i : Fin 8, legalPmpCfg (pmpCfgByte8 old i) = pmpCfgByte8 old i) (i : Fin 8) :
    legalPmpCfg (pmpCfgByte8 (writePmpCfg0Locked old new) i) = pmpCfgByte8 (writePmpCfg0Locked old new) i := by
  unfold writePmpCfg0Locked
  dsimp only
  rw [extract_byte_of_pack]
  match i with
  | ⟨0, _⟩ => exact mergePmpCfgByte_legal _ (h ⟨0, by decide⟩)
  | ⟨1, _⟩ => exact mergePmpCfgByte_legal _ (h ⟨1, by decide⟩)
  | ⟨2, _⟩ => exact mergePmpCfgByte_legal _ (h ⟨2, by decide⟩)
  | ⟨3, _⟩ => exact mergePmpCfgByte_legal _ (h ⟨3, by decide⟩)
  | ⟨4, _⟩ => exact mergePmpCfgByte_legal _ (h ⟨4, by decide⟩)
  | ⟨5, _⟩ => exact mergePmpCfgByte_legal _ (h ⟨5, by decide⟩)
  | ⟨6, _⟩ => exact mergePmpCfgByte_legal _ (h ⟨6, by decide⟩)
  | ⟨7, _⟩ => exact mergePmpCfgByte_legal _ (h ⟨7, by decide⟩)

private theorem mpp_ext {a b : BitVec 64} (h11 : a.getLsbD 11 = b.getLsbD 11) (h12 : a.getLsbD 12 = b.getLsbD 12) :
    a.extractLsb' 11 2 = b.extractLsb' 11 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ => rw [h11]
  | 1, _ => rw [h12]

private theorem legalMstatus_mpp (old v : BitVec 64) : (legalMstatus old v).extractLsb' 11 2 ≠ 2#2 := by
  unfold legalMstatus
  dsimp only
  generalize (old &&& ~~~MSTATUS_FIELDS) ||| (v &&& MSTATUS_FIELDS) = m
  split
  · have h0 : (m &&& ~~~0x1800#64).extractLsb' 11 2 = (0#64).extractLsb' 11 2 := by
      apply mpp_ext <;> simp
    rw [h0]; decide
  · next h => exact fun hc => h (beq_iff_eq.mpr hc)

private theorem mstatusTrap_mpp (m : BitVec 64) (priv : BitVec 2) :
    (mstatusTrap m priv).extractLsb' 11 2 = priv := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb']
  match k, hk with
  | 0, _ => simp [mstatusTrap]
  | 1, _ => simp [mstatusTrap]

private theorem mstatusMret_mpp (m : BitVec 64) : (mstatusMret m).extractLsb' 11 2 ≠ 2#2 := by
  have h0 : (mstatusMret m).extractLsb' 11 2 = (0#64).extractLsb' 11 2 := by
    unfold mstatusMret
    dsimp only
    split <;> apply mpp_ext <;> simp
  rw [h0]; decide

private theorem and_mask_of_subset (m : BitVec 64) {a b : BitVec 64} (h : a &&& b = b) : m &&& a &&& b = m &&& b := by
  rw [BitVec.and_assoc, h]

private theorem legalMstatus_fixed (old v : BitVec 64) :
    legalMstatus old v &&& ~~~MSTATUS_FIELDS = old &&& ~~~MSTATUS_FIELDS := by
  have h : ((old &&& ~~~MSTATUS_FIELDS) ||| (v &&& MSTATUS_FIELDS)) &&& ~~~MSTATUS_FIELDS = old &&& ~~~MSTATUS_FIELDS := by
    rw [BitVec.and_or_distrib_right, and_mask_of_subset old (by decide), BitVec.and_assoc v,
      show MSTATUS_FIELDS &&& ~~~MSTATUS_FIELDS = 0#64 by decide, BitVec.and_zero, BitVec.or_zero]
  unfold legalMstatus
  dsimp only
  split
  · rw [and_mask_of_subset _ (by decide), h]
  · exact h

private theorem mstatusTrap_fixed (m : BitVec 64) (priv : BitVec 2) :
    mstatusTrap m priv &&& ~~~MSTATUS_FIELDS = m &&& ~~~MSTATUS_FIELDS := by
  have hp : ∀ p : BitVec 2, (p.zeroExtend 64 <<< 11) &&& ~~~MSTATUS_FIELDS = 0#64 := by decide
  unfold mstatusTrap
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, and_mask_of_subset m (by decide), hp,
    BitVec.shiftLeft_and_distrib, BitVec.and_assoc (m <<< 4),
    show 8#64 <<< 4 &&& ~~~MSTATUS_FIELDS = 0#64 by decide, BitVec.and_zero, BitVec.or_zero, BitVec.or_zero]

private theorem mstatusMret_fixed (m : BitVec 64) : mstatusMret m &&& ~~~MSTATUS_FIELDS = m &&& ~~~MSTATUS_FIELDS := by
  have h : ((m &&& ~~~0x1888#64) ||| 0x80#64 ||| ((m &&& 0x80#64) >>> 4)) &&& ~~~MSTATUS_FIELDS =
      m &&& ~~~MSTATUS_FIELDS := by
    rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, and_mask_of_subset m (by decide),
      BitVec.ushiftRight_and_distrib, BitVec.and_assoc (m >>> 4),
      show 0x80#64 >>> 4 &&& ~~~MSTATUS_FIELDS = 0#64 by decide,
      show 0x80#64 &&& ~~~MSTATUS_FIELDS = 0#64 by decide, BitVec.and_zero, BitVec.or_zero, BitVec.or_zero]
  unfold mstatusMret
  dsimp only
  split
  · exact h
  · rw [and_mask_of_subset _ (by decide), h]

private theorem mstatusSret_mpp (m : BitVec 64) : (mstatusSret m).extractLsb' 11 2 = m.extractLsb' 11 2 := by
  unfold mstatusSret
  apply mpp_ext <;> simp

private theorem mstatusSret_fixed (m : BitVec 64) : mstatusSret m &&& ~~~MSTATUS_FIELDS = m &&& ~~~MSTATUS_FIELDS := by
  unfold mstatusSret
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, and_mask_of_subset m (by decide),
    BitVec.ushiftRight_and_distrib, BitVec.and_assoc (m >>> 4),
    show 0x20#64 >>> 4 &&& ~~~MSTATUS_FIELDS = 0#64 by decide,
    show 0x20#64 &&& ~~~MSTATUS_FIELDS = 0#64 by decide, BitVec.and_zero, BitVec.or_zero, BitVec.or_zero]

/-- `mret` to a mode below M clears `MPRV`. -/
theorem mstatusMret_mprv (m : BitVec 64) (h : m.extractLsb' 11 2 ≠ 3#2) : (mstatusMret m).getLsbD 17 = false := by
  unfold mstatusMret
  dsimp only
  rw [ite_eq_right (fun hc => h (beq_iff_eq.mp hc)), BitVec.getLsbD_and,
    show (~~~0x20000#64).getLsbD 17 = false by decide, Bool.and_false]

private theorem mem_set_legal {P : BitVec 64 → Prop} {l : List (BitVec 64)} (k : Nat) {v : BitVec 64}
    (h : ∀ a ∈ l, P a) (hv : P v) : ∀ a ∈ l.set k v, P a :=
  fun a ha => (List.mem_or_eq_of_mem_set ha).elim (h a) (fun he => he ▸ hv)

private theorem pmpaddr_mask (v : BitVec 64) : (v &&& 0x003FFFFFFFFFFFFF#64).extractLsb' 54 10 = 0#10 := by
  rw [BitVec.extractLsb'_and, show (0x003FFFFFFFFFFFFF#64).extractLsb' 54 10 = 0#10 by decide, BitVec.and_zero]

private theorem legalTvec_mode {old : BitVec 64} (v : BitVec 64) (h : old.getLsbD 1 = false) :
    (legalTvec old v).getLsbD 1 = false := by
  unfold legalTvec
  cases hv : v.getLsbD 1
  · exact hv
  · rw [ite_eq_left rfl, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, h,
      show (~~~3#64).getLsbD 1 = false by decide, Bool.and_false, Bool.false_and, Bool.or_false]

private theorem legalSatp_mode {old : BitVec 64} (v : BitVec 64)
    (h : satpMode old = SATP_MODE_BARE ∨ satpMode old = SATP_MODE_SV39) :
    satpMode (legalSatp old v) = SATP_MODE_BARE ∨ satpMode (legalSatp old v) = SATP_MODE_SV39 := by
  unfold legalSatp
  split
  · next hv => exact (Bool.or_eq_true _ _ ▸ hv).imp beq_iff_eq.mp beq_iff_eq.mp
  · exact h

private theorem ite_pred {P : Stage3State → Prop} {c : Prop} [Decidable c] {a b : Stage3State}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  split
  · exact ha
  · exact hb

private theorem writeReg3_csrLegal {st : Stage3State} (r : BitVec 5) (v : BitVec 64) (h : CsrLegal st) :
    CsrLegal (writeReg3 st r v) :=
  ite_pred h h

private theorem writeAux_legal {a : Stage3Aux} (cnt : BitVec 64) (csr : BitVec 12) (v : BitVec 64)
    (h : AuxValuesLegal a) : AuxValuesLegal (writeAux a cnt csr v) := by
  have hf : v &&& ENVCFG_MASK &&& ~~~ENVCFG_MASK = 0#64 := by
    rw [BitVec.and_assoc, show ENVCFG_MASK &&& ~~~ENVCFG_MASK = 0#64 by decide, BitVec.and_zero]
  unfold writeAux
  repeat' split
  all_goals first
    | exact h
    | exact ⟨h.stvec, h.sepc, h.menvcfg, h.senvcfg⟩
    | exact ⟨h.stvec, h.sepc, hf, h.senvcfg⟩
    | exact ⟨h.stvec, h.sepc, h.menvcfg, hf⟩
    | exact ⟨legalTvec_mode _ h.stvec, h.sepc, h.menvcfg, h.senvcfg⟩
    | exact ⟨h.stvec, jumpMisaligned_mask _, h.menvcfg, h.senvcfg⟩

private theorem writeCsr3_csrLegal {st : Stage3State} (csr : BitVec 12) (v : BitVec 64) (h : CsrLegal st) :
    CsrLegal (writeCsr3 st csr v) := by
  have ha := fun k => mem_set_legal k h.pmpaddr (pmpaddr_mask v)
  unfold writeCsr3
  refine ite_pred ⟨h.priv, legalMstatus_mpp _ _, (legalMstatus_fixed _ _).trans h.mstatus, h.mtvec, h.mepc, h.satp,
    h.pmpcfg, h.pmpaddr, h.aux⟩ ?_
  refine ite_pred ⟨h.priv, h.mpp, h.mstatus, legalTvec_mode _ h.mtvec, h.mepc, h.satp, h.pmpcfg, h.pmpaddr, h.aux⟩ ?_
  refine ite_pred ⟨h.priv, h.mpp, h.mstatus, h.mtvec, jumpMisaligned_mask _, h.satp, h.pmpcfg, h.pmpaddr, h.aux⟩ ?_
  refine ite_pred h (ite_pred h ?_)
  refine ite_pred ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, writePmpCfg0Locked_legal _ h.pmpcfg, h.pmpaddr,
    h.aux⟩ ?_
  refine ite_pred (ite_pred h ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, ha 0, h.aux⟩) ?_
  refine ite_pred (ite_pred h ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, ha 1, h.aux⟩) ?_
  refine ite_pred (ite_pred h ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, ha 2, h.aux⟩) ?_
  refine ite_pred (ite_pred h ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, ha 3, h.aux⟩) ?_
  refine ite_pred (ite_pred h ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, ha 4, h.aux⟩) ?_
  refine ite_pred (ite_pred h ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, ha 5, h.aux⟩) ?_
  refine ite_pred (ite_pred h ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, ha 6, h.aux⟩) ?_
  refine ite_pred (ite_pred h ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, ha 7, h.aux⟩) ?_
  refine ite_pred ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, legalSatp_mode _ h.satp, h.pmpcfg, h.pmpaddr, h.aux⟩ ?_
  exact ite_pred ⟨h.priv, legalMstatus_mpp _ _, (legalMstatus_fixed _ _).trans h.mstatus, h.mtvec, h.mepc, h.satp,
    h.pmpcfg, h.pmpaddr, h.aux⟩
    ⟨h.priv, h.mpp, h.mstatus, h.mtvec, h.mepc, h.satp, h.pmpcfg, h.pmpaddr, writeAux_legal _ _ _ h.aux⟩

private theorem trap3_csrLegal {st : Stage3State} (cause tval : BitVec 64) (h : CsrLegal st)
    (hpc : jumpMisaligned st.pc = false) : CsrLegal (trap3 st cause tval) := by
  unfold trap3
  have hm : (mstatusTrap st.mstatus st.privMode).extractLsb' 11 2 ≠ 2#2 := by
    rw [mstatusTrap_mpp]; exact h.priv
  exact ite_pred
    ⟨(by decide : PRIV_M ≠ 2#2), hm, (mstatusTrap_fixed _ _).trans h.mstatus, h.mtvec, hpc, h.satp, h.pmpcfg, h.pmpaddr,
      ⟨h.aux.stvec, h.aux.sepc, h.aux.menvcfg, h.aux.senvcfg⟩⟩
    ⟨(by decide : PRIV_M ≠ 2#2), hm, (mstatusTrap_fixed _ _).trans h.mstatus, h.mtvec, hpc, h.satp, h.pmpcfg, h.pmpaddr,
      ⟨h.aux.stvec, h.aux.sepc, h.aux.menvcfg, h.aux.senvcfg⟩⟩

private theorem bumpWalk_csrLegal {st : Stage3State} (h : CsrLegal st) : CsrLegal (bumpWalk st) :=
  ite_pred h h

private theorem bumpDataWalk_csrLegal {st : Stage3State} (h : CsrLegal st) : CsrLegal (bumpDataWalk st) :=
  ite_pred h h

private theorem doLoad3_csrLegal {st : Stage3State} (nextPc va : BitVec 64) (rd : BitVec 5) (width : Nat)
    (signed : Bool) (h : CsrLegal st) (hpc : jumpMisaligned st.pc = false) :
    CsrLegal (doLoad3 st nextPc rd va width signed) := by
  have hb := bumpDataWalk_csrLegal h
  rw [← bumpDataWalk_pc] at hpc
  unfold doLoad3
  dsimp only
  repeat' split
  all_goals first | exact trap3_csrLegal _ _ hb hpc | exact writeReg3_csrLegal _ _ hb

private theorem storeBytePhys3_csrLegal {st st2 : Stage3State} {pa : BitVec 64} {v : BitVec 8} (h : CsrLegal st)
    (hs : storeBytePhys3 st pa v = some st2) : CsrLegal st2 := by
  unfold storeBytePhys3 at hs
  repeat' split at hs
  all_goals first | (cases hs; exact h) | cases hs

private theorem doStore3_csrLegal {st : Stage3State} (nextPc va val : BitVec 64) (width : Nat)
    (h : CsrLegal st) (hpc : jumpMisaligned st.pc = false) : CsrLegal (doStore3 st nextPc va val width) := by
  have hb := bumpDataWalk_csrLegal h
  rw [← bumpDataWalk_pc] at hpc
  unfold doStore3
  dsimp only
  repeat' split
  all_goals first
    | exact trap3_csrLegal _ _ hb hpc
    | exact hb
    | (next hs => have h2 := storeBytePhys3_csrLegal hb hs; exact h2)

/-- One step keeps the values of the CSRs legal: writes store legal values, and traps, `mret` and `sret` move only
    legal ones. The program counter has to be aligned because a trap copies it to `mepc`; `stepStage3_pc_aligned` shows
    that it always is. -/
theorem stepStage3_csrLegal (st : Stage3State) (h : CsrLegal st) (hpc : jumpMisaligned st.pc = false) :
    CsrLegal (stepStage3 st) := by
  have hc : CsrLegal (bumpWalk { st with mcycle := st.mcycle + 1 }) := bumpWalk_csrLegal h
  have hb : jumpMisaligned (bumpWalk { st with mcycle := st.mcycle + 1 }).pc = false := by
    rw [bumpWalk_pc]; exact hpc
  have ht := fun cause tval => trap3_csrLegal cause tval hc hb
  unfold stepStage3
  dsimp only
  split
  · exact h
  · split
    · exact ht _ _
    · exact ht _ _
    · exact ht _ _
    · split
      · exact ht _ _
      · generalize decodeStage3 _ = ins
        cases ins with
        | fence => exact hc
        | sfenceVma _ _ => exact ite_pred (ht _ _) hc
        | sret =>
          refine ite_pred (ht _ _) ⟨?_, (mstatusSret_mpp _).symm ▸ hc.mpp, (mstatusSret_fixed _).trans hc.mstatus, hc.mtvec,
            hc.mepc, hc.satp, hc.pmpcfg, hc.pmpaddr, hc.aux⟩
          dsimp only
          split <;> decide
        | base insn =>
          cases insn with
          | jal _ _ | jalr _ _ _ => exact ite_pred (ht _ _) (writeReg3_csrLegal _ _ hc)
          | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ => exact ite_pred (ht _ _) hc
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
            exact doLoad3_csrLegal _ _ _ _ _ hc hb
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => exact doStore3_csrLegal _ _ _ _ hc hb
          | csrrw _ _ _ | csrrwi _ _ _ =>
            exact ite_pred (ht _ _) (writeCsr3_csrLegal _ _ (writeReg3_csrLegal _ _ hc))
          | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
            exact ite_pred (ht _ _) (ite_pred (P := CsrLegal) (writeCsr3_csrLegal _ _ (writeReg3_csrLegal _ _ hc))
              (writeReg3_csrLegal _ _ hc))
          | wfi => exact ite_pred (ht _ _) hc
          | ecall | ebreak | illegal _ => exact ht _ _
          | mret =>
            exact ite_pred (ht _ _) ⟨hc.mpp, mstatusMret_mpp _, (mstatusMret_fixed _).trans hc.mstatus, hc.mtvec, hc.mepc,
              hc.satp, hc.pmpcfg, hc.pmpaddr, hc.aux⟩
          | _ => exact writeReg3_csrLegal _ _ hc
        | _ => exact writeReg3_csrLegal _ _ hc

/-- The CSRs have legal values after any number of steps, whatever the program is. -/
theorem runStage3_csrLegal (n : Nat) (st : Stage3State) (h : CsrLegal st) (hpc : jumpMisaligned st.pc = false) :
    CsrLegal (runStage3 n st) := by
  induction n generalizing st with
  | zero => exact h
  | succ n ih => exact ih _ (stepStage3_csrLegal st h hpc) (stepStage3_pc_aligned st hpc)

/-- No CSR can be read or written in U-mode: the lowest privilege of every CSR that exists is S-mode. In particular
    there is no clock (`cycle`, `time`, `instret`). -/
theorem csrExists_not_umode : ∀ csr : BitVec 12, csrExists csr = true → PRIV_U < csrMinPriv csr := by
  decide +kernel

/-- The CSR that an instruction accesses. -/
def csrAccessed : Instr → Option (BitVec 12)
  | .csrrw _ _ csr | .csrrs _ _ csr | .csrrc _ _ csr | .csrrwi _ _ csr | .csrrsi _ _ csr | .csrrci _ _ csr => some csr
  | _ => none

/-- An access to a CSR that does not exist is an illegal instruction in every mode, with each of the six CSR
    instructions. -/
theorem stepStage3_absent_csr (st : Stage3State) (pcPa : BitVec 64) (insn : Instr) (csr : BitVec 12)
    (hRun : st.stopped = false)
    (hTr : translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec = .ok pcPa)
    (hDram : inDramRange pcPa 4 = true)
    (hDec : decodeStage3 (readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pcPa) = .base insn)
    (hInsn : csrAccessed insn = some csr) (hCsr : csrExists csr = false) :
    stepStage3 st =
      trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_ILLEGAL_INSN
        ((readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pcPa).zeroExtend 64) := by
  unfold stepStage3
  simp only [hRun, Bool.false_eq_true, ↓reduceIte, hTr, hDram, Bool.not_true, hDec]
  cases insn with
  | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
    cases hInsn
    simp only [hCsr, Bool.not_false, Bool.or_true, ↓reduceIte]
  | _ => cases hInsn

/-- The target of a jump or of a branch that is taken. -/
def jumpTarget (st : Stage3State) : Instr → Option (BitVec 64)
  | .jal _ off => some (st.pc + off.signExtend 64)
  | .jalr _ rs1 imm12 => some ((readReg3 st rs1 + imm12.signExtend 64) &&& ~~~1#64)
  | .beq rs1 rs2 off => if readReg3 st rs1 == readReg3 st rs2 then some (st.pc + off.signExtend 64) else none
  | .bne rs1 rs2 off => if readReg3 st rs1 != readReg3 st rs2 then some (st.pc + off.signExtend 64) else none
  | .blt rs1 rs2 off => if BitVec.slt (readReg3 st rs1) (readReg3 st rs2) then some (st.pc + off.signExtend 64) else none
  | .bge rs1 rs2 off => if !BitVec.slt (readReg3 st rs1) (readReg3 st rs2) then some (st.pc + off.signExtend 64) else none
  | .bltu rs1 rs2 off => if BitVec.ult (readReg3 st rs1) (readReg3 st rs2) then some (st.pc + off.signExtend 64) else none
  | .bgeu rs1 rs2 off => if !BitVec.ult (readReg3 st rs1) (readReg3 st rs2) then some (st.pc + off.signExtend 64) else none
  | _ => none

/-- A jump or taken branch to an address that is not a multiple of 4 traps with cause 0 and the target in `mtval`.
    The step is the trap and nothing else: `mepc` holds the address of the jump, and no register changes. -/
theorem stepStage3_misaligned_jump (st : Stage3State) (pcPa target : BitVec 64) (insn : Instr)
    (hRun : st.stopped = false)
    (hTr : translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec = .ok pcPa)
    (hDram : inDramRange pcPa 4 = true)
    (hDec : decodeStage3 (readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pcPa) = .base insn)
    (hJump : jumpTarget (bumpWalk { st with mcycle := st.mcycle + 1 }) insn = some target)
    (hMis : jumpMisaligned target = true) :
    stepStage3 st = trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_MISALIGNED target := by
  have hpc : (bumpWalk { st with mcycle := st.mcycle + 1 }).pc = st.pc := bumpWalk_pc _
  unfold stepStage3
  simp only [hRun, Bool.false_eq_true, ↓reduceIte, hTr, hDram, Bool.not_true, hDec]
  generalize bumpWalk { st with mcycle := st.mcycle + 1 } = stf at hJump hpc
  cases insn with
  | jal _ _ =>
    cases hJump
    rw [hpc] at hMis ⊢
    exact ite_eq_left hMis
  | jalr _ _ _ =>
    cases hJump
    exact ite_eq_left hMis
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
    simp only [jumpTarget] at hJump
    split at hJump
    · next hTake =>
      cases hJump
      rw [hpc] at hMis ⊢
      simp only [hTake, hMis, Bool.and_self, ↓reduceIte]
    · cases hJump
  | _ => cases hJump

/-- A word with the opcode of `fence` and a `funct3` other than 0 (`fence`) and 1 (`fence.i`) is illegal. -/
theorem decodeStage3_reserved_fence (w : BitVec 32) (hOp : w.extractLsb' 0 7 = 0b0001111#7)
    (h0 : w.extractLsb' 12 3 ≠ 0#3) (h1 : w.extractLsb' 12 3 ≠ 1#3) :
    decodeStage3 w = .base (.illegal w) := by
  unfold decodeStage3
  dsimp only
  rw [ite_eq_left (beq_iff_eq.mpr hOp), beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1]
  rfl

/-- Address of entry `vpn` of the page table in the physical page `ppn`. -/
def pteAddr (ppn : BitVec 44) (vpn : BitVec 9) : BitVec 64 :=
  (ppn.zeroExtend 64 <<< 12) + (vpn.zeroExtend 64 <<< 3)

private theorem walk_else {c : Prop} [Decidable c] {x y : TransResult} {pa : BitVec 64}
    (h : (if c then x else y) = .ok pa) (hc : ¬c) : y = .ok pa := by
  rwa [ite_eq_right hc] at h

private theorem walk_no_fault {c : Prop} [Decidable c] {x y : TransResult} {pa : BitVec 64}
    (h : (if c then x else y) = .ok pa) (hx : x ≠ .ok pa) : ¬c ∧ y = .ok pa := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact absurd h hx
  · exact ⟨hc, walk_else h hc⟩

/-- A successful translation has read no page-table entry with a reserved encoding, at any level: no bit in
    `[63:54]`, no `W` without `R`, and no `D`, `A` or `U` in an entry that points to the next table. -/
theorem translateStage3_ok_not_reserved (st : Stage3State) (va pa : BitVec 64) (width : Nat) (acc : MemAccess)
    (hPriv : st.privMode ≠ PRIV_M) (hMode : satpMode st.satp = SATP_MODE_SV39)
    (h : translateStage3 st va width acc = .ok pa) :
    let pte2 := readU64 st.mem (pteAddr (satpPpn st.satp) (va.extractLsb' 30 9))
    let pte1 := readU64 st.mem (pteAddr (ptePpn pte2) (va.extractLsb' 21 9))
    let pte0 := readU64 st.mem (pteAddr (ptePpn pte1) (va.extractLsb' 12 9))
    pteReserved pte2 = false ∧
    (pteIsLeaf pte2 = false → pteReserved pte1 = false ∧ (pteIsLeaf pte1 = false → pteReserved pte0 = false)) := by
  have hRaw : ∃ pa', sv39RawWalk3 st va acc = .ok pa' := by
    unfold translateStage3 at h
    split at h
    · next pa' hw => exact ⟨pa', hw⟩
    all_goals cases h
  obtain ⟨pa', hw⟩ := hRaw
  have hBare : ¬(st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = true := by
    rw [beq_eq_false_iff_ne.mpr hPriv, hMode]; decide
  unfold sv39RawWalk3 at hw
  have hw := walk_else hw hBare
  obtain ⟨_, hw⟩ := walk_no_fault hw nofun
  obtain ⟨_, hw⟩ := walk_no_fault hw nofun
  obtain ⟨_, hw⟩ := walk_no_fault hw nofun
  obtain ⟨h2, hw⟩ := walk_no_fault hw nofun
  intro pte2 pte1 pte0
  refine ⟨(Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h2)).2, fun hl2 => ?_⟩
  have hw := walk_else hw (Bool.eq_false_iff.mp hl2)
  obtain ⟨_, hw⟩ := walk_no_fault hw nofun
  obtain ⟨h1, hw⟩ := walk_no_fault hw nofun
  refine ⟨(Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h1)).2, fun hl1 => ?_⟩
  have hw := walk_else hw (Bool.eq_false_iff.mp hl1)
  obtain ⟨_, hw⟩ := walk_no_fault hw nofun
  obtain ⟨h0, _⟩ := walk_no_fault hw nofun
  exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h0)).1).2

/-! ### `MPRV` -/

/-- `MPRV` is set only in M-mode. Then `effectivePriv` need not look at it in the other modes. -/
def MprvOnlyM (st : Stage3State) : Prop := st.mstatus.getLsbD 17 = true → st.privMode = PRIV_M

private theorem mstatusTrap_mprv (m : BitVec 64) (p : BitVec 2) :
    (mstatusTrap m p).getLsbD 17 = m.getLsbD 17 := by
  unfold mstatusTrap
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, show (~~~0x1888#64).getLsbD 17 = true by decide, show (8#64).getLsbD (17 - 4) = false by decide,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge p (17 - 11) (by decide)]
  simp only [Bool.and_true, Bool.and_false, Bool.or_false]

private theorem mstatusMret_bit17 (m : BitVec 64) :
    (mstatusMret m).getLsbD 17 = (m.getLsbD 17 && (m.extractLsb' 11 2 == 3#2)) := by
  have h : ((m &&& ~~~0x1888#64) ||| 0x80#64 ||| ((m &&& 0x80#64) >>> 4)).getLsbD 17 = m.getLsbD 17 := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      show (~~~0x1888#64).getLsbD 17 = true by decide, show (0x80#64).getLsbD 17 = false by decide,
      show (0x80#64).getLsbD (4 + 17) = false by decide]
    simp only [Bool.and_true, Bool.and_false, Bool.or_false]
  unfold mstatusMret
  cases hm : (m.extractLsb' 11 2 == 3#2)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
    rw [BitVec.getLsbD_and, show (~~~0x20000#64).getLsbD 17 = false by decide, Bool.and_false]
  · simp only [↓reduceIte, Bool.and_true]; exact h

private theorem trap3_mstatus {P : BitVec 64 → Prop} {st : Stage3State} (cause tval : BitVec 64)
    (hp : P (mstatusTrap st.mstatus st.privMode)) : P (trap3 st cause tval).mstatus :=
  ite_pred (P := fun s => P s.mstatus) hp hp

private theorem doLoad3_mprv {P : Stage3State → Prop} {st : Stage3State} (nextPc va : BitVec 64) (rd : BitVec 5)
    (width : Nat) (signed : Bool) (ht : ∀ c t, P (trap3 (bumpDataWalk st) c t))
    (hw : ∀ r v pc, P { writeReg3 (bumpDataWalk st) r v with pc := pc }) :
    P (doLoad3 st nextPc rd va width signed) := by
  unfold doLoad3
  dsimp only
  repeat' split
  all_goals first | exact ht _ _ | exact hw _ _ _

private theorem mstatusSret_bit17 (m : BitVec 64) : (mstatusSret m).getLsbD 17 = false := by
  unfold mstatusSret
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    show (~~~0x20122#64).getLsbD 17 = false by decide, show (0x20#64).getLsbD 17 = false by decide,
    show (0x20#64).getLsbD (4 + 17) = false by decide]
  simp only [Bool.and_false, Bool.or_false]

/-- A write to `sstatus` does not change `MPRV`. -/
private theorem writeCsr3_sstatus {st : Stage3State} (v : BitVec 64) :
    (writeCsr3 st CSR_SSTATUS v).mstatus.getLsbD 17 = st.mstatus.getLsbD 17 ∧
      (writeCsr3 st CSR_SSTATUS v).privMode = st.privMode := by
  refine ⟨?_, rfl⟩
  change (legalMstatus st.mstatus ((st.mstatus &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK))).getLsbD 17 = _
  have h : ((st.mstatus &&& ~~~MSTATUS_FIELDS) |||
      (((st.mstatus &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK)) &&& MSTATUS_FIELDS)).getLsbD 17 =
      st.mstatus.getLsbD 17 := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and,
      show (~~~MSTATUS_FIELDS).getLsbD 17 = false by decide, show (~~~SSTATUS_MASK).getLsbD 17 = true by decide,
      show SSTATUS_MASK.getLsbD 17 = false by decide, show MSTATUS_FIELDS.getLsbD 17 = true by decide]
    simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
  unfold legalMstatus
  dsimp only
  split
  · rw [BitVec.getLsbD_and, show (~~~0x1800#64).getLsbD 17 = true by decide, Bool.and_true]; exact h
  · exact h

private theorem writeCsr3_frame {st : Stage3State} (csr : BitVec 12) (v : BitVec 64) (hne : csr ≠ CSR_MSTATUS)
    (hns : csr ≠ CSR_SSTATUS) :
    (writeCsr3 st csr v).mstatus = st.mstatus ∧ (writeCsr3 st csr v).privMode = st.privMode := by
  unfold writeCsr3
  rw [ite_eq_right (fun hc => hne (beq_iff_eq.mp hc))]
  repeat' (first
    | exact ⟨rfl, rfl⟩
    | rw [ite_eq_right (fun hc => hns (beq_iff_eq.mp hc))]
    | refine ite_pred (P := fun s => s.mstatus = st.mstatus ∧ s.privMode = st.privMode) ?_ ?_)

private theorem doStore3_frame {P : Stage3State → Prop} {st : Stage3State} (nextPc va val : BitVec 64) (width : Nat)
    (ht : ∀ c t, P (trap3 (bumpDataWalk st) c t))
    (hs : ∀ s, s.mstatus = (bumpDataWalk st).mstatus ∧ s.privMode = (bumpDataWalk st).privMode → P s) :
    P (doStore3 st nextPc va val width) := by
  have hb : ∀ {pa v st2}, storeBytePhys3 (bumpDataWalk st) pa v = some st2 →
      st2.mstatus = (bumpDataWalk st).mstatus ∧ st2.privMode = (bumpDataWalk st).privMode := fun {pa v st2} h => by
    unfold storeBytePhys3 at h
    repeat' split at h
    all_goals first | (cases h; exact ⟨rfl, rfl⟩) | cases h
  unfold doStore3
  dsimp only
  repeat' split
  all_goals first
    | exact ht _ _
    | exact hs _ ⟨rfl, rfl⟩
    | (next h => have h' := hb h; exact hs _ ⟨h'.1, h'.2⟩)

/-- A step does not set `MPRV` unless it writes a CSR. -/
theorem stepStage3_mprv_zero (st : Stage3State) (h : st.mstatus.getLsbD 17 = false)
    (hNo : ∀ pcPa insn, translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec = .ok pcPa →
      decodeStage3 (readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pcPa) = .base insn →
      csrAccessed insn = none) :
    (stepStage3 st).mstatus.getLsbD 17 = false := by
  have key : ∀ s : Stage3State, s.mstatus = st.mstatus → s.mstatus.getLsbD 17 = false := fun s hs => hs ▸ h
  have hc : (bumpWalk { st with mcycle := st.mcycle + 1 }).mstatus = st.mstatus := by unfold bumpWalk; split <;> rfl
  have hd : (bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 })).mstatus = st.mstatus := by
    unfold bumpDataWalk; split <;> exact hc
  have trap : ∀ (s : Stage3State) c t, s.mstatus = st.mstatus → (trap3 s c t).mstatus.getLsbD 17 = false :=
    fun s c t hs => trap3_mstatus (P := fun m => m.getLsbD 17 = false) c t ((mstatusTrap_mprv _ _).trans (key s hs))
  have reg : ∀ (s : Stage3State) r v, s.mstatus = st.mstatus → (writeReg3 s r v).mstatus = st.mstatus :=
    fun s r v hs => by unfold writeReg3; split <;> exact hs
  have ht := fun c t => trap _ c t hc
  revert hNo
  unfold stepStage3
  dsimp only
  intro hNo
  split
  · exact h
  · split
    · exact ht _ _
    · exact ht _ _
    · exact ht _ _
    · next pcPa hTr =>
      split
      · exact ht _ _
      · have hNo' := fun i => hNo pcPa i hTr
        revert hNo'
        generalize decodeStage3 _ = ins
        intro hNo'
        cases ins with
        | fence => exact key _ hc
        | sfenceVma _ _ => exact ite_pred (P := fun s => s.mstatus.getLsbD 17 = false) (ht _ _) (key _ hc)
        | sret => exact ite_pred (P := fun s => s.mstatus.getLsbD 17 = false) (ht _ _) (mstatusSret_bit17 _)
        | base insn =>
          have hNo'' := hNo' insn rfl
          cases insn with
          | jal _ _ | jalr _ _ _ =>
            exact ite_pred (P := fun s => s.mstatus.getLsbD 17 = false) (ht _ _) (key _ (reg _ _ _ hc))
          | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ | wfi =>
            exact ite_pred (P := fun s => s.mstatus.getLsbD 17 = false) (ht _ _) (key _ hc)
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
            exact doLoad3_mprv (P := fun s => s.mstatus.getLsbD 17 = false) _ _ _ _ _ (fun c t => trap _ c t hd)
              (fun r v _ => key _ (reg _ r v hd))
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
            exact doStore3_frame (P := fun s => s.mstatus.getLsbD 17 = false) _ _ _ _ (fun c t => trap _ c t hd)
              (fun s hs => key _ (hs.1.trans hd))
          | csrrw _ _ _ | csrrwi _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ => cases hNo''
          | ecall | ebreak | illegal _ => exact ht _ _
          | mret =>
            exact ite_pred (P := fun s => s.mstatus.getLsbD 17 = false) (ht _ _)
              ((mstatusMret_bit17 _).trans (by rw [key _ hc]; rfl))
          | _ => exact key _ (reg _ _ _ hc)
        | _ => exact key _ (reg _ _ _ hc)

/-- `MPRV` is set only in M-mode, after every step too: only M-mode writes `mstatus`, a write to `sstatus`
    leaves the bit alone, traps enter M-mode, and `sret` and an `mret` to a mode below M clear it. -/
theorem stepStage3_mprvOnlyM (st : Stage3State) (h : MprvOnlyM st) : MprvOnlyM (stepStage3 st) := by
  have hc : (bumpWalk { st with mcycle := st.mcycle + 1 }).mstatus = st.mstatus ∧
      (bumpWalk { st with mcycle := st.mcycle + 1 }).privMode = st.privMode := by unfold bumpWalk; split <;> exact ⟨rfl, rfl⟩
  have hd : (bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 })).mstatus = st.mstatus ∧
      (bumpDataWalk (bumpWalk { st with mcycle := st.mcycle + 1 })).privMode = st.privMode := by
    unfold bumpDataWalk; split <;> exact hc
  have key : ∀ s : Stage3State, s.mstatus = st.mstatus ∧ s.privMode = st.privMode → MprvOnlyM s := fun s hs hb =>
    hs.2.trans (h (hs.1 ▸ hb))
  have trap : ∀ (s : Stage3State) c t, s.mstatus = st.mstatus ∧ s.privMode = st.privMode → MprvOnlyM (trap3 s c t) :=
    fun s c t _ => ite_pred (fun _ => rfl) (fun _ => rfl)
  have reg : ∀ (s : Stage3State) r v, s.mstatus = st.mstatus ∧ s.privMode = st.privMode →
      (writeReg3 s r v).mstatus = st.mstatus ∧ (writeReg3 s r v).privMode = st.privMode :=
    fun s r v hs => by unfold writeReg3; split <;> exact hs
  have csrw : ∀ (s : Stage3State) csr v, s.mstatus = st.mstatus ∧ s.privMode = st.privMode →
      ¬ (st.privMode < csrPriv st.mstatus csr) → MprvOnlyM (writeCsr3 s csr v) := fun s csr v hs hp => by
    by_cases hm : csr = CSR_MSTATUS
    · subst hm
      have : st.privMode = PRIV_M := by
        revert hp; generalize st.privMode = p; generalize st.mstatus = m; intro hp
        have : csrPriv m CSR_MSTATUS = PRIV_M := rfl
        rw [this] at hp; revert p; decide
      intro _; exact hs.2.trans this
    · by_cases hss : csr = CSR_SSTATUS
      · subst hss
        have hf := writeCsr3_sstatus (st := s) v
        exact fun hb => (hf.2.trans hs.2).trans (h (by rw [← hs.1, ← hf.1]; exact hb))
      · have hf := writeCsr3_frame (st := s) csr v hm hss
        exact key _ ⟨hf.1.trans hs.1, hf.2.trans hs.2⟩
  have ht := fun c t => trap _ c t hc
  have hPriv : ∀ csr (b1 b2 : Bool), ¬ ((bumpWalk { st with mcycle := st.mcycle + 1 }).privMode <
      csrPriv (bumpWalk { st with mcycle := st.mcycle + 1 }).mstatus csr || b1 || b2) = true →
      ¬ (st.privMode < csrPriv st.mstatus csr) := fun csr b1 b2 hn hlt => hn (by
    rw [hc.1, hc.2]; simp [hlt])
  unfold stepStage3
  dsimp only
  split
  · exact h
  · split
    · exact ht _ _
    · exact ht _ _
    · exact ht _ _
    · split
      · exact ht _ _
      · generalize decodeStage3 _ = ins
        cases ins with
        | fence => exact key _ hc
        | sfenceVma _ _ => exact ite_pred (ht _ _) (key _ hc)
        | sret => exact ite_pred (ht _ _) (fun hb => nomatch (mstatusSret_bit17 _).symm.trans hb)
        | base insn =>
          cases insn with
          | jal _ _ | jalr _ _ _ => exact ite_pred (ht _ _) (key _ (reg _ _ _ hc))
          | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ | wfi =>
            exact ite_pred (ht _ _) (key _ hc)
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
            exact doLoad3_mprv _ _ _ _ _ (fun c t => trap _ c t hd) (fun r v _ => key _ (reg _ r v hd))
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
            exact doStore3_frame _ _ _ _ (fun c t => trap _ c t hd) (fun s hs => key _ ⟨hs.1.trans hd.1, hs.2.trans hd.2⟩)
          | csrrw _ _ _ | csrrwi _ _ _ =>
            dsimp only; split
            · exact ht _ _
            · next hn => exact csrw _ _ _ (reg _ _ _ hc) (hPriv _ _ _ hn)
          | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
            dsimp only; split
            · exact ht _ _
            · next hn =>
              split
              · exact csrw _ _ _ (reg _ _ _ hc) (hPriv _ _ _ hn)
              · exact key _ (reg _ _ _ hc)
          | ecall | ebreak | illegal _ => exact ht _ _
          | mret =>
            refine ite_pred (ht _ _) (fun hb => ?_)
            have hb' : ((bumpWalk { st with mcycle := st.mcycle + 1 }).mstatus.extractLsb' 11 2 == 3#2) = true :=
              ((Bool.and_eq_true _ _).mp ((mstatusMret_bit17 _).symm.trans hb)).2
            exact beq_iff_eq.mp hb'
          | _ => exact key _ (reg _ _ _ hc)
        | _ => exact key _ (reg _ _ _ hc)

end PhysProofISA.Stage3Isa
