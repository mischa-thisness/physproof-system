import PhysProofISA.Stage3Isa

/-!
# PhysProofISA.Stage3Interrupts — the Stage-3 machine with interrupts

`Stage3Isa.stepStage3` has no interrupts. This file puts them around it and leaves it as it is: `stepIrq` first looks at the
interrupts, and if it takes none it does what `stepStage3` does. New besides the interrupts are the end of `wfi` and the
instructions that access `mie` or `mip`, which `stepStage3` reads as 0.

* **Lines.** Three signals come from outside: software (`msip`), timer (`mtip`) and external (`meip`). The model does not say
  when they change. `stepIrq` gets their values, one sample per step, so a statement for all samples covers whatever drives
  these three lines. There is no line for S-mode: a controller that sets `SEIP`, or a device that sets `SSIP` or `STIP`, is
  not covered. There is no `mtime` and `mtimecmp` here either; `Stage3Clint` adds them.
* **Registers.** `mie` with the six standard bits and `mip`, in which software writes the three bits for S-mode. The bits
  for M-mode show the lines.
* **No delegation.** `mideleg` is read-only zero, as `medeleg` is, so every interrupt goes to M-mode, and `sie` and `sip` are
  read-only zero.
* **A step is one event:** an interrupt is taken, `wfi` ends, or an instruction runs. The first two do not count as
  instructions in `mcycle` and `minstret`, so the counters do not show the time that `wfi` waits.
* **Stricter than the specification.** An enabled interrupt that is pending at the beginning of a step is always taken then, and
  `wfi` never ends without a reason. The specification lets a processor take its time and end `wfi` at any moment. A proof
  about a program that uses this strictness does not hold for every RISC-V processor.

Section numbers belong to the RISC-V privileged specification, version 20240411 (machine-level ISA 1.13).
-/

namespace PhysProofISA.Stage3Irq

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

def CSR_MIE : BitVec 12 := 0x304#12
def CSR_MIP : BitVec 12 := 0x344#12

/-- The bits of `mie` that exist: software, timer and external interrupts for S-mode (1, 5, 9) and M-mode (3, 7, 11). -/
def MIE_FIELDS : BitVec 64 := 0xAAA#64

/-- The bits of `mip` that software writes: those for S-mode. -/
def MIP_FIELDS : BitVec 64 := 0x222#64

/-- The machine with the registers for interrupts. -/
structure IrqState where
  base : Stage3State := {}
  mie  : BitVec 64 := 0#64
  /-- `SSIP`, `STIP` and `SEIP` of `mip`. -/
  soft : BitVec 64 := 0#64

/-- The lines in their places in `mip`. Bit 0 of `lines` is the software line (`MSIP`, bit 3), bit 1 the timer (`MTIP`,
    bit 7) and bit 2 the external one (`MEIP`, bit 11). -/
def lineBits (lines : BitVec 3) : BitVec 64 :=
  0#52 ++ lines.extractLsb' 2 1 ++ 0#3 ++ lines.extractLsb' 1 1 ++ 0#3 ++ lines.extractLsb' 0 1 ++ 0#3

/-- The value of `mip`. -/
def IrqState.mip (m : IrqState) (lines : BitVec 3) : BitVec 64 := m.soft ||| lineBits lines

/-- The interrupts that are pending in `mip` and enabled in `mie`. -/
def IrqState.pending (m : IrqState) (lines : BitVec 3) : BitVec 64 := m.mip lines &&& m.mie

/-- The interrupt that comes first: external, software, timer, and M-mode before S-mode (section 3.1.9). -/
def firstIrq (p : BitVec 64) : BitVec 4 :=
  if p.getLsbD 11 then 11#4 else if p.getLsbD 3 then 3#4 else if p.getLsbD 7 then 7#4 else
  if p.getLsbD 9 then 9#4 else if p.getLsbD 1 then 1#4 else 5#4

/-- Interrupts for M-mode are on in M-mode if `MIE` is set, and always in the modes below (section 3.1.6.1). -/
def irqOn (st : Stage3State) : Bool := st.privMode != PRIV_M || st.mstatus.getLsbD 3

/-- The interrupt that the machine takes now, unless it waits after `wfi`; then it wakes first. -/
def IrqState.taken (m : IrqState) (lines : BitVec 3) : Option (BitVec 4) :=
  if irqOn m.base && m.pending lines != 0#64 then some (firstIrq (m.pending lines)) else none

/-- Where the handler of an interrupt starts: at the base in `mtvec`, or in the mode Vectored 4 bytes per cause later
    (section 3.1.7). -/
def irqHandler (mtvec : BitVec 64) (code : BitVec 4) : BitVec 64 :=
  (mtvec &&& ~~~3#64) + (if mtvec.getLsbD 0 then code.zeroExtend 64 <<< 2 else 0#64)

/-- The machine takes the interrupt `code`. `mepc` has the address of the instruction that has not run yet, and bit 63 of
    `mcause` is set. The record `trapped` is only for exceptions that find no handler, and stays. -/
def enterIrq (st : Stage3State) (code : BitVec 4) : Stage3State :=
  { st with
      mepc := st.pc, mcause := 1#1 ++ 0#59 ++ code, mtval := 0#64, privMode := PRIV_M
      mstatus := mstatusTrap st.mstatus st.privMode, pc := irqHandler st.mtvec code }

/-- The word at the program counter, if it can be fetched. -/
def fetchWord (st : Stage3State) : Option (BitVec 32) :=
  match translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec with
  | .ok pa => if inDramRange pa 4 then some (readU32 st.mem pa) else none
  | _ => none

/-- An instruction that reads `csr` into `rd` and then, if `writes`, puts `new old` into it. -/
structure CsrAccess where
  rd     : BitVec 5
  csr    : BitVec 12
  writes : Bool
  new    : BitVec 64 → BitVec 64

/-- The six instructions for CSRs. -/
def csrAccessOf (st : Stage3State) : Stage3Instr → Option CsrAccess
  | .base (.csrrw rd rs1 csr)   => some ⟨rd, csr, true, fun _ => readReg3 st rs1⟩
  | .base (.csrrs rd rs1 csr)   => some ⟨rd, csr, rs1 != 0#5, fun old => old ||| readReg3 st rs1⟩
  | .base (.csrrc rd rs1 csr)   => some ⟨rd, csr, rs1 != 0#5, fun old => old &&& ~~~readReg3 st rs1⟩
  | .base (.csrrwi rd zimm csr) => some ⟨rd, csr, true, fun _ => zimm.zeroExtend 64⟩
  | .base (.csrrsi rd zimm csr) => some ⟨rd, csr, zimm != 0#5, fun old => old ||| zimm.zeroExtend 64⟩
  | .base (.csrrci rd zimm csr) => some ⟨rd, csr, zimm != 0#5, fun old => old &&& ~~~zimm.zeroExtend 64⟩
  | _ => none

/-- The next instruction accesses `mie` or `mip` and may do so. Below M-mode it is an illegal instruction, which is a matter of
    `stepStage3`. -/
def irqAccess (st : Stage3State) : Option CsrAccess :=
  match fetchWord st with
  | none => none
  | some w =>
    match csrAccessOf st (decodeStage3 w) with
    | none => none
    | some a => if st.privMode == PRIV_M && (a.csr == CSR_MIE || a.csr == CSR_MIP) then some a else none

/-- What the access `a` reads. -/
def IrqState.read (m : IrqState) (lines : BitVec 3) (a : CsrAccess) : BitVec 64 :=
  if a.csr == CSR_MIE then m.mie else m.mip lines

/-- An instruction that accesses `mie` or `mip`. -/
def IrqState.access (m : IrqState) (lines : BitVec 3) (a : CsrAccess) : IrqState where
  base := { writeReg3 { m.base with mcycle := m.base.mcycle + 1 } a.rd (m.read lines a) with pc := m.base.pc + 4#64 }
  mie  := if a.writes && a.csr == CSR_MIE then a.new (m.read lines a) &&& MIE_FIELDS else m.mie
  soft := if a.writes && a.csr == CSR_MIP then a.new (m.read lines a) &&& MIP_FIELDS else m.soft

/-- One step of the machine. `lines` are the values of the interrupt lines at its beginning. -/
def stepIrq (lines : BitVec 3) (m : IrqState) : IrqState :=
  if m.base.halted then
    -- `wfi` ends when an enabled interrupt is pending, even if interrupts are off (section 3.3.3).
    if m.pending lines == 0#64 then m else { m with base := { m.base with halted := false } }
  else match m.taken lines with
    | some code => { m with base := enterIrq m.base code }
    | none => match irqAccess m.base with
      | some a => m.access lines a
      | none => { m with base := stepStage3 m.base }

/-- `n` steps. Step `i` sees the lines `lines i`. -/
def runIrq : Nat → (Nat → BitVec 3) → IrqState → IrqState
  | 0,     _,     m => m
  | n + 1, lines, m => runIrq n (fun i => lines (i + 1)) (stepIrq (lines 0) m)

end PhysProofISA.Stage3Irq
