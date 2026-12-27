import PhysProofISA.Stage3Interrupts

/-!
# PhysProofISA.Stage3Clint — the machine with a timer that programs can set

`Stage3Interrupts` takes the software and the timer line from outside. Here both come from registers in the memory map, so that
a program can start the timer and raise a software interrupt itself. The addresses are those of the usual core-local
interruptor (CLINT): `msip` at `0x0200_0000`, `mtimecmp` at `0x0200_4000` and `mtime` at `0x0200_BFF8`. Only the external line
stays an input.

* **Time.** `mtime` runs on its own, so the model cannot compute it. `stepClint` gets the value `tick` of a free-running counter as
  a sample at the beginning of the step, as it gets the external line. `mtime` is `tick + offset`, and a store to `mtime` sets
  `offset`, so that `mtime` had the stored value at the beginning of the storing instruction. An instruction sees one value of
  `tick`. In the circuit `tick` counts clock cycles.
* **Pending.** `MTIP` is 1 while `mtime ≥ mtimecmp` as unsigned numbers, and `MSIP` is bit 0 of `msip` (sections 3.1.9 and 3.2.1).
  A store is visible to the next step.
* **Widths.** `mtimecmp` and `mtime` take aligned accesses of eight bytes and of four bytes (either half); `msip` takes aligned
  accesses of four bytes, and its bits 1 to 31 are 0. Every other access that touches these registers, an instruction fetch and a page
  table there included, is an access fault, as in `stepStage3` without the registers.
* **Protection.** An access is translated and checked by PMP like every load and store. No mode has special rights: without a PMP entry
  only M-mode reaches the registers.
* **Reset.** `mtimecmp` is all ones, which the specification leaves open, `msip` and `offset` are 0. A program that does not touch the
  registers sees the timer only when `mtime` has reached its last value.
-/

namespace PhysProofISA.Stage3Clint

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq

def MSIP_ADDR     : BitVec 64 := 0x02000000#64
def MTIMECMP_ADDR : BitVec 64 := 0x02004000#64
def MTIME_ADDR    : BitVec 64 := 0x0200BFF8#64

structure ClintState where
  irq      : IrqState := {}
  msip     : BitVec 1 := 0#1
  mtimecmp : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
  /-- `mtime` minus the free-running counter. -/
  offset   : BitVec 64 := 0#64

/-- What comes from outside at the beginning of a step: the external line and the free-running counter. -/
structure Sample where
  ext  : BitVec 1
  tick : BitVec 64

def ClintState.mtime (m : ClintState) (i : Sample) : BitVec 64 := i.tick + m.offset

/-- The three interrupt lines: external, timer, software. -/
def ClintState.lines (m : ClintState) (i : Sample) : BitVec 3 :=
  i.ext ++ BitVec.ofBool (!BitVec.ult (m.mtime i) m.mtimecmp) ++ m.msip

/-! ### Loads and stores -/

/-- A load or store of `width` bytes at `va`. A load puts its result into `rd`, extended with the sign if `signed`; a store has the
    value `val`. -/
structure DataAccess where
  acc    : MemAccess
  va     : BitVec 64
  width  : Nat
  rd     : BitVec 5 := 0#5
  signed : Bool := false
  val    : BitVec 64 := 0#64

/-- The loads and stores of four and eight bytes. -/
def dataAccessOf (st : Stage3State) : Stage3Instr → Option DataAccess
  | .base (.lw rd rs1 imm)   => some { acc := .read, va := readReg3 st rs1 + imm.signExtend 64, width := 4, rd, signed := true }
  | .base (.lwu rd rs1 imm)  => some { acc := .read, va := readReg3 st rs1 + imm.signExtend 64, width := 4, rd }
  | .base (.ld rd rs1 imm)   => some { acc := .read, va := readReg3 st rs1 + imm.signExtend 64, width := 8, rd }
  | .base (.sw rs1 rs2 imm)  => some { acc := .write, va := readReg3 st rs1 + imm.signExtend 64, width := 4, val := readReg3 st rs2 }
  | .base (.sd rs1 rs2 imm)  => some { acc := .write, va := readReg3 st rs1 + imm.signExtend 64, width := 8, val := readReg3 st rs2 }
  | _ => none

inductive ClintReg where
  | msip | mtimecmp | mtime
  deriving DecidableEq

/-- The part of a register that an access touches. -/
inductive Part where
  | whole | low | high
  deriving DecidableEq

/-- The register and its part at the physical address `pa`. -/
def clintAt (pa : BitVec 64) (width : Nat) : Option (ClintReg × Part) :=
  if width = 8 then
    if pa = MTIMECMP_ADDR then some (.mtimecmp, .whole) else if pa = MTIME_ADDR then some (.mtime, .whole) else none
  else if width = 4 then
    if pa = MSIP_ADDR then some (.msip, .low) else
    if pa = MTIMECMP_ADDR then some (.mtimecmp, .low) else if pa = MTIMECMP_ADDR + 4#64 then some (.mtimecmp, .high) else
    if pa = MTIME_ADDR then some (.mtime, .low) else if pa = MTIME_ADDR + 4#64 then some (.mtime, .high) else none
  else none

/-- What a load of the part gives if the register holds `v`. -/
def Part.load (p : Part) (signed : Bool) (v : BitVec 64) : BitVec 64 :=
  let word (w : BitVec 32) : BitVec 64 := if signed then w.signExtend 64 else w.zeroExtend 64
  match p with
  | .whole => v
  | .low   => word (v.extractLsb' 0 32)
  | .high  => word (v.extractLsb' 32 32)

/-- The register after a store of `v` to the part. -/
def Part.store (p : Part) (old v : BitVec 64) : BitVec 64 :=
  match p with
  | .whole => v
  | .low   => old.extractLsb' 32 32 ++ v.extractLsb' 0 32
  | .high  => v.extractLsb' 0 32 ++ old.extractLsb' 0 32

/-- The machine during its next instruction, as `stepStage3` counts it. -/
def running (st : Stage3State) : Stage3State := bumpWalk { st with mcycle := st.mcycle + 1 }

/-- The next instruction is a load or store that reaches a register of the timer: translation and PMP allow it. `stepStage3` would
    raise an access fault. -/
def clintAccess (st : Stage3State) : Option (DataAccess × ClintReg × Part) :=
  match fetchWord st with
  | none => none
  | some w => match dataAccessOf st (decodeStage3 w) with
    | none => none
    | some a => match translateStage3 (bumpDataWalk (running st)).dataView a.va a.width a.acc with
      | .ok pa => (clintAt pa a.width).map (a, ·)
      | _ => none

/-- The value of a register. -/
def ClintState.read (m : ClintState) (i : Sample) : ClintReg → BitVec 64
  | .msip     => m.msip.zeroExtend 64
  | .mtimecmp => m.mtimecmp
  | .mtime    => m.mtime i

/-- A store puts `v` into a register. -/
def ClintState.write (m : ClintState) (i : Sample) (v : BitVec 64) : ClintReg → ClintState
  | .msip     => { m with msip := v.extractLsb' 0 1 }
  | .mtimecmp => { m with mtimecmp := v }
  | .mtime    => { m with offset := v - i.tick }

/-- An instruction that accesses a register of the timer. -/
def ClintState.access (m : ClintState) (i : Sample) (a : DataAccess) (r : ClintReg) (p : Part) : ClintState :=
  let st := bumpDataWalk (running m.irq.base)
  let old := m.read i r
  if a.acc = .write then
    { m.write i (p.store old a.val) r with irq := { m.irq with base := { st with pc := st.pc + 4#64 } } }
  else { m with irq := { m.irq with base := { writeReg3 st a.rd (p.load a.signed old) with pc := st.pc + 4#64 } } }

/-- The machine starts an instruction: it has not stopped at `wfi`, and no interrupt comes first. -/
def ClintState.starts (m : ClintState) (i : Sample) : Bool :=
  !m.irq.base.halted && (m.irq.taken (m.lines i)).isNone

/-- One step of the machine: an interrupt, the end of `wfi`, or an instruction. -/
def stepClint (i : Sample) (m : ClintState) : ClintState :=
  match if m.starts i then clintAccess m.irq.base else none with
  | some (a, r, p) => m.access i a r p
  | none => { m with irq := stepIrq (m.lines i) m.irq }

/-- `n` steps. Step `k` sees the sample `i k`. -/
def runClint : Nat → (Nat → Sample) → ClintState → ClintState
  | 0,     _, m => m
  | n + 1, i, m => runClint n (fun k => i (k + 1)) (stepClint (i 0) m)

/-! ### What the definition says -/

/-- Without an access to the timer a step is a step of the machine with interrupt lines. -/
theorem stepClint_of_none {m : ClintState} {i : Sample} (h : clintAccess m.irq.base = none) :
    stepClint i m = { m with irq := stepIrq (m.lines i) m.irq } := by
  unfold stepClint; rw [h, ite_self]

/-- The timer line is on from `mtimecmp` on. -/
theorem lines_timer (m : ClintState) (i : Sample) :
    (m.lines i).getLsbD 1 = true ↔ m.mtimecmp.toNat ≤ (m.mtime i).toNat := by
  have : (m.lines i).getLsbD 1 = !BitVec.ult (m.mtime i) m.mtimecmp := by
    unfold ClintState.lines
    generalize (!BitVec.ult (m.mtime i) m.mtimecmp) = b
    generalize i.ext = x; generalize m.msip = y
    revert b x y; decide
  rw [this]; simp [BitVec.ult]

theorem lines_software (m : ClintState) (i : Sample) : (m.lines i).extractLsb' 0 1 = m.msip := by
  unfold ClintState.lines
  generalize (!BitVec.ult (m.mtime i) m.mtimecmp) = b
  generalize i.ext = x; generalize m.msip = y
  revert b x y; decide

/-- After a store of `v` to all of `mtime`, `mtime` is `v` plus the ticks since the store began. -/
theorem mtime_after_store (m : ClintState) (i j : Sample) (a : DataAccess) (h : a.acc = .write) :
    (m.access i a .mtime .whole).mtime j = a.val + (j.tick - i.tick) := by
  unfold ClintState.access
  simp only [h, ↓reduceIte, ClintState.write, ClintState.mtime, Part.store]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_comm j.tick, BitVec.add_assoc]

end PhysProofISA.Stage3Clint
