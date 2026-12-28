import Init

/-!
# PhysProofOS.Stage0Gate — A Lean model of the Stage-0 RV64IM program gate, with a soundness proof

`import Init` only, zero Mathlib, no `sorry`, no `native_decide`.

The proofs below are about the **Lean gate** defined in this file, not about the Rust gate that runs
on the machine (`metal/tcb/vm-isa-rv64/src/stage0_vcg.rs`). The Rust gate is unverified and is only
tested differentially against this Lean gate.

1. **`sweep`:** an executable Lean port of the untrusted Rust gate
   `metal/tcb/vm-isa-rv64/src/stage0_vcg.rs` (`emit_rv64_stage0_vcg_packed_cnf`): the same decoder,
   unsigned interval per register, forward-join table with overflow at 12 entries, counted-loop rule,
   `BGEU` fall-through refinement, memory-window check, `ECALL` with `a7 = 93` and instruction bound,
   with the same error constructors and fields. It also returns an annotation: the interval state in
   front of every instruction and the list of loops it accepted. `scripts/diff_stage0_gate.py`
   compares its verdicts with the Rust gate by hand (not run in GitHub CI). That comparison is a test,
   not a proof.
2. **`check`:** an independent checker of such an annotation. It is stricter than the Rust gate in
   **two** places:
   - the loop counter must start strictly below the loop bound (`iv.hi + 1 ≤ c` in front of the loop
     head), so Lean rejects a loop whose counter may already be at or past the bound when the loop
     starts (including an unknown start value) that the Rust gate accepts; the theorems here do not
     cover the running Rust gate for such programs;
   - the loop bound must satisfy the no-wrap margin `c + 2048 * (back - head + 1) < 2^64`.
3. **`gate`:** `sweep`, then `check` on the annotation that `sweep` returned.
4. **Semantics:** a self-contained machine model, not `PhysProofISA.Stage3Isa` and not the official
   RV64 model. Registers are natural numbers read modulo `2^64`, `x0 = 0`. `lui`, `auipc`, `addi`,
   `andi`, `slli`, `add`, `jal`, `bltu`, `bgeu` and `ecall` are exact. Every other result written to
   a register and every loaded value comes from an arbitrary oracle (`lbu` modulo 256), and so does
   the outcome of `beq`, `bne`, `blt` and `bge`. Code is fixed: stores do not change the instruction
   words. The instruction classes come from the Lean decoder `decode`, which is compared with the
   Rust decoder by the same test only.
5. **Theorems:** `check_sound` and `gate_sound`. If the Lean checker accepts (or the Lean gate
   returns `ok`), then for every initial register file and every oracle, every load and store of the
   run stays in its window (arena, MMIO only with a capability, loads also in code; never Monitor
   RAM; no store into code), and the run reaches `ECALL` with `a7 = 93` after at most `wcet`
   instructions, the `ECALL` included. The theorems assume nothing about `sweep`.

Not covered: the running Rust gate itself (including programs Rust accepts whose loop counter may
already be at or past the loop bound on entry, or unknown on entry), misaligned loads and stores
(both gates accept them, and this model has no alignment trap), PMP faults, interrupts and other
traps, the official RV64 model, and clock-cycle timing (`wcet` counts instructions, not clock
cycles).
-/

namespace PhysProofOS.Stage0Gate

/-! ### Part 1: Words, decoder, intervals -/

/-- `2^64`. -/
scoped notation "W64" => (18446744073709551616 : Nat)

/-- Interval `[lo, hi]` of an unsigned 64-bit register. -/
abbrev Itv := Nat × Nat

def topI : Itv := (0, 18446744073709551615)

def exactI (v : Nat) : Itv := (v, v)

def sext (bits x : Nat) : Int :=
  if x < 2 ^ (bits - 1) then (x : Int) else (x : Int) - ((2 ^ bits : Nat) : Int)

/-- `(imm as i64) as u64`. -/
def s64 (imm : Int) : Nat := (imm % (18446744073709551616 : Int)).toNat

inductive BrK where
  | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

/-- Decoded instruction. `load w u` is a load of `w` bytes, `u` marks `lbu`. `alu rd` is every other
register-writing ALU instruction, `priv rd` every privileged or trapping one (`rd = 0` for `ebreak`,
`mret`, `wfi`). -/
inductive Insn where
  | lui (rd : Nat) (imm : Int)
  | auipc (rd : Nat) (imm : Int)
  | jal (rd : Nat) (imm : Int)
  | jalr (rd rs1 : Nat) (imm : Int)
  | br (k : BrK) (rs1 rs2 : Nat) (imm : Int)
  | load (w : Nat) (u : Bool) (rd rs1 : Nat) (imm : Int)
  | store (w : Nat) (rs1 rs2 : Nat) (imm : Int)
  | addi (rd rs1 : Nat) (imm : Int)
  | andi (rd rs1 : Nat) (imm : Int)
  | slli (rd rs1 sh : Nat)
  | add (rd rs1 rs2 : Nat)
  | alu (rd : Nat)
  | fence
  | priv (rd : Nat)
  | ecall
  deriving DecidableEq, Repr

/-- Clean-room port of `decode.rs`. -/
def decode (w : Nat) : Option Insn :=
  if w % 4 ≠ 3 then none else
  let op := w % 128
  let rd := w / 128 % 32
  let f3 := w / 4096 % 8
  let rs1 := w / 32768 % 32
  let rs2 := w / 1048576 % 32
  let f7 := w / 33554432 % 128
  let f6 := w / 67108864 % 64
  let sh := w / 1048576 % 64
  let immI := sext 12 (w / 1048576 % 4096)
  let immS := sext 12 (w / 33554432 % 128 * 32 + w / 128 % 32)
  let immB := sext 13 (w / 2147483648 % 2 * 4096 + w / 128 % 2 * 2048 + w / 33554432 % 64 * 32 +
    w / 256 % 16 * 2)
  let immJ := sext 21 (w / 2147483648 % 2 * 1048576 + w / 4096 % 256 * 4096 + w / 1048576 % 2 * 2048 +
    w / 2097152 % 1024 * 2)
  let immU := sext 32 (w % 4294967296 / 4096 * 4096)
  if op = 0x37 then some (.lui rd immU)
  else if op = 0x17 then some (.auipc rd immU)
  else if op = 0x6f then some (.jal rd immJ)
  else if op = 0x67 then (if f3 = 0 then some (.jalr rd rs1 immI) else none)
  else if op = 0x63 then
    if f3 = 0 then some (.br .beq rs1 rs2 immB)
    else if f3 = 1 then some (.br .bne rs1 rs2 immB)
    else if f3 = 4 then some (.br .blt rs1 rs2 immB)
    else if f3 = 5 then some (.br .bge rs1 rs2 immB)
    else if f3 = 6 then some (.br .bltu rs1 rs2 immB)
    else if f3 = 7 then some (.br .bgeu rs1 rs2 immB)
    else none
  else if op = 0x03 then
    if f3 = 0 then some (.load 1 false rd rs1 immI)
    else if f3 = 1 then some (.load 2 false rd rs1 immI)
    else if f3 = 2 then some (.load 4 false rd rs1 immI)
    else if f3 = 3 then some (.load 8 false rd rs1 immI)
    else if f3 = 4 then some (.load 1 true rd rs1 immI)
    else if f3 = 5 then some (.load 2 false rd rs1 immI)
    else if f3 = 6 then some (.load 4 false rd rs1 immI)
    else none
  else if op = 0x23 then
    if f3 = 0 then some (.store 1 rs1 rs2 immS)
    else if f3 = 1 then some (.store 2 rs1 rs2 immS)
    else if f3 = 2 then some (.store 4 rs1 rs2 immS)
    else if f3 = 3 then some (.store 8 rs1 rs2 immS)
    else none
  else if op = 0x13 then
    if f3 = 0 then some (.addi rd rs1 immI)
    else if f3 = 2 ∨ f3 = 3 ∨ f3 = 4 ∨ f3 = 6 then some (.alu rd)
    else if f3 = 7 then some (.andi rd rs1 immI)
    else if f3 = 1 then (if f6 = 0 then some (.slli rd rs1 sh) else none)
    else if f6 = 0 ∨ f6 = 16 then some (.alu rd)
    else none
  else if op = 0x33 then
    if f7 = 0 ∧ f3 = 0 then some (.add rd rs1 rs2)
    else if f7 = 0 ∨ (f7 = 32 ∧ (f3 = 0 ∨ f3 = 5)) ∨ (f7 = 1 ∧ (f3 = 0 ∨ f3 = 3)) then some (.alu rd)
    else none
  else if op = 0x1b then (if f3 = 0 then some (.alu rd) else none)
  else if op = 0x3b then (if f7 = 0 ∧ f3 = 0 then some (.alu rd) else none)
  else if op = 0x0f then (if f3 = 0 ∨ f3 = 1 then some .fence else none)
  else if op = 0x73 then
    if f3 = 0 then
      if w = 0x73 then some .ecall
      else if w = 0x00100073 ∨ w = 0x30200073 ∨ w = 0x10500073 then some (.priv 0)
      else none
    else if f3 = 1 ∨ f3 = 2 ∨ f3 = 3 ∨ f3 = 5 then some (.priv rd)
    else none
  else none

/-- Destination register (`insn_dest_reg`), `0` if none. -/
def dest : Insn → Nat
  | .lui rd _ | .auipc rd _ | .jal rd _ | .jalr rd _ _ | .load _ _ rd _ _ | .addi rd _ _
  | .andi rd _ _ | .slli rd _ _ | .add rd _ _ | .alu rd | .priv rd => rd
  | _ => 0

/-- Little-endian word `i` of a byte array. -/
def wordAt (text : Array Nat) (i : Nat) : Nat :=
  text.getD (4 * i) 0 + 256 * text.getD (4 * i + 1) 0 + 65536 * text.getD (4 * i + 2) 0 +
    16777216 * text.getD (4 * i + 3) 0

/-- Header fields read by the gate (`PcbmHeader`). -/
structure Hdr where
  isa : Nat
  entry : Nat
  wcet : Nat
  caps : Nat
  arenaBase : Nat
  arenaSize : Nat
  mmioBase : Nat
  mmioSize : Nat
  deriving Repr

/-- A program as the gate sees it: header, `.text` bytes, code base and Monitor RAM window. -/
structure Prog where
  hdr : Hdr
  text : Array Nat
  codeBase : Nat
  monBase : Nat
  monSize : Nat

def Prog.n (P : Prog) : Nat := P.text.size / 4

def Prog.codeEnd (P : Prog) : Nat := P.codeBase + 4 * P.n

def hasMmio (caps : Nat) : Bool := caps &&& 12 != 0

/-- Branch or jump target index: `4 i + imm` must be a non-negative multiple of 4. -/
def tgt (i : Nat) (imm : Int) : Option Nat :=
  if 0 ≤ 4 * (i : Int) + imm ∧ (4 * (i : Int) + imm) % 4 = 0 then some ((4 * (i : Int) + imm).toNat / 4)
  else none

/-- `jal` link value. -/
def link (cb i : Nat) : Nat := (cb + 4 * i + 4) % W64

/-- `offset_u64`: `b + imm` if it stays in `[0, 2^64)`. -/
def offset (b : Nat) (imm : Int) : Option Nat :=
  if 0 ≤ (b : Int) + imm ∧ (b : Int) + imm < (W64 : Int) then some ((b : Int) + imm).toNat else none

/-- Abstract register read: `x0` is exactly `0`. -/
def rdA (A : Nat → Itv) (r : Nat) : Itv := if r = 0 then (0, 0) else A r

def upd (A : Nat → Itv) (r : Nat) (v : Itv) : Nat → Itv := fun i => if i = r then v else A i

/-- `v.wrapping_add(imm as i64 as u64)`. -/
def addImm (v : Nat) (imm : Int) : Nat := (((v : Int) + imm) % (W64 : Int)).toNat

def addiItv (b : Itv) (imm : Int) : Itv :=
  if b.1 = b.2 then exactI (addImm b.1 imm)
  else if 0 ≤ imm ∧ b.2 + imm.toNat < W64 then (b.1 + imm.toNat, b.2 + imm.toNat)
  else topI

def andiItv (b : Itv) (imm : Int) : Itv :=
  if b.1 = b.2 then exactI ((b.1 &&& s64 imm) % W64)
  else if 0 ≤ imm then (0, min (s64 imm) b.2)
  else topI

def slliItv (b : Itv) (sh : Nat) : Itv :=
  if b.1 = b.2 then exactI ((b.1 <<< (sh % 64)) % W64) else topI

def addItv (a b : Itv) : Itv :=
  if a.1 + b.1 < W64 ∧ a.2 + b.2 < W64 then (a.1 + b.1, a.2 + b.2) else topI

/-- Register update of a straight-line instruction (`step_alu_or_mem`), shared by `sweep` and `check`. -/
def aluUpd (cb i : Nat) (A : Nat → Itv) : Insn → Option (Nat × Itv)
  | .lui rd imm => some (rd, exactI (s64 imm % W64))
  | .auipc rd imm => some (rd, exactI ((cb + 4 * i + s64 imm) % W64))
  | .addi rd rs1 imm => some (rd, addiItv (rdA A rs1) imm)
  | .andi rd rs1 imm => some (rd, andiItv (rdA A rs1) imm)
  | .slli rd rs1 sh => some (rd, slliItv (rdA A rs1) sh)
  | .add rd rs1 rs2 => some (rd, addItv (rdA A rs1) (rdA A rs2))
  | .alu rd => some (rd, topI)
  | .load _ u rd _ _ => some (rd, if u then (0, 255) else topI)
  | _ => none

/-- Edge state after a branch condition `rs1 < rs2` (`BLTU` taken, `BGEU` fall-through). `none`: no
value in the intervals meets the condition, so the edge is never taken. -/
def refineO (A : Nat → Itv) (rs1 rs2 : Nat) : Option (Nat → Itv) :=
  let b := rdA A rs2
  if b.1 = b.2 then
    if b.1 = 0 then none
    else if b.1 - 1 < (rdA A rs1).1 then none
    else if rs1 = 0 then some A
    else some (upd A rs1 ((A rs1).1, min (A rs1).2 (b.1 - 1)))
  else some A

/-! ### Part 2: Executable port of the Rust sweep -/

inductive Err where
  | wrongIsa (isa : Nat)
  | unalignedTextSize (len : Nat)
  | codeMonitorOverlap
  | illegalOrPrivilegedInsn (pc word : Nat)
  | invalidControlFlowTarget (pc : Nat) (target : Int)
  | unprovedIndirectJump (pc : Nat)
  | fallthroughPastEnd
  | unboundedBackwardBranch (pc : Nat)
  | wcetBudgetExceeded (proved budget : Nat)
  | monitorVaultOverlap (pc lo hi : Nat)
  | unauthorizedMemoryWindow (pc lo hi : Nat)
  | unauthorizedEcall (pc : Nat)
  | cfgJoinTableOverflow (pc : Nat)
  | certificateRejected
  deriving DecidableEq, Repr

/-- The `Debug` text of the matching Rust `Stage0VcgError`. -/
def Err.render : Err → String
  | .wrongIsa i => s!"WrongIsa({i})"
  | .unalignedTextSize l => s!"UnalignedTextSize({l})"
  | .codeMonitorOverlap => "CodeMonitorOverlap"
  | .illegalOrPrivilegedInsn pc w => s!"IllegalOrPrivilegedInsn \{ pc: {pc}, word: {w} }"
  | .invalidControlFlowTarget pc t => s!"InvalidControlFlowTarget \{ pc: {pc}, target: {t} }"
  | .unprovedIndirectJump pc => s!"UnprovedIndirectJump \{ pc: {pc} }"
  | .fallthroughPastEnd => "FallthroughPastEnd"
  | .unboundedBackwardBranch pc => s!"UnboundedBackwardBranch \{ pc: {pc} }"
  | .wcetBudgetExceeded p b => s!"WcetBudgetExceeded \{ proved: {p}, budget: {b} }"
  | .monitorVaultOverlap pc lo hi => s!"MonitorVaultOverlap \{ pc: {pc}, lo: {lo}, hi: {hi} }"
  | .unauthorizedMemoryWindow pc lo hi => s!"UnauthorizedMemoryWindow \{ pc: {pc}, lo: {lo}, hi: {hi} }"
  | .unauthorizedEcall pc => s!"UnauthorizedEcall \{ pc: {pc} }"
  | .cfgJoinTableOverflow pc => s!"CfgJoinTableOverflow \{ pc: {pc} }"
  | .certificateRejected => "CertificateRejected"

/-- A loop accepted by the sweep: `head..=back` closed by `bltu iv, bound` with `bound = c`; the
`addi iv, iv, k` at `dom` lies on every path from `head` to `back`. -/
structure Loop where
  head : Nat
  back : Nat
  iv : Nat
  bound : Nat
  c : Nat
  dom : Nat
  deriving DecidableEq, Repr

structure RLoop where
  head : Nat
  back : Nat
  iv : Nat
  bound : Nat
  written : Nat

def ovl (a0 a1 b0 b1 : Nat) : Bool := decide (a0 < b1) && decide (b0 < a1)

def regsF (a : Array Itv) : Nat → Itv := fun r => a.getD r topI

def initRegs : Array Itv := (Array.replicate 32 topI).set! 0 (0, 0)

def joinRegs (a b : Array Itv) : Array Itv :=
  (List.range 32).toArray.map fun r =>
    if r = 0 then a.getD 0 topI
    else (min (a.getD r topI).1 (b.getD r topI).1, max (a.getD r topI).2 (b.getD r topI).2)

/-- Pending forward join: target, joined state, and whether a reachable instruction contributed. -/
abbrev Join := Nat × Array Itv × Bool

def recordJoin (js : Array Join) (t : Nat) (st : Array Itv) (r : Bool) (pc : Nat) : Except Err (Array Join) :=
  match js.findIdx? (·.1 == t) with
  | some k => pure (js.modify k fun e => (e.1, joinRegs e.2.1 st, e.2.2 || r))
  | none => if js.size ≥ 12 then throw (.cfgJoinTableOverflow pc) else pure (js.push (t, st, r))

def pendingWithin (js : Array Join) (last : Nat) : Bool := js.any (·.1 ≤ last)

def isAddiTo (iv : Nat) : Insn → Bool
  | .addi rd _ _ => rd == iv
  | _ => false

/-- `next_counted_loop`. -/
def nextLoop (text : Array Nat) (n cb frm : Nat) : Except Err (Option RLoop) := do
  for back in [frm:n] do
    match decode (wordAt text back) with
    | some (.br k rs1 rs2 imm) =>
      if 0 < imm then continue
      let (iv, bound) := if k = .bltu then (rs1, rs2) else (0, 0)
      let pc := cb + 4 * back
      let dist := imm.natAbs / 4
      if imm % 4 ≠ 0 ∨ dist > back then
        throw (.invalidControlFlowTarget pc (4 * (back : Int) + imm))
      let head := back - dist
      if iv = 0 ∨ bound = 0 ∨ iv = bound ∨ head < frm then throw (.unboundedBackwardBranch pc)
      let mut written := 0
      for i in [head:back] do
        match decode (wordAt text i) with
        | some insn =>
          let rd := dest insn
          let countsUp := match insn with
            | .addi _ r1 im => r1 == iv && decide (0 < im)
            | _ => false
          if rd = bound ∨ (rd = iv ∧ !countsUp) then throw (.unboundedBackwardBranch (cb + 4 * i))
          written := written ||| (1 <<< rd)
        | none => pure ()
      return some ⟨head, back, iv, bound, written⟩
    | _ => continue
  return none

/-- `check_mem_access`, with the Rust error values. -/
def memErr (h : Hdr) (cb ce mb me pc : Nat) (base : Itv) (imm : Int) (w : Nat) (st : Bool) :
    Option Err :=
  let err := fun lo hi => Err.unauthorizedMemoryWindow pc lo hi
  match offset base.1 imm with
  | none => some (err base.1 base.2)
  | some lo =>
  match offset base.2 imm with
  | none => some (err base.1 base.2)
  | some hb =>
  if hb + w ≥ W64 then some (err lo hb) else
  let he := hb + w
  if ovl lo he mb me then some (.monitorVaultOverlap pc lo he) else
  if st && ovl lo he cb ce then some (err lo he) else
  if h.arenaBase + h.arenaSize ≥ W64 then some (err lo he) else
  if h.arenaBase ≤ lo ∧ he ≤ h.arenaBase + h.arenaSize then none else
  if h.mmioBase + h.mmioSize ≥ W64 then some (err lo he) else
  if (hasMmio h.caps && decide (h.mmioBase ≤ lo) && decide (he ≤ h.mmioBase + h.mmioSize)) ||
     (!st && decide (cb ≤ lo) && decide (he ≤ ce)) then none
  else some (err lo he)

def memOp : Insn → Option (Nat × Int × Nat × Bool)
  | .load w _ _ rs1 imm => some (rs1, imm, w, false)
  | .store w rs1 _ imm => some (rs1, imm, w, true)
  | _ => none

structure SweepSt where
  regs : Array Itv := initRegs
  joins : Array Join := #[]
  live : Bool := true
  reach : Bool := false
  extra : Nat := 0
  terminal : Bool := false
  nl : Option RLoop := none
  ivAdv : Bool := false
  dom : Nat := 0
  limit : Nat := 0
  ann : Array (Array Itv) := #[]
  liv : Array Bool := #[]
  loops : Array Loop := #[]

def setReg (a : Array Itv) (r : Nat) (v : Itv) : Array Itv := if r = 0 then a else a.set! r v

/-- One iteration of the main loop of `emit_rv64_stage0_vcg_packed_cnf`. -/
def sweepStep (h : Hdr) (text : Array Nat) (cb mb me idx : Nat) (s0 : SweepSt) : Except Err SweepSt := do
  let len := text.size
  let n := len / 4
  let ce := cb + len
  let mut s := s0
  match s.joins.find? (·.1 == idx) with
  | some (_, inc, r) =>
    s := { s with joins := s.joins.filter (·.1 != idx) }
    s := { s with regs := if s.live then joinRegs s.regs inc else inc,
                  reach := if s.live then s.reach || r else r, live := true }
  | none => if !s.live then s := { s with regs := initRegs, live := true, reach := false }
  let pc := cb + 4 * idx
  let word := wordAt text idx
  let some insn := decode word | throw (.illegalOrPrivilegedInsn pc word)
  if let some lp := s.nl then
    if idx = lp.head then
      let b := (regsF s.regs) lp.bound
      let lim := if b.1 = b.2 then b.1 else 0
      if lim = 0 ∨ lim > h.wcet ∨ pendingWithin s.joins lp.back then
        throw (.unboundedBackwardBranch (cb + 4 * lp.back))
      let ivHi := max ((regsF s.regs) lp.iv).2 (lim - 1)
      let widened := (List.range 32).toArray.map fun r =>
        if r ≠ 0 ∧ (lp.written >>> r) % 2 = 1 then topI else (regsF s.regs) r
      s := { s with regs := widened.set! lp.iv (0, ivHi), ivAdv := false, limit := lim,
                    extra := s.extra + (lp.back - lp.head + 1) * lim }
  s := { s with terminal := false, regs := s.regs.set! 0 (0, 0) }
  s := { s with ann := s.ann.push s.regs, liv := s.liv.push s.reach }
  if let some lp := s.nl then
    if idx ≥ lp.head ∧ isAddiTo lp.iv insn ∧ !pendingWithin s.joins lp.back then
      s := { s with dom := if s.ivAdv then s.dom else idx, ivAdv := true }
  let A := regsF s.regs
  let applyAlu := fun (s : SweepSt) => match aluUpd cb idx A insn with
    | some (rd, v) => { s with regs := setReg s.regs rd v }
    | none => s
  match insn with
  | .load .. | .store .. =>
    match memOp insn with
    | some (rs1, imm, w, st) =>
      if let some e := memErr h cb ce mb me pc (rdA A rs1) imm w st then throw e
    | none => pure ()
    return applyAlu s
  | .lui .. | .auipc .. | .addi .. | .andi .. | .slli .. | .add .. | .alu _ | .fence => return applyAlu s
  | .priv _ => throw (.illegalOrPrivilegedInsn pc word)
  | .br k rs1 rs2 imm =>
    let target : Int := 4 * (idx : Int) + imm
    if target < 0 ∨ target % 4 ≠ 0 ∨ target ≥ (len : Int) then throw (.invalidControlFlowTarget pc target)
    let ti := target.toNat / 4
    if ti ≤ idx then
      match s.nl with
      | some lp =>
        if !s.ivAdv ∨ lp.back ≠ idx then throw (.unboundedBackwardBranch pc)
        s := { s with loops := s.loops.push ⟨lp.head, lp.back, lp.iv, lp.bound, s.limit, s.dom⟩ }
      | none => throw (.unboundedBackwardBranch pc)
      let nl ← nextLoop text n cb (idx + 1)
      return { s with nl := nl, ivAdv := false }
    else
      let js ← recordJoin s.joins ti s.regs s.reach pc
      s := { s with joins := js }
      if k = .bgeu then
        let b := rdA A rs2
        if b.1 = b.2 ∧ 0 < b.1 ∧ rs1 ≠ 0 then
          let p := A rs1
          s := { s with regs := s.regs.set! rs1 (min p.1 (b.1 - 1), min p.2 (b.1 - 1)) }
      return s
  | .jal rd imm =>
    let target : Int := 4 * (idx : Int) + imm
    if target < 0 ∨ target % 4 ≠ 0 ∨ target ≥ (len : Int) ∨ imm ≤ 0 then
      throw (.invalidControlFlowTarget pc target)
    s := { s with regs := setReg s.regs rd (exactI (link cb idx)) }
    let js ← recordJoin s.joins (target.toNat / 4) s.regs s.reach pc
    return { s with joins := js, live := false }
  | .jalr .. => throw (.unprovedIndirectJump pc)
  | .ecall =>
    if rdA A 17 ≠ (93, 93) then throw (.unauthorizedEcall pc)
    return { s with terminal := true, live := false }

/-- Port of `emit_rv64_stage0_vcg_packed_cnf`. On success it also returns the annotation: the state in
front of every instruction, whether a reachable instruction leads there, and the loops. -/
def sweep (h : Hdr) (text : Array Nat) (cb mb ms : Nat) :
    Except Err (Array (Array Itv) × Array Bool × List Loop) := do
  if h.isa ≠ 3 then throw (.wrongIsa h.isa)
  let len := text.size
  if len = 0 ∨ len % 4 ≠ 0 then throw (.unalignedTextSize len)
  if cb + len ≥ W64 then throw .codeMonitorOverlap
  if mb + ms ≥ W64 then throw .codeMonitorOverlap
  if ovl cb (cb + len) mb (mb + ms) then throw .codeMonitorOverlap
  let n := len / 4
  if h.entry % 4 ≠ 0 ∨ h.entry ≥ len then throw (.invalidControlFlowTarget cb h.entry)
  let js ← recordJoin #[] (h.entry / 4) initRegs true cb
  let nl ← nextLoop text n cb 0
  let mut s : SweepSt := { joins := js, nl := nl }
  for idx in [0:n] do
    s ← sweepStep h text cb mb (mb + ms) idx s
  if !s.terminal then throw .fallthroughPastEnd
  let proved := n + s.extra
  if proved > h.wcet then throw (.wcetBudgetExceeded proved h.wcet)
  return (s.ann, s.liv, s.loops.toList)

/-! ### Part 3: Certificate checker -/

def annF (ann : Array (Array Itv)) (i : Nat) : Nat → Itv :=
  fun r => if r < 32 then (ann.getD i #[]).getD r topI else topI

def topF : Nat → Itv := fun _ => topI

/-- `A ⊑ B` on `x1..x31`. -/
def leqB (A B : Nat → Itv) : Bool :=
  (List.range 32).all fun r => r == 0 || (decide ((B r).1 ≤ (A r).1) && decide ((A r).2 ≤ (B r).2))

def postAlu (cb i : Nat) (A : Nat → Itv) (insn : Insn) : Nat → Itv :=
  match aluUpd cb i A insn with
  | some (rd, v) => upd A rd v
  | none => A

def takenPost (k : BrK) (A : Nat → Itv) (rs1 rs2 : Nat) : Option (Nat → Itv) :=
  if k = .bltu then refineO A rs1 rs2 else some A

def fallPost (k : BrK) (A : Nat → Itv) (rs1 rs2 : Nat) : Option (Nat → Itv) :=
  if k = .bgeu then refineO A rs1 rs2 else some A

/-- Control-flow edges of instruction `i` with the interval state on each edge (`none`: never taken). -/
def succEdges (cb i : Nat) (A : Nat → Itv) : Insn → Option (List (Nat × Option (Nat → Itv)))
  | .jal rd imm => (tgt i imm).map fun t => [(t, some (upd A rd (exactI (link cb i))))]
  | .br k rs1 rs2 imm => (tgt i imm).map fun t => [(t, takenPost k A rs1 rs2), (i + 1, fallPost k A rs1 rs2)]
  | .ecall => some []
  | .jalr .. => none
  | .priv _ => none
  | insn => some [(i + 1, some (postAlu cb i A insn))]

/-- Window test on the byte range `[lo, he)`. -/
def windowB (P : Prog) (lo he : Nat) (st : Bool) : Bool :=
  !(decide (lo < P.monBase + P.monSize) && decide (P.monBase < he)) &&
  (!st || !(decide (lo < P.codeEnd) && decide (P.codeBase < he))) &&
  ((decide (P.hdr.arenaBase + P.hdr.arenaSize < W64) &&
    decide (P.hdr.arenaBase ≤ lo) && decide (he ≤ P.hdr.arenaBase + P.hdr.arenaSize)) ||
   (hasMmio P.hdr.caps && decide (P.hdr.mmioBase + P.hdr.mmioSize < W64) &&
    decide (P.hdr.mmioBase ≤ lo) && decide (he ≤ P.hdr.mmioBase + P.hdr.mmioSize)) ||
   (!st && decide (P.codeBase ≤ lo) && decide (he ≤ P.codeEnd)))

def memOkB (P : Prog) (base : Itv) (imm : Int) (w : Nat) (st : Bool) : Bool :=
  match offset base.1 imm, offset base.2 imm with
  | some lo, some hb => decide (hb + w < W64) && windowB P lo (hb + w) st
  | _, _ => false

def memOkI (P : Prog) (A : Nat → Itv) : Insn → Bool
  | .load w _ _ rs1 imm => memOkB P (rdA A rs1) imm w false
  | .store w rs1 _ imm => memOkB P (rdA A rs1) imm w true
  | _ => true

def isIncr (iv : Nat) : Insn → Bool
  | .addi rd rs1 imm => rd == iv && rs1 == iv && decide (0 < imm) && decide (imm ≤ 2047)
  | _ => false

/-- Loop obligations on one edge `i → t`. -/
def edgeLoopOk (L : Loop) (i t : Nat) : Bool :=
  decide ((L.head ≤ i ∧ i < L.dom → t ≤ L.dom ∨ L.back < t) ∧
    (i < L.head ∨ L.back < i → ¬(L.head < t ∧ t ≤ L.back)))

/-- Loop obligations on the instruction `i` of a body. -/
def bodyOk (L : Loop) (i : Nat) (insn : Insn) : Bool :=
  !(decide (L.head ≤ i) && decide (i < L.back)) ||
    (dest insn != L.bound && (dest insn != L.iv || isIncr L.iv insn))

def liveAt (liv : Array Bool) (i : Nat) : Bool := liv.getD i false

def checkIdx (P : Prog) (ann : Array (Array Itv)) (liv : Array Bool) (loops : List Loop) (i : Nat) : Bool :=
  !liveAt liv i ||
  match decode (wordAt P.text i) with
  | none => false
  | some insn =>
    let A := annF ann i
    memOkI P A insn &&
    (match insn with
     | .ecall => rdA A 17 == (93, 93)
     | .jal _ imm => (match tgt i imm with | some t => decide (i < t) | none => false)
     | _ => true) &&
    loops.all (fun L => bodyOk L i insn) &&
    match succEdges P.codeBase i A insn with
    | none => false
    | some es => es.all fun e =>
        decide (e.1 < P.n) && liveAt liv e.1 && (match e.2 with | some B => leqB B (annF ann e.1) | none => true) &&
        (decide (i < e.1) || loops.any fun L => L.back == i && L.head == e.1) &&
        loops.all fun L => edgeLoopOk L i e.1

def loopOk (P : Prog) (ann : Array (Array Itv)) (L : Loop) : Bool :=
  decide (L.head ≤ L.dom) && decide (L.dom < L.back) && decide (L.back < P.n) &&
  L.iv != 0 && L.bound != 0 && L.iv != L.bound &&
  (match decode (wordAt P.text L.back) with
   | some (.br .bltu r1 r2 imm) => r1 == L.iv && r2 == L.bound && tgt L.back imm == some L.head
   | _ => false) &&
  (match decode (wordAt P.text L.dom) with
   | some insn => isIncr L.iv insn
   | none => false) &&
  rdA (annF ann L.head) L.bound == (L.c, L.c) && decide (1 ≤ L.c) &&
  decide ((annF ann L.head L.iv).2 + 1 ≤ L.c) &&
  decide (L.c + 2048 * (L.back - L.head + 1) < W64) &&
  !(decide (L.head < P.hdr.entry / 4) && decide (P.hdr.entry / 4 ≤ L.back))

def loopCost : List Loop → Nat
  | [] => 0
  | L :: ls => (L.back - L.head + 1) * L.c + loopCost ls

def check (P : Prog) (ann : Array (Array Itv)) (liv : Array Bool) (loops : List Loop) : Bool :=
  decide (P.text.size % 4 = 0) &&
  decide (P.codeBase + P.text.size < W64) &&
  decide (P.monBase + P.monSize < W64) &&
  !ovl P.codeBase P.codeEnd P.monBase (P.monBase + P.monSize) &&
  decide (P.hdr.entry % 4 = 0) && decide (P.hdr.entry / 4 < P.n) && liveAt liv (P.hdr.entry / 4) &&
  leqB topF (annF ann (P.hdr.entry / 4)) &&
  (List.range P.n).all (checkIdx P ann liv loops) &&
  loops.all (loopOk P ann) &&
  loops.all (fun L => loops.all fun L' =>
    L == L' || decide (L.back < L'.head) || decide (L'.back < L.head)) &&
  decide (P.n + loopCost loops ≤ P.hdr.wcet)

/-- The Lean gate: the sweep, then the checker on its annotation. -/
def gate (P : Prog) : Except Err Unit :=
  match sweep P.hdr P.text P.codeBase P.monBase P.monSize with
  | .error e => .error e
  | .ok (ann, liv, loops) => if check P ann liv loops then .ok () else .error .certificateRejected

def gateVerdictString (isa entry wcet caps arenaBase arenaSize mmioBase mmioSize codeBase monBase monSize : Nat)
    (text : Array Nat) : String :=
  let P : Prog := ⟨⟨isa, entry, wcet, caps, arenaBase, arenaSize, mmioBase, mmioSize⟩, text, codeBase,
    monBase, monSize⟩
  match gate P with
  | .ok () => "Ok"
  | .error e => e.render

/-! ### Part 4: Machine model -/

/-- Register read: `x0 = 0`, every other register modulo `2^64`. -/
def getR (rf : Nat → Nat) (r : Nat) : Nat := if r = 0 then 0 else rf r % W64

def setR (rf : Nat → Nat) (r v : Nat) : Nat → Nat := fun i => if i = r then v else rf i

/-- Values the model does not compute: results of untracked ALU instructions and loads (`val`), and
outcomes of `beq`, `bne`, `blt`, `bge` (`br`), indexed by the step number. -/
structure Orc where
  val : Nat → Nat
  br : Nat → Bool

/-- Machine state: instruction index, register file, step number. -/
structure St where
  pc : Nat
  rf : Nat → Nat
  t : Nat

def brTaken (o : Orc) (s : St) (k : BrK) (rs1 rs2 : Nat) : Bool :=
  match k with
  | .bltu => decide (getR s.rf rs1 < getR s.rf rs2)
  | .bgeu => decide (getR s.rf rs2 ≤ getR s.rf rs1)
  | _ => o.br s.t

/-- One instruction. `none`: the machine stops (`ecall`) or faults (`jalr`, privileged, bad target). -/
def stepI (cb : Nat) (o : Orc) (s : St) : Insn → Option St
  | .lui rd imm => some ⟨s.pc + 1, setR s.rf rd (s64 imm), s.t + 1⟩
  | .auipc rd imm => some ⟨s.pc + 1, setR s.rf rd ((cb + 4 * s.pc + s64 imm) % W64), s.t + 1⟩
  | .addi rd rs1 imm => some ⟨s.pc + 1, setR s.rf rd (addImm (getR s.rf rs1) imm), s.t + 1⟩
  | .andi rd rs1 imm => some ⟨s.pc + 1, setR s.rf rd ((getR s.rf rs1 &&& s64 imm) % W64), s.t + 1⟩
  | .slli rd rs1 sh => some ⟨s.pc + 1, setR s.rf rd ((getR s.rf rs1 <<< (sh % 64)) % W64), s.t + 1⟩
  | .add rd rs1 rs2 => some ⟨s.pc + 1, setR s.rf rd ((getR s.rf rs1 + getR s.rf rs2) % W64), s.t + 1⟩
  | .alu rd => some ⟨s.pc + 1, setR s.rf rd (o.val s.t), s.t + 1⟩
  | .load _ u rd _ _ => some ⟨s.pc + 1, setR s.rf rd (if u then o.val s.t % 256 else o.val s.t), s.t + 1⟩
  | .store .. => some ⟨s.pc + 1, s.rf, s.t + 1⟩
  | .fence => some ⟨s.pc + 1, s.rf, s.t + 1⟩
  | .jal rd imm => (tgt s.pc imm).map fun t => ⟨t, setR s.rf rd (link cb s.pc), s.t + 1⟩
  | .br k rs1 rs2 imm => (tgt s.pc imm).map fun t =>
      ⟨if brTaken o s k rs1 rs2 then t else s.pc + 1, s.rf, s.t + 1⟩
  | .jalr .. => none
  | .priv _ => none
  | .ecall => none

def step (P : Prog) (o : Orc) (s : St) : Option St :=
  if s.pc < P.n then (decode (wordAt P.text s.pc)).bind (stepI P.codeBase o s) else none

/-- `run P o s k`: the state after `k` instructions, if the machine has not stopped before. -/
def run (P : Prog) (o : Orc) : St → Nat → Option St
  | s, 0 => some s
  | s, k + 1 => (step P o s).bind fun s' => run P o s' k

/-- The memory access of the next instruction: address, width, store. -/
def accessOf (P : Prog) (s : St) : Option (Nat × Nat × Bool) :=
  if s.pc < P.n then
    match decode (wordAt P.text s.pc) with
    | some (.load w _ _ rs1 imm) => some (addImm (getR s.rf rs1) imm, w, false)
    | some (.store w rs1 _ imm) => some (addImm (getR s.rf rs1) imm, w, true)
    | _ => none
  else none

/-- The bytes `[a, a + w)` stay below `2^64`, miss Monitor RAM, miss the code if written, and lie in
the arena, in the MMIO window (only with a capability), or, for a load, in the code. -/
def windowOk (P : Prog) (a w : Nat) (st : Bool) : Prop :=
  a + w < W64 ∧
  ¬(a < P.monBase + P.monSize ∧ P.monBase < a + w) ∧
  (st = true → ¬(a < P.codeEnd ∧ P.codeBase < a + w)) ∧
  ((P.hdr.arenaBase ≤ a ∧ a + w ≤ P.hdr.arenaBase + P.hdr.arenaSize) ∨
   (hasMmio P.hdr.caps = true ∧ P.hdr.mmioBase ≤ a ∧ a + w ≤ P.hdr.mmioBase + P.hdr.mmioSize) ∨
   (st = false ∧ P.codeBase ≤ a ∧ a + w ≤ P.codeEnd))

def memSafe (P : Prog) (s : St) : Prop :=
  ∀ a w st, accessOf P s = some (a, w, st) → windowOk P a w st

/-- The next instruction is the authorised exit: `ecall` with `a7 = 93`. -/
def isExit (P : Prog) (s : St) : Prop :=
  s.pc < P.n ∧ decode (wordAt P.text s.pc) = some .ecall ∧ getR s.rf 17 = 93

/-! ### Part 5: Soundness of the interval transfer and memory check -/

/-- Concretisation: every register `x1..` lies in its interval. -/
def inG (A : Nat → Itv) (rf : Nat → Nat) : Prop :=
  ∀ r, 0 < r → (A r).1 ≤ getR rf r ∧ getR rf r ≤ (A r).2

theorem getR_lt (rf : Nat → Nat) (r : Nat) : getR rf r < W64 := by
  unfold getR; split <;> omega

theorem getR_setR (rf : Nat → Nat) (r v x : Nat) (hx : x ≠ 0) :
    getR (setR rf r v) x = if x = r then v % W64 else getR rf x := by
  by_cases h : x = r
  · subst h; simp [getR, setR, hx]
  · simp [getR, setR, hx, h]

theorem top_sound {x : Nat} (hx : x < W64) : topI.1 ≤ x ∧ x ≤ topI.2 := by
  simp only [topI]; omega

theorem inG_top (rf : Nat → Nat) : inG topF rf :=
  fun r _ => top_sound (getR_lt rf r)

theorem inG_rdA {A : Nat → Itv} {rf : Nat → Nat} (h : inG A rf) (r : Nat) :
    (rdA A r).1 ≤ getR rf r ∧ getR rf r ≤ (rdA A r).2 := by
  by_cases hr : r = 0
  · subst hr; simp [rdA, getR]
  · simp only [rdA, hr, ite_false]; exact h r (by omega)

theorem inG_set {A : Nat → Itv} {rf : Nat → Nat} (h : inG A rf) (rd v : Nat) (iv : Itv)
    (hv : rd ≠ 0 → iv.1 ≤ v % W64 ∧ v % W64 ≤ iv.2) : inG (upd A rd iv) (setR rf rd v) := by
  intro r hr
  have hr0 : r ≠ 0 := by omega
  rw [getR_setR _ _ _ _ hr0]
  by_cases hrd : r = rd
  · subst hrd; simp only [upd, ite_true]; exact hv hr0
  · simp only [upd, hrd, ite_false]; exact h r hr

theorem inG_upd {A : Nat → Itv} {rf : Nat → Nat} (h : inG A rf) (r : Nat) (iv : Itv)
    (hv : r ≠ 0 → iv.1 ≤ getR rf r ∧ getR rf r ≤ iv.2) : inG (upd A r iv) rf := by
  intro x hx
  by_cases hxr : x = r
  · subst hxr; simp only [upd, ite_true]; exact hv (by omega)
  · simp only [upd, hxr, ite_false]; exact h x hx

theorem inG_of_leqB_annF {A : Nat → Itv} {ann : Array (Array Itv)} {t : Nat} {rf : Nat → Nat}
    (hA : inG A rf) (hle : leqB A (annF ann t) = true) : inG (annF ann t) rf := by
  intro r hr
  by_cases h32 : r < 32
  · simp only [leqB, List.all_eq_true] at hle
    have hmem : r ∈ List.range 32 := List.mem_range.2 h32
    have hrle := hle r hmem
    have hr0 : (r == 0) = false := by simp; omega
    simp only [hr0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hrle
    have := hA r hr
    omega
  · simp only [annF, h32, ite_false]
    exact top_sound (getR_lt rf r)

theorem addImm_lt (v : Nat) (imm : Int) : addImm v imm < W64 := by
  unfold addImm; omega

theorem addiItv_sound {b : Itv} {v : Nat} (h1 : b.1 ≤ v) (h2 : v ≤ b.2) (imm : Int) :
    (addiItv b imm).1 ≤ addImm v imm ∧ addImm v imm ≤ (addiItv b imm).2 := by
  unfold addiItv
  split
  · have hv : v = b.1 := by omega
    subst hv; simp [exactI]
  · split
    · dsimp only; unfold addImm; omega
    · exact top_sound (addImm_lt _ _)

theorem andiItv_sound {b : Itv} {v : Nat} (h1 : b.1 ≤ v) (h2 : v ≤ b.2) (imm : Int) :
    (andiItv b imm).1 ≤ (v &&& s64 imm) % W64 ∧ (v &&& s64 imm) % W64 ≤ (andiItv b imm).2 := by
  unfold andiItv
  split
  · have hv : v = b.1 := by omega
    subst hv; simp [exactI]
  · split
    · dsimp only
      have h3 : v &&& s64 imm ≤ s64 imm := Nat.and_le_right
      have h4 : v &&& s64 imm ≤ v := Nat.and_le_left
      have h5 : (v &&& s64 imm) % W64 ≤ v &&& s64 imm := Nat.mod_le _ _
      omega
    · exact top_sound (Nat.mod_lt _ (by omega))

theorem slliItv_sound {b : Itv} {v : Nat} (h1 : b.1 ≤ v) (h2 : v ≤ b.2) (sh : Nat) :
    (slliItv b sh).1 ≤ (v <<< (sh % 64)) % W64 ∧ (v <<< (sh % 64)) % W64 ≤ (slliItv b sh).2 := by
  unfold slliItv
  split
  · have hv : v = b.1 := by omega
    subst hv; simp [exactI]
  · exact top_sound (Nat.mod_lt _ (by omega))

theorem addItv_sound {a b : Itv} {v w : Nat} (h1 : a.1 ≤ v) (h2 : v ≤ a.2) (h3 : b.1 ≤ w)
    (h4 : w ≤ b.2) :
    (addItv a b).1 ≤ (v + w) % W64 ∧ (v + w) % W64 ≤ (addItv a b).2 := by
  unfold addItv
  split
  · dsimp only; omega
  · exact top_sound (Nat.mod_lt _ (by omega))

theorem postAlu_sound {cb : Nat} {o : Orc} {s s' : St} {insn : Insn} {A : Nat → Itv}
    (hA : inG A s.rf) (hs : stepI cb o s insn = some s')
    (hn : ∀ rd imm, insn ≠ .jal rd imm) (hb : ∀ k r1 r2 imm, insn ≠ .br k r1 r2 imm) :
    s'.pc = s.pc + 1 ∧ inG (postAlu cb s.pc A insn) s'.rf := by
  have g1 := fun r => inG_rdA hA r
  cases insn with
  | lui rd imm =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    refine ⟨rfl, inG_set hA _ _ _ fun _ => ?_⟩
    simp [exactI]
  | auipc rd imm =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    refine ⟨rfl, inG_set hA _ _ _ fun _ => ?_⟩
    simp [exactI]
  | addi rd rs1 imm =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    refine ⟨rfl, inG_set hA _ _ _ fun _ => ?_⟩
    rw [Nat.mod_eq_of_lt (addImm_lt _ _)]
    exact addiItv_sound (g1 rs1).1 (g1 rs1).2 imm
  | andi rd rs1 imm =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    refine ⟨rfl, inG_set hA _ _ _ fun _ => ?_⟩
    rw [Nat.mod_mod]
    exact andiItv_sound (g1 rs1).1 (g1 rs1).2 imm
  | slli rd rs1 sh =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    refine ⟨rfl, inG_set hA _ _ _ fun _ => ?_⟩
    rw [Nat.mod_mod]
    exact slliItv_sound (g1 rs1).1 (g1 rs1).2 sh
  | add rd rs1 rs2 =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    refine ⟨rfl, inG_set hA _ _ _ fun _ => ?_⟩
    rw [Nat.mod_mod]
    exact addItv_sound (g1 rs1).1 (g1 rs1).2 (g1 rs2).1 (g1 rs2).2
  | alu rd =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    exact ⟨rfl, inG_set hA _ _ _ fun _ => top_sound (Nat.mod_lt _ (by omega))⟩
  | load w u rd rs1 imm =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    refine ⟨rfl, inG_set hA _ _ _ fun _ => ?_⟩
    cases u
    · exact top_sound (Nat.mod_lt _ (by omega))
    · simp only [ite_true]; omega
  | store w rs1 rs2 imm =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    exact ⟨rfl, hA⟩
  | fence =>
    simp only [stepI, Option.some.injEq] at hs; subst hs
    exact ⟨rfl, hA⟩
  | jal rd imm => exact absurd rfl (hn rd imm)
  | br k r1 r2 imm => exact absurd rfl (hb k r1 r2 imm)
  | jalr rd rs1 imm => simp [stepI] at hs
  | priv rd => simp [stepI] at hs
  | ecall => simp [stepI] at hs

theorem refineO_sound {A : Nat → Itv} {rf : Nat → Nat} (hA : inG A rf) {rs1 rs2 : Nat}
    (hlt : getR rf rs1 < getR rf rs2) : ∃ B, refineO A rs1 rs2 = some B ∧ inG B rf := by
  have g1 := inG_rdA hA rs1
  have g2 := inG_rdA hA rs2
  unfold refineO
  dsimp only
  split
  · split
    · omega
    · split
      · omega
      · split
        · exact ⟨A, rfl, hA⟩
        · refine ⟨_, rfl, inG_upd hA _ _ fun h0 => ?_⟩
          simp only [rdA, h0, ite_false] at g1
          dsimp only; omega
  · exact ⟨A, rfl, hA⟩

theorem edge_sound {cb : Nat} {o : Orc} {s s' : St} {insn : Insn} {A : Nat → Itv}
    {es : List (Nat × Option (Nat → Itv))} (hA : inG A s.rf)
    (hs : stepI cb o s insn = some s') (he : succEdges cb s.pc A insn = some es) :
    ∃ B, (s'.pc, some B) ∈ es ∧ inG B s'.rf := by
  cases insn with
  | jal rd imm =>
    simp only [stepI, Option.map_eq_some_iff] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    simp only [succEdges, ht, Option.map_some, Option.some.injEq] at he
    subst he
    refine ⟨_, List.mem_singleton.2 rfl, inG_set hA _ _ _ fun _ => ?_⟩
    simp [exactI, link]
  | br k r1 r2 imm =>
    simp only [stepI, Option.map_eq_some_iff] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    simp only [succEdges, ht, Option.map_some, Option.some.injEq] at he
    subst he
    dsimp only
    split
    · rename_i htk
      cases k with
      | bltu =>
        simp only [brTaken, decide_eq_true_eq] at htk
        obtain ⟨B, hB, hBg⟩ := refineO_sound hA htk
        exact ⟨B, by simp [takenPost, hB], hBg⟩
      | beq => exact ⟨A, by simp [takenPost], hA⟩
      | bne => exact ⟨A, by simp [takenPost], hA⟩
      | blt => exact ⟨A, by simp [takenPost], hA⟩
      | bge => exact ⟨A, by simp [takenPost], hA⟩
      | bgeu => exact ⟨A, by simp [takenPost], hA⟩
    · rename_i htk
      cases k with
      | bgeu =>
        simp only [brTaken, decide_eq_true_eq] at htk
        have hlt : getR s.rf r1 < getR s.rf r2 := by omega
        obtain ⟨B, hB, hBg⟩ := refineO_sound hA hlt
        exact ⟨B, by simp [fallPost, hB], hBg⟩
      | beq => exact ⟨A, by simp [fallPost], hA⟩
      | bne => exact ⟨A, by simp [fallPost], hA⟩
      | blt => exact ⟨A, by simp [fallPost], hA⟩
      | bge => exact ⟨A, by simp [fallPost], hA⟩
      | bltu => exact ⟨A, by simp [fallPost], hA⟩
  | ecall => simp [stepI] at hs
  | jalr rd rs1 imm => simp [stepI] at hs
  | priv rd => simp [stepI] at hs
  | lui rd imm =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | auipc rd imm =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | addi rd rs1 imm =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | andi rd rs1 imm =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | slli rd rs1 sh =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | add rd rs1 rs2 =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | alu rd =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | load w u rd rs1 imm =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | store w rs1 rs2 imm =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩
  | fence =>
    obtain ⟨h1, h2⟩ := postAlu_sound hA hs (by simp) (by simp)
    simp only [succEdges, Option.some.injEq] at he; subst he
    exact ⟨_, by simp [h1], h2⟩

theorem memOkB_sound {P : Prog} {base : Itv} {v : Nat} {imm : Int} {w : Nat} {st : Bool}
    (h1 : base.1 ≤ v) (h2 : v ≤ base.2) (hm : memOkB P base imm w st = true) :
    windowOk P (addImm v imm) w st := by
  unfold memOkB at hm
  cases ho1 : offset base.1 imm with
  | none => simp [ho1] at hm
  | some lo =>
    cases ho2 : offset base.2 imm with
    | none => simp [ho1, ho2] at hm
    | some hb =>
      simp only [ho1, ho2, Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨hw64, hwin⟩ := hm
      unfold offset at ho1 ho2
      split at ho1 <;> simp at ho1
      split at ho2 <;> simp at ho2
      have ha : lo ≤ addImm v imm ∧ addImm v imm ≤ hb := by unfold addImm; omega
      unfold windowB at hwin
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at hwin
      unfold windowOk
      refine ⟨by omega, ?_, ?_, ?_⟩
      · omega
      · intro hst; subst hst
        rcases hwin.1.2 with h | h | h
        · simp at h
        · omega
        · omega
      · rcases hwin.2 with (⟨⟨_, h3⟩, h4⟩ | ⟨⟨⟨hc, _⟩, h3⟩, h4⟩) | ⟨⟨hst, h3⟩, h4⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨hc, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by cases st <;> simp_all, by omega, by omega⟩)

theorem memOkI_sound {P : Prog} {A : Nat → Itv} {s : St} {insn : Insn}
    (hA : inG A s.rf) (hdec : decode (wordAt P.text s.pc) = some insn)
    (hm : memOkI P A insn = true) : memSafe P s := by
  intro a w st hacc
  unfold accessOf at hacc
  split at hacc
  · rw [hdec] at hacc
    cases insn with
    | load w' u rd rs1 imm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl, rfl⟩ := hacc
      have g := inG_rdA hA rs1
      exact memOkB_sound g.1 g.2 hm
    | store w' rs1 rs2 imm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl, rfl⟩ := hacc
      have g := inG_rdA hA rs1
      exact memOkB_sound g.1 g.2 hm
    | _ => simp at hacc
  · simp at hacc

/-! ### Part 6: Loop invariant, potential function, and headline soundness theorems -/

theorem stepI_reg_unmodified {cb : Nat} {o : Orc} {s s' : St} {insn : Insn} {r : Nat}
    (hs : stepI cb o s insn = some s') (hr : dest insn ≠ r) : getR s'.rf r = getR s.rf r := by
  by_cases hr0 : r = 0
  · subst hr0; simp [getR]
  · cases insn <;> simp only [stepI, dest, Option.some.injEq, Option.map_eq_some_iff] at hs hr
    all_goals first
      | (subst hs; rw [getR_setR _ _ _ _ hr0]; simp [Ne.symm hr])
      | (subst hs; rfl)
      | (obtain ⟨t, _, rfl⟩ := hs; rw [getR_setR _ _ _ _ hr0]; simp [Ne.symm hr])
      | (obtain ⟨t, _, rfl⟩ := hs; rfl)
      | simp at hs

theorem stepI_exists_of_succEdges {cb : Nat} {o : Orc} {s : St} {insn : Insn} {A : Nat → Itv}
    {es : List (Nat × Option (Nat → Itv))} (he : succEdges cb s.pc A insn = some es)
    (hne : insn ≠ .ecall) : ∃ s', stepI cb o s insn = some s' := by
  cases insn with
  | ecall => exact absurd rfl hne
  | jalr rd rs1 imm => simp [succEdges] at he
  | priv rd => simp [succEdges] at he
  | jal rd imm =>
    simp only [succEdges, Option.map_eq_some_iff] at he
    obtain ⟨t, ht, _⟩ := he
    exact ⟨⟨t, setR s.rf rd (link cb s.pc), s.t + 1⟩, by simp [stepI, ht]⟩
  | br k rs1 rs2 imm =>
    simp only [succEdges, Option.map_eq_some_iff] at he
    obtain ⟨t, ht, _⟩ := he
    exact ⟨⟨if brTaken o s k rs1 rs2 then t else s.pc + 1, s.rf, s.t + 1⟩, by simp [stepI, ht]⟩
  | _ => exact ⟨_, rfl⟩

/-- Per-loop remaining iterations in the termination potential. -/
def loopRem (L : Loop) (s : St) : Nat :=
  if s.pc < L.head then L.c
  else if L.back < s.pc then 0
  else L.c - getR s.rf L.iv - if s.pc ≤ L.dom then 1 else 0

def loopPot : List Loop → St → Nat
  | [], _ => 0
  | L :: ls, s => (L.back - L.head + 1) * loopRem L s + loopPot ls s

/-- Termination potential: decreases by at least 1 on every non-`ecall` step, and starts at most
`P.hdr.wcet`. -/
def pot (P : Prog) (loops : List Loop) (s : St) : Nat :=
  (P.n - s.pc) + loopPot loops s

theorem loopRem_le_c (L : Loop) (s : St) : loopRem L s ≤ L.c := by
  unfold loopRem
  split
  · omega
  · split <;> omega

theorem loopPot_le_cost (loops : List Loop) (s : St) : loopPot loops s ≤ loopCost loops := by
  induction loops with
  | nil => simp [loopPot, loopCost]
  | cons L ls ih =>
    simp only [loopPot, loopCost]
    have h1 := loopRem_le_c L s
    have h2 : (L.back - L.head + 1) * loopRem L s ≤ (L.back - L.head + 1) * L.c :=
      Nat.mul_le_mul_left _ h1
    omega

/-- In-body invariant: while `pc` is inside a registered loop, `bound = c` and `iv` has not wrapped. -/
def bodyInv (loops : List Loop) (s : St) : Prop :=
  ∀ L ∈ loops, L.head ≤ s.pc → s.pc ≤ L.back →
    getR s.rf L.bound = L.c ∧ getR s.rf L.iv + 1 ≤ L.c + 2047 * (s.pc - L.head)

/-- State invariant maintained along every run of a checked program. -/
def inv (P : Prog) (ann : Array (Array Itv)) (liv : Array Bool) (loops : List Loop) (s : St) : Prop :=
  s.pc < P.n ∧ liveAt liv s.pc = true ∧ inG (annF ann s.pc) s.rf ∧ bodyInv loops s

/-- Unpacked facts from `check P ann liv loops = true`. -/
structure Checked (P : Prog) (ann : Array (Array Itv)) (liv : Array Bool) (loops : List Loop) : Prop where
  entryMod : P.hdr.entry % 4 = 0
  entryLt : P.hdr.entry / 4 < P.n
  entryLive : liveAt liv (P.hdr.entry / 4) = true
  entryLeq : leqB topF (annF ann (P.hdr.entry / 4)) = true
  idxOk : ∀ i, i < P.n → checkIdx P ann liv loops i = true
  loopsOk : ∀ L ∈ loops, loopOk P ann L = true
  disj : ∀ L ∈ loops, ∀ L' ∈ loops, L = L' ∨ L.back < L'.head ∨ L'.back < L.head
  wcet : P.n + loopCost loops ≤ P.hdr.wcet

theorem checked_of_check {P : Prog} {ann : Array (Array Itv)} {liv : Array Bool} {loops : List Loop}
    (h : check P ann liv loops = true) : Checked P ann liv loops := by
  unfold check at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, fun L hL L' hL' => by
      rcases h.1.2 L hL L' hL' with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3), h.2⟩

/-- Unpacked facts from `loopOk P ann L = true`. -/
structure LoopProps (P : Prog) (ann : Array (Array Itv)) (L : Loop) : Prop where
  headDom : L.head ≤ L.dom
  domBack : L.dom < L.back
  backLt : L.back < P.n
  ivNz : L.iv ≠ 0
  boundNz : L.bound ≠ 0
  ivNeBound : L.iv ≠ L.bound
  backInsn : ∃ imm, decode (wordAt P.text L.back) = some (.br .bltu L.iv L.bound imm) ∧
    tgt L.back imm = some L.head
  domInsn : ∃ imm, decode (wordAt P.text L.dom) = some (.addi L.iv L.iv imm) ∧ 0 < imm ∧ imm ≤ 2047
  boundExact : rdA (annF ann L.head) L.bound = (L.c, L.c)
  cPos : 1 ≤ L.c
  ivInit : (annF ann L.head L.iv).2 + 1 ≤ L.c
  noWrap : L.c + 2048 * (L.back - L.head + 1) < W64
  entryNotInside : ¬(L.head < P.hdr.entry / 4 ∧ P.hdr.entry / 4 ≤ L.back)

theorem loopProps_of_ok {P : Prog} {ann : Array (Array Itv)} {L : Loop}
    (h : loopOk P ann L = true) : LoopProps P ann L := by
  unfold loopOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  have hb : ∃ imm, decode (wordAt P.text L.back) = some (.br .bltu L.iv L.bound imm) ∧
      tgt L.back imm = some L.head := by
    cases hd : decode (wordAt P.text L.back) with
    | none => simp [hd] at h7
    | some insn =>
      cases insn with
      | br k r1 r2 imm =>
        cases k with
        | bltu =>
          simp only [hd, Bool.and_eq_true, beq_iff_eq] at h7
          obtain ⟨⟨rfl, rfl⟩, ht⟩ := h7
          exact ⟨imm, rfl, ht⟩
        | _ => simp [hd] at h7
      | _ => simp [hd] at h7
  have hd : ∃ imm, decode (wordAt P.text L.dom) = some (.addi L.iv L.iv imm) ∧ 0 < imm ∧ imm ≤ 2047 := by
    cases hdd : decode (wordAt P.text L.dom) with
    | none => simp [hdd] at h8
    | some insn =>
      cases insn with
      | addi rd rs1 imm =>
        simp only [hdd, isIncr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h8
        obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, hle⟩ := h8
        exact ⟨imm, rfl, hpos, hle⟩
      | _ => simp [hdd, isIncr] at h8
  exact ⟨h1, h2, h3, h4, h5, h6, hb, hd, h9, h10, h11, h12, by omega⟩

theorem inv_init {P : Prog} {ann : Array (Array Itv)} {liv : Array Bool} {loops : List Loop}
    (hc : Checked P ann liv loops) (rf0 : Nat → Nat) :
    inv P ann liv loops ⟨P.hdr.entry / 4, rf0, 0⟩ := by
  have hg : inG (annF ann (P.hdr.entry / 4)) rf0 :=
    inG_of_leqB_annF (inG_top rf0) hc.entryLeq
  refine ⟨hc.entryLt, hc.entryLive, hg, ?_⟩
  intro L hL hge hle
  dsimp only at hge hle ⊢
  have lp := loopProps_of_ok (hc.loopsOk L hL)
  have heq : P.hdr.entry / 4 = L.head := by have := lp.entryNotInside; omega
  rw [heq] at hg
  have gb := inG_rdA hg L.bound
  rw [lp.boundExact] at gb
  have gi := hg L.iv (by have := lp.ivNz; omega)
  exact ⟨by omega, by have := lp.ivInit; omega⟩

theorem inv_memSafe {P : Prog} {ann : Array (Array Itv)} {liv : Array Bool} {loops : List Loop}
    {s : St} (hc : Checked P ann liv loops) (hi : inv P ann liv loops s) : memSafe P s := by
  have hci := hc.idxOk s.pc hi.1
  unfold checkIdx at hci
  simp only [hi.2.1, Bool.not_true, Bool.false_or] at hci
  cases hd : decode (wordAt P.text s.pc) with
  | none => simp [hd] at hci
  | some insn =>
    simp only [hd, Bool.and_eq_true] at hci
    exact memOkI_sound hi.2.2.1 hd hci.1.1.1

theorem stepI_incr {cb : Nat} {o : Orc} {s s' : St} {L : Loop} {imm : Int}
    (hsI : stepI cb o s (.addi L.iv L.iv imm) = some s')
    (hpos : 0 < imm) (himm : imm ≤ 2047) (hnz : L.iv ≠ 0)
    (hnw : getR s.rf L.iv + imm.toNat < W64) :
    s'.pc = s.pc + 1 ∧ getR s'.rf L.iv = getR s.rf L.iv + imm.toNat := by
  simp only [stepI, Option.some.injEq] at hsI
  have hpc : s'.pc = s.pc + 1 := by rw [← hsI]
  have hrf : s'.rf = setR s.rf L.iv (addImm (getR s.rf L.iv) imm) := by rw [← hsI]
  refine ⟨hpc, ?_⟩
  rw [hrf, getR_setR _ _ _ _ hnz]
  simp only [ite_true, Nat.mod_eq_of_lt (addImm_lt _ _)]
  unfold addImm; omega

theorem loopPot_mono {loops : List Loop} {s s' : St}
    (h : ∀ L ∈ loops, loopRem L s' ≤ loopRem L s) : loopPot loops s' ≤ loopPot loops s := by
  induction loops with
  | nil => simp [loopPot]
  | cons L ls ih =>
    simp only [loopPot]
    have h1 := Nat.mul_le_mul_left (L.back - L.head + 1) (h L (List.mem_cons_self ..))
    have h2 := ih (fun L' hL' => h L' (List.mem_cons_of_mem _ hL'))
    omega

theorem loopPot_drop {loops : List Loop} {L0 : Loop} {s s' : St}
    (hL0 : L0 ∈ loops)
    (hdrop : loopRem L0 s' + 1 = loopRem L0 s)
    (hother : ∀ L ∈ loops, L ≠ L0 → loopRem L s' = loopRem L s) :
    loopPot loops s' + (L0.back - L0.head + 1) ≤ loopPot loops s := by
  induction loops with
  | nil => cases hL0
  | cons L ls ih =>
    simp only [loopPot]
    by_cases hEq : L = L0
    · subst hEq
      have hrest : loopPot ls s' ≤ loopPot ls s := loopPot_mono fun L' hL' => by
        by_cases hE : L' = L
        · subst hE; omega
        · rw [hother L' (List.mem_cons_of_mem _ hL') hE]; exact Nat.le_refl _
      have hm : (L.back - L.head + 1) * loopRem L s' + (L.back - L.head + 1) =
          (L.back - L.head + 1) * loopRem L s := by
        rw [← hdrop, Nat.mul_succ]
      omega
    · have hL0' : L0 ∈ ls := by
        rcases List.mem_cons.1 hL0 with rfl | h
        · exact absurd rfl hEq
        · exact h
      have h1 := hother L (List.mem_cons_self ..) hEq
      have h2 := ih hL0' (fun x hx => hother x (List.mem_cons_of_mem _ hx))
      rw [h1]; omega

theorem inv_step {P : Prog} {ann : Array (Array Itv)} {liv : Array Bool} {loops : List Loop}
    {o : Orc} {s : St} (hc : Checked P ann liv loops) (hi : inv P ann liv loops s) :
    isExit P s ∨ ∃ s', step P o s = some s' ∧ inv P ann liv loops s' ∧
      pot P loops s' + 1 ≤ pot P loops s := by
  obtain ⟨hpc, hliv, hG, hB⟩ := hi
  have hci := hc.idxOk s.pc hpc
  unfold checkIdx at hci
  simp only [hliv, Bool.not_true, Bool.false_or] at hci
  cases hd : decode (wordAt P.text s.pc) with
  | none => simp [hd] at hci
  | some insn =>
    simp only [hd] at hci
    by_cases hecall : insn = .ecall
    · subst hecall
      simp only [Bool.and_eq_true, beq_iff_eq] at hci
      have ga := inG_rdA hG 17
      rw [hci.1.1.2] at ga
      exact Or.inl ⟨hpc, hd, by omega⟩
    · right
      simp only [Bool.and_eq_true] at hci
      obtain ⟨⟨⟨_, _⟩, hbody⟩, hsucc⟩ := hci
      cases hes : succEdges P.codeBase s.pc (annF ann s.pc) insn with
      | none => simp [hes] at hsucc
      | some es =>
        simp only [hes, List.all_eq_true] at hsucc
        obtain ⟨s', hsI⟩ := stepI_exists_of_succEdges (o := o) hes hecall
        have hstep : step P o s = some s' := by simp [step, hpc, hd, hsI]
        obtain ⟨B, hmem, hGB⟩ := edge_sound hG hsI hes
        have hedge := hsucc (s'.pc, some B) hmem
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.all_eq_true, beq_iff_eq] at hedge
        obtain ⟨⟨⟨⟨hs'lt, hs'liv⟩, hleq⟩, hdir⟩, heloop⟩ := hedge
        have hGs' : inG (annF ann s'.pc) s'.rf := inG_of_leqB_annF hGB hleq
        have hBs' : bodyInv loops s' := by
          intro L hL hge hle
          have lp := loopProps_of_ok (hc.loopsOk L hL)
          by_cases hhead : s'.pc = L.head
          · rw [hhead] at hGs'
            have gb := inG_rdA hGs' L.bound
            rw [lp.boundExact] at gb
            have gi := hGs' L.iv (by have := lp.ivNz; omega)
            exact ⟨by omega, by have := lp.ivInit; omega⟩
          · have heL := heloop L hL
            simp only [edgeLoopOk, decide_eq_true_eq] at heL
            have hin : L.head ≤ s.pc ∧ s.pc ≤ L.back := by
              by_cases h1 : s.pc < L.head ∨ L.back < s.pc
              · exact absurd ⟨by omega, hle⟩ (heL.2 h1)
              · omega
            have hfwd : s.pc < s'.pc := by
              rcases hdir with hlt | ⟨L', hL', hbk, hhd⟩
              · exact hlt
              · rcases hc.disj L hL L' hL' with rfl | hd1 | hd2
                · exact absurd hhd.symm hhead
                · omega
                · omega
            have hslt : s.pc < L.back := by omega
            have hbi := hB L hL hin.1 hin.2
            simp only [List.all_eq_true] at hbody
            have hbo := hbody L hL
            simp only [bodyOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              Bool.and_eq_true, decide_eq_false_iff_not, bne_iff_ne] at hbo
            have hbo' : dest insn ≠ L.bound ∧ (dest insn ≠ L.iv ∨ isIncr L.iv insn = true) := by
              rcases hbo with (h1 | h2) | h3
              · omega
              · omega
              · exact h3
            have hbd' : getR s'.rf L.bound = L.c := by
              rw [stepI_reg_unmodified hsI hbo'.1]; exact hbi.1
            have hiv' : getR s'.rf L.iv + 1 ≤ L.c + 2047 * (s'.pc - L.head) := by
              rcases hbo'.2 with hniv | hinc
              · rw [stepI_reg_unmodified hsI hniv]
                have := Nat.mul_le_mul_left 2047 (show s.pc - L.head ≤ s'.pc - L.head by omega)
                omega
              · cases insn with
                | addi rd rs1 imm =>
                  simp only [isIncr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hinc
                  obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, himm⟩ := hinc
                  have hnw : getR s.rf L.iv + imm.toNat < W64 := by
                    have h1 := lp.noWrap
                    have h2 := hbi.2
                    have h3 := Nat.mul_le_mul_left 2047 (show s.pc - L.head ≤ L.back - L.head by omega)
                    omega
                  obtain ⟨hpc', hiv_eq⟩ := stepI_incr hsI hpos himm lp.ivNz hnw
                  have h2 := hbi.2
                  have h3 := Nat.mul_le_mul_left 2047 (show s.pc - L.head + 1 ≤ s'.pc - L.head by omega)
                  omega
                | _ => simp [isIncr] at hinc
            exact ⟨hbd', hiv'⟩
        have hpot : pot P loops s' + 1 ≤ pot P loops s := by
          rcases hdir with hfwd | ⟨L0, hL0, hbk, hhd⟩
          · have hrem : ∀ L ∈ loops, loopRem L s' ≤ loopRem L s := by
              intro L hL
              have lp := loopProps_of_ok (hc.loopsOk L hL)
              unfold loopRem
              by_cases h1 : s'.pc < L.head
              · have hs1 : s.pc < L.head := by omega
                simp only [h1, hs1, ite_true]; omega
              · by_cases h2 : L.back < s'.pc
                · simp only [h1, h2, ite_false, ite_true]; omega
                · by_cases h3 : s.pc < L.head
                  · simp only [h1, h2, h3, ite_false, ite_true]; omega
                  · by_cases h4 : L.back < s.pc
                    · omega
                    · simp only [h1, h2, h3, h4, ite_false]
                      have hslt : s.pc < L.back := by omega
                      have hbi := hB L hL (by omega) (by omega)
                      simp only [List.all_eq_true] at hbody
                      have hbo := hbody L hL
                      simp only [bodyOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                        Bool.and_eq_true, decide_eq_false_iff_not, bne_iff_ne] at hbo
                      have hbo' : dest insn ≠ L.iv ∨ isIncr L.iv insn = true := by
                        rcases hbo with (ha | hb) | hc'
                        · omega
                        · omega
                        · exact hc'.2
                      have hiv_mono : getR s.rf L.iv ≤ getR s'.rf L.iv := by
                        rcases hbo' with hniv | hinc
                        · rw [stepI_reg_unmodified hsI hniv]; omega
                        · cases insn with
                          | addi rd rs1 imm =>
                            simp only [isIncr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hinc
                            obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, himm⟩ := hinc
                            have hnw : getR s.rf L.iv + imm.toNat < W64 := by
                              have ha := lp.noWrap
                              have hb := hbi.2
                              have hc' := Nat.mul_le_mul_left 2047 (show s.pc - L.head ≤ L.back - L.head by omega)
                              omega
                            obtain ⟨_, hiv_eq⟩ := stepI_incr hsI hpos himm lp.ivNz hnw
                            omega
                          | _ => simp [isIncr] at hinc
                      by_cases hdom' : s'.pc ≤ L.dom
                      · have hdom : s.pc ≤ L.dom := by omega
                        simp only [hdom', hdom, ite_true]; omega
                      · by_cases hdom : s.pc ≤ L.dom
                        · have heL := heloop L hL
                          simp only [edgeLoopOk, decide_eq_true_eq] at heL
                          have hpc_dom : s.pc = L.dom := by
                            by_cases hne : s.pc < L.dom
                            · have := heL.1 ⟨by omega, hne⟩; omega
                            · omega
                          obtain ⟨imm, hdom_dec, hpos, himm⟩ := lp.domInsn
                          rw [← hpc_dom, hd] at hdom_dec
                          simp only [Option.some.injEq] at hdom_dec
                          have hiv_inc : getR s.rf L.iv + 1 ≤ getR s'.rf L.iv := by
                            subst hdom_dec
                            have hnw : getR s.rf L.iv + imm.toNat < W64 := by
                              have ha := lp.noWrap
                              have hb := hbi.2
                              have hc' := Nat.mul_le_mul_left 2047 (show s.pc - L.head ≤ L.back - L.head by omega)
                              omega
                            obtain ⟨_, hiv_eq⟩ := stepI_incr hsI hpos himm lp.ivNz hnw
                            omega
                          simp only [hdom', hdom, ite_true, ite_false]; omega
                        · simp only [hdom', hdom, ite_false]; omega
            have hlp : loopPot loops s' ≤ loopPot loops s := loopPot_mono hrem
            unfold pot; omega
          · have lp0 := loopProps_of_ok (hc.loopsOk L0 hL0)
            obtain ⟨imm0, hbk_dec, hbk_tgt⟩ := lp0.backInsn
            rw [hbk, hd] at hbk_dec
            simp only [Option.some.injEq] at hbk_dec
            have hbi0 := hB L0 hL0 (by have := lp0.headDom; have := lp0.domBack; omega) (by omega)
            have hbltu : getR s.rf L0.iv < L0.c ∧ s'.rf = s.rf := by
              subst hbk_dec
              simp only [stepI, ← hbk, hbk_tgt, Option.map_some, Option.some.injEq] at hsI
              have hpc' : s'.pc = if brTaken o s .bltu L0.iv L0.bound = true then L0.head else L0.back + 1 := by
                rw [← hsI]
              have hrf' : s'.rf = s.rf := by rw [← hsI]
              split at hpc'
              · rename_i htk
                simp only [brTaken, decide_eq_true_eq] at htk
                exact ⟨by omega, hrf'⟩
              · have := lp0.headDom; have := lp0.domBack; omega
            have hL0_drop : loopRem L0 s' + 1 = loopRem L0 s := by
              unfold loopRem
              have h1 : ¬(s'.pc < L0.head) := by omega
              have h2 : ¬(L0.back < s'.pc) := by have := lp0.headDom; have := lp0.domBack; omega
              have h3 : s'.pc ≤ L0.dom := by have := lp0.headDom; omega
              have h4 : ¬(s.pc < L0.head) := by have := lp0.headDom; have := lp0.domBack; omega
              have h5 : ¬(L0.back < s.pc) := by omega
              have h6 : ¬(s.pc ≤ L0.dom) := by have := lp0.domBack; omega
              simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false, hbltu.2]
              omega
            have hother : ∀ L ∈ loops, L ≠ L0 → loopRem L s' = loopRem L s := by
              intro L hL hne
              rcases hc.disj L hL L0 hL0 with rfl | hd1 | hd2
              · exact absurd rfl hne
              · unfold loopRem
                have a1 : ¬(s'.pc < L.head) := by have := (loopProps_of_ok (hc.loopsOk L hL)).headDom; have := (loopProps_of_ok (hc.loopsOk L hL)).domBack; omega
                have a2 : L.back < s'.pc := by omega
                have a3 : ¬(s.pc < L.head) := by have := (loopProps_of_ok (hc.loopsOk L hL)).headDom; have := (loopProps_of_ok (hc.loopsOk L hL)).domBack; have := lp0.headDom; have := lp0.domBack; omega
                have a4 : L.back < s.pc := by have := lp0.headDom; have := lp0.domBack; omega
                simp [a1, a2, a3, a4]
              · unfold loopRem
                have a1 : s'.pc < L.head := by have := lp0.headDom; have := lp0.domBack; omega
                have a2 : s.pc < L.head := by omega
                simp [a1, a2]
            have hlp : loopPot loops s' + (L0.back - L0.head + 1) ≤ loopPot loops s :=
              loopPot_drop hL0 hL0_drop hother
            unfold pot
            have := lp0.headDom; have := lp0.domBack
            omega
        exact ⟨s', hstep, ⟨hs'lt, hs'liv, hGs', hBs'⟩, hpot⟩

/-- From any invariant state, the machine reaches an authorised exit within `pot P loops s`
instructions (the `ecall` included), and every instruction executed along the way is memory-safe. -/
theorem inv_terminates_and_safe {P : Prog} {ann : Array (Array Itv)} {liv : Array Bool}
    {loops : List Loop} {o : Orc} (hc : Checked P ann liv loops) :
    ∀ p s, pot P loops s ≤ p → inv P ann liv loops s →
      (∃ k s', k + 1 ≤ pot P loops s ∧ run P o s k = some s' ∧ isExit P s') ∧
      (∀ k s', run P o s k = some s' → memSafe P s') := by
  intro p
  induction p with
  | zero =>
    intro s hp hi
    unfold pot at hp; have := hi.1; omega
  | succ p ih =>
    intro s hp hi
    have hms := inv_memSafe hc hi
    rcases inv_step (o := o) hc hi with hexit | ⟨s', hst, hi', hpot⟩
    · refine ⟨⟨0, s, ?_, rfl, hexit⟩, ?_⟩
      · unfold pot; have := hi.1; omega
      · intro k sk hr
        cases k with
        | zero => simp only [run, Option.some.injEq] at hr; subst hr; exact hms
        | succ k =>
          have hnone : step P o s = none := by simp [step, hexit.1, hexit.2.1, stepI]
          simp [run, hnone] at hr
    · obtain ⟨⟨k, se, hk, hrun, hex⟩, hsafe⟩ := ih s' (by omega) hi'
      refine ⟨⟨k + 1, se, by omega, by simp [run, hst, hrun], hex⟩, ?_⟩
      intro j sj hr
      cases j with
      | zero => simp only [run, Option.some.injEq] at hr; subst hr; exact hms
      | succ j =>
        simp only [run, hst, Option.bind_some] at hr
        exact hsafe j sj hr

/-- Headline theorem (certificate checker): no assumption on `sweep`. If `check` accepts a program
and its annotation, then for every initial register file and every oracle, (a) every load and store
executed stays in its allowed window, and (b) the run reaches `ecall` with `a7 = 93` in at most
`P.hdr.wcet` instructions (`ecall` included). -/
theorem check_sound {P : Prog} {ann : Array (Array Itv)} {liv : Array Bool} {loops : List Loop}
    (h : check P ann liv loops = true) (rf0 : Nat → Nat) (o : Orc) :
    let s0 : St := ⟨P.hdr.entry / 4, rf0, 0⟩
    (∀ k s, run P o s0 k = some s → memSafe P s) ∧
    (∃ k s, k + 1 ≤ P.hdr.wcet ∧ run P o s0 k = some s ∧ isExit P s) := by
  have hc := checked_of_check h
  have hi := inv_init hc rf0
  have hpot0 : pot P loops ⟨P.hdr.entry / 4, rf0, 0⟩ ≤ P.hdr.wcet := by
    unfold pot
    have h1 := loopPot_le_cost loops ⟨P.hdr.entry / 4, rf0, 0⟩
    have h2 := hc.wcet
    omega
  obtain ⟨⟨k, se, hk, hrun, hex⟩, hsafe⟩ :=
    inv_terminates_and_safe (o := o) hc (pot P loops ⟨P.hdr.entry / 4, rf0, 0⟩) _ (Nat.le_refl _) hi
  exact ⟨hsafe, ⟨k, se, by omega, hrun, hex⟩⟩

/-- Headline corollary (end-to-end gate): if `gate P = .ok ()`, then every run stays in its memory
windows and exits via `ecall` (`a7 = 93`) within `P.hdr.wcet` instructions. -/
theorem gate_sound {P : Prog} (h : gate P = .ok ()) (rf0 : Nat → Nat) (o : Orc) :
    let s0 : St := ⟨P.hdr.entry / 4, rf0, 0⟩
    (∀ k s, run P o s0 k = some s → memSafe P s) ∧
    (∃ k s, k + 1 ≤ P.hdr.wcet ∧ run P o s0 k = some s ∧ isExit P s) := by
  unfold gate at h
  cases hs : sweep P.hdr P.text P.codeBase P.monBase P.monSize with
  | error e => simp [hs] at h
  | ok res =>
    rcases res with ⟨ann, liv, loops⟩
    simp only [hs] at h
    split at h
    · exact check_sound ‹_› rf0 o
    · simp at h

/-- Memory-window soundness of the certificate checker. -/
theorem check_mem_safe {P : Prog} {ann : Array (Array Itv)} {liv : Array Bool} {loops : List Loop}
    (h : check P ann liv loops = true) (rf0 : Nat → Nat) (o : Orc) :
    ∀ k s, run P o ⟨P.hdr.entry / 4, rf0, 0⟩ k = some s → memSafe P s :=
  (check_sound h rf0 o).1

/-- Termination and WCET soundness of the certificate checker. -/
theorem check_terminates {P : Prog} {ann : Array (Array Itv)} {liv : Array Bool} {loops : List Loop}
    (h : check P ann liv loops = true) (rf0 : Nat → Nat) (o : Orc) :
    ∃ k s, k + 1 ≤ P.hdr.wcet ∧ run P o ⟨P.hdr.entry / 4, rf0, 0⟩ k = some s ∧ isExit P s :=
  (check_sound h rf0 o).2

/-- Memory-window soundness of the end-to-end gate. -/
theorem gate_mem_safe {P : Prog} (h : gate P = .ok ()) (rf0 : Nat → Nat) (o : Orc) :
    ∀ k s, run P o ⟨P.hdr.entry / 4, rf0, 0⟩ k = some s → memSafe P s :=
  (gate_sound h rf0 o).1

/-- Termination and WCET soundness of the end-to-end gate. -/
theorem gate_terminates {P : Prog} (h : gate P = .ok ()) (rf0 : Nat → Nat) (o : Orc) :
    ∃ k s, k + 1 ≤ P.hdr.wcet ∧ run P o ⟨P.hdr.entry / 4, rf0, 0⟩ k = some s ∧ isExit P s :=
  (gate_sound h rf0 o).2

/-! ### Part 7: Concrete kernel-checked positive and negative controls -/

/-- Helper for writing sparse interval rows in a certificate witness. -/
def rowWith (entries : List (Nat × Itv)) : Array Itv :=
  entries.foldl (fun a e => a.set! e.1 e.2) initRegs

/-- 10-instruction RV64IM counted-loop program: sets `s0 = 0x8003_0000` (Arena base), loops
`t0 = 0..3` storing to `s0 + t0`, then exits via `ecall` (`a7 = 93`). -/
def witnessLoopProg : Prog :=
  { hdr := { isa := 3, entry := 0, wcet := 64, caps := 20, arenaBase := 2147680256,
             arenaSize := 65536, mmioBase := 268435456, mmioSize := 4096 }
    text := #[
      55, 132, 1, 64,       -- lui s0, 0x40018000
      19, 20, 20, 0,        -- slli s0, s0, 1      (s0 = 0x80030000)
      147, 2, 0, 0,         -- addi t0, x0, 0
      19, 3, 64, 0,         -- addi t1, x0, 4
      179, 3, 84, 0,        -- add t2, s0, t0      (loop head = 4)
      35, 128, 3, 0,        -- sb x0, 0(t2)
      147, 130, 18, 0,      -- addi t0, t0, 1      (dom = 6)
      227, 234, 98, 254,    -- bltu t0, t1, -12    (back = 7 → 4)
      147, 8, 208, 5,       -- addi a7, x0, 93
      115, 0, 0, 0          -- ecall
    ]
    codeBase := 2147614720, monBase := 2147483648, monSize := 65536 }

def witnessLoopAnn : Array (Array Itv) :=
  let a0 := 2147680256
  #[ rowWith [],
     rowWith [(8, (1073840128, 1073840128))],
     rowWith [(8, (a0, a0))],
     rowWith [(8, (a0, a0)), (5, (0, 0))],
     rowWith [(8, (a0, a0)), (5, (0, 3)), (6, (4, 4))],
     rowWith [(8, (a0, a0)), (5, (0, 3)), (6, (4, 4)), (7, (a0, a0 + 3))],
     rowWith [(8, (a0, a0)), (5, (0, 3)), (6, (4, 4)), (7, (a0, a0 + 3))],
     rowWith [(8, (a0, a0)), (5, (1, 4)), (6, (4, 4)), (7, (a0, a0 + 3))],
     rowWith [(8, (a0, a0)), (5, (1, 4)), (6, (4, 4)), (7, (a0, a0 + 3))],
     rowWith [(8, (a0, a0)), (5, (1, 4)), (6, (4, 4)), (7, (a0, a0 + 3)), (17, (93, 93))] ]

def witnessLoopLiv : Array Bool := Array.replicate 10 true

def witnessLoopLoops : List Loop := [⟨4, 7, 5, 6, 4, 6⟩]

/-- Positive control: the counted-loop witness passes `check` inside the Lean kernel (non-vacuity). -/
theorem witness_loop_checked :
    check witnessLoopProg witnessLoopAnn witnessLoopLiv witnessLoopLoops = true := by
  decide

/-- End-to-end consequence on the counted-loop witness: for all initial registers and oracles,
every access stays in its allowed window and the program exits via `ecall` (`a7 = 93`) within 64
instructions. -/
theorem witness_loop_sound (rf0 : Nat → Nat) (o : Orc) :
    let s0 : St := ⟨0, rf0, 0⟩
    (∀ k s, run witnessLoopProg o s0 k = some s → memSafe witnessLoopProg s) ∧
    (∃ k s, k + 1 ≤ 64 ∧ run witnessLoopProg o s0 k = some s ∧ isExit witnessLoopProg s) :=
  check_sound witness_loop_checked rf0 o

/-- 5-instruction RV64IM negative control: loads Monitor RAM base `0x8000_0000` into `s1` and
executes `sb x0, 0(s1)` before exiting. -/
def witnessMonitorStoreProg : Prog :=
  { hdr := { isa := 3, entry := 0, wcet := 64, caps := 20, arenaBase := 2147680256,
             arenaSize := 65536, mmioBase := 268435456, mmioSize := 4096 }
    text := #[
      183, 4, 0, 64,        -- lui s1, 0x40000000
      147, 148, 20, 0,      -- slli s1, s1, 1      (s1 = 0x80000000 = Monitor base)
      35, 128, 4, 0,        -- sb x0, 0(s1)
      147, 8, 208, 5,       -- addi a7, x0, 93
      115, 0, 0, 0          -- ecall
    ]
    codeBase := 2147614720, monBase := 2147483648, monSize := 65536 }

/-- Negative control: NO certificate `(ann, liv, loops)` can make `check` accept
`witnessMonitorStoreProg`, because step 2 stores to Monitor RAM (`0x8000_0000`). -/
theorem witness_monitor_store_uncheckable (ann : Array (Array Itv)) (liv : Array Bool)
    (loops : List Loop) : check witnessMonitorStoreProg ann liv loops = false := by
  cases h : check witnessMonitorStoreProg ann liv loops with
  | false => rfl
  | true =>
    exfalso
    let o0 : Orc := ⟨fun _ => 0, fun _ => false⟩
    have hms := check_mem_safe h (fun _ => 0) o0
    have hn : witnessMonitorStoreProg.n = 5 := by decide
    have hd0 : decode (wordAt witnessMonitorStoreProg.text 0) = some (.lui 9 1073741824) := by
      have hw : wordAt witnessMonitorStoreProg.text 0 = 0x400004b7 := by decide
      rw [hw]; decide
    have hd1 : decode (wordAt witnessMonitorStoreProg.text 1) = some (.slli 9 9 1) := by
      have hw : wordAt witnessMonitorStoreProg.text 1 = 0x00149493 := by decide
      rw [hw]; decide
    have hd2 : decode (wordAt witnessMonitorStoreProg.text 2) = some (.store 1 9 0 0) := by
      have hw : wordAt witnessMonitorStoreProg.text 2 = 0x00048023 := by decide
      rw [hw]; decide
    have hs1 : step witnessMonitorStoreProg o0 ⟨0, fun _ => 0, 0⟩ =
        some ⟨1, setR (fun _ => 0) 9 (s64 1073741824), 1⟩ := by
      simp [step, hn, hd0, stepI]
    have hs2 : step witnessMonitorStoreProg o0 ⟨1, setR (fun _ => 0) 9 (s64 1073741824), 1⟩ =
        some ⟨2, setR (setR (fun _ => 0) 9 (s64 1073741824)) 9 2147483648, 2⟩ := by
      have hv : (getR (setR (fun _ => 0) 9 (s64 1073741824)) 9 <<< (1 % 64)) % W64 = 2147483648 := by
        decide
      simp [step, hn, hd1, stepI, hv]
    have hrun : run witnessMonitorStoreProg o0 ⟨0, fun _ => 0, 0⟩ 2 =
        some ⟨2, setR (setR (fun _ => 0) 9 (s64 1073741824)) 9 2147483648, 2⟩ := by
      simp [run, hs1, hs2]
    have hacc : accessOf witnessMonitorStoreProg
        ⟨2, setR (setR (fun _ => 0) 9 (s64 1073741824)) 9 2147483648, 2⟩ =
        some (2147483648, 1, true) := by
      have ha : addImm (getR (setR (setR (fun _ => 0) 9 (s64 1073741824)) 9 2147483648) 9) 0 =
          2147483648 := by decide
      simp [accessOf, hn, hd2, ha]
    have hwin := hms 2 _ hrun 2147483648 1 true hacc
    unfold windowOk witnessMonitorStoreProg at hwin
    dsimp only at hwin
    omega

/-- Negative control corollary for the end-to-end gate: `gate` cannot return `.ok ()` on
`witnessMonitorStoreProg`. -/
theorem witness_monitor_store_gate_rejected : gate witnessMonitorStoreProg ≠ .ok () := by
  intro h
  unfold gate at h
  cases hs : sweep witnessMonitorStoreProg.hdr witnessMonitorStoreProg.text
      witnessMonitorStoreProg.codeBase witnessMonitorStoreProg.monBase
      witnessMonitorStoreProg.monSize with
  | error e => simp [hs] at h
  | ok res =>
    rcases res with ⟨ann, liv, loops⟩
    simp only [hs, witness_monitor_store_uncheckable ann liv loops, Bool.false_eq_true, ite_false] at h
    cases h

end PhysProofOS.Stage0Gate
