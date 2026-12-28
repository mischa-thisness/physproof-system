import Init

/-!
# PhysProofOS.Stage0Gate — Lean Stage-0 RV64IM Program Gate with a Certificate Checker

`import Init` only, zero Mathlib, no `sorry`, no `native_decide`.

1. **`sweep`:** an executable port of the untrusted Rust gate
   `metal/tcb/vm-isa-rv64/src/stage0_vcg.rs` (`emit_rv64_stage0_vcg_packed_cnf`): the same decoder,
   unsigned interval per register, forward-join table with overflow at 12 entries, counted-loop rule,
   `BGEU` fall-through refinement, memory-window check, `ECALL` with `a7 = 93` and cycle bound, with the
   same error constructors and fields. It also returns an annotation: the interval state in front of
   every instruction and the list of loops it accepted. `scripts/diff_stage0_gate.py` compares its
   verdicts with the Rust gate. That comparison is a test, not a proof.
2. **`check`:** an independent checker of such an annotation. It is stricter than the Rust gate in one
   place: the counter must start below the loop bound (`iv.hi + 1 ≤ c` in front of the loop head).
3. **`gate`:** `sweep`, then `check` on the annotation that `sweep` returned.
4. **Semantics:** a self-contained machine model, not `PhysProofISA.Stage3Isa`. Registers are natural
   numbers read modulo `2^64`, `x0 = 0`. `lui`, `auipc`, `addi`, `andi`, `slli`, `add`, `jal`, `bltu`,
   `bgeu` and `ecall` are exact. Every other result written to a register and every loaded value comes
   from an arbitrary oracle (`lbu` modulo 256), and so does the outcome of `beq`, `bne`, `blt` and `bge`.
   Code is fixed: stores do not change the instruction words. The instruction classes come from the Lean
   decoder `decode`, which is compared with the Rust decoder by the same test only.
5. **Theorems:** `check_sound` and `gate_sound`. If the checker accepts (or the gate returns `ok`), then
   for every initial register file and every oracle, every load and store of the run stays in its window
   (arena, MMIO only with a capability, loads also in code; never Monitor RAM; no store into code), and
   the run reaches `ECALL` with `a7 = 93` after at most `wcet` instructions, the `ECALL` included. The
   theorems assume nothing about `sweep`.
-/

namespace PhysProofOS.Stage0Gate

/-! ### Part 1: Words, decoder, intervals -/

/-- `2^64`. -/
abbrev W64 : Nat := 18446744073709551616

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

def addiItv (b : Itv) (imm : Int) : Itv :=
  if b.1 = b.2 then exactI (((b.1 : Int) + imm) % (W64 : Int)).toNat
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
  ((decide (P.hdr.arenaBase ≤ lo) && decide (he ≤ P.hdr.arenaBase + P.hdr.arenaSize)) ||
   (hasMmio P.hdr.caps && decide (P.hdr.mmioBase ≤ lo) && decide (he ≤ P.hdr.mmioBase + P.hdr.mmioSize)) ||
   (!st && decide (P.codeBase ≤ lo) && decide (he ≤ P.codeEnd)))

def memOkB (P : Prog) (base : Itv) (imm : Int) (w : Nat) (st : Bool) : Bool :=
  match offset base.1 imm, offset base.2 imm with
  | some lo, some hb => windowB P lo (hb + w) st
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

end PhysProofOS.Stage0Gate
