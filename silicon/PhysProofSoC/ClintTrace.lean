import PhysProofSoC.Core64Clint
import PhysProofSoC.Core64Mem
import Std.Data.HashMap

/-!
# A test of `Core64Clint` against its model

`lake exe clint_trace [programs] [seed]` runs the circuit `coreClint` and the model `stepClint` side by side, first on one program that sets
the timer, waits with `wfi` and takes the interrupt, then on random programs that load and store at the timer registers in all widths,
in all modes, with and without translation and PMP. At the beginning of every instruction it compares the program counter, the registers,
the control registers, the mode, the timer registers and the bytes sent, and at the end of a program all of the memory.

This is a test program. No theorem depends on it and no default target builds it. It evaluates the wires once per cycle in the order of
`depth`, which gives `Module.settle` because the circuit is acyclic; that these evaluators agree is not proved either.
With `--faults` it checks that the comparison finds known faults in the circuit.
-/

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M Csr csrOf)
open PhysProofSoC.Core64Irq (RI WI)
open PhysProofSoC.Core64Clint
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint

namespace PhysProofSoC.ClintTrace

/-! ### Names and lists of the signals -/

def regName : {w : Nat} → RC w → String
  | _, .irq (.core r) => Core64.names.reg r
  | _, .irq .lines => "unused" | _, .irq .held => "held" | _, .irq .mie => "mie" | _, .irq .soft => "soft"
  | _, .ext => "ext" | _, .tick => "tick" | _, .tickHeld => "tick_held" | _, .msip => "msip"
  | _, .mtimecmp => "mtimecmp" | _, .offset => "offset"

def wireName : {w : Nat} → WC w → String
  | _, .irq (.core x) => Core64.names.wire x
  | _, .irq .mip => "mip" | _, .irq .pend => "pend" | _, .irq .somePend => "some_pend" | _, .irq .irqOn => "irq_on"
  | _, .irq .take => "take" | _, .irq .wake => "wake" | _, .irq .code => "code" | _, .irq .access => "access"
  | _, .irq .mipHeld => "mip_held" | _, .irq .old => "irq_old" | _, .irq .new => "irq_new" | _, .irq .we => "irq_we"
  | _, .mtime => "mtime" | _, .mtip => "mtip" | _, .lines => "lines" | _, .atMsip => "at_msip" | _, .atCmp => "at_cmp"
  | _, .atTime => "at_time" | _, .dev => "dev" | _, .old => "dev_old" | _, .word => "dev_word" | _, .loaded => "dev_loaded"
  | _, .new => "dev_new" | _, .put => "dev_put"

def regs : List (Σ w, RC w) :=
  Core64.names.regs.map (fun ⟨_, r⟩ => ⟨_, .irq (.core r)⟩) ++
  [⟨_, .irq .held⟩, ⟨_, .irq .mie⟩, ⟨_, .irq .soft⟩, ⟨_, .ext⟩, ⟨_, .tick⟩, ⟨_, .tickHeld⟩, ⟨_, .msip⟩, ⟨_, .mtimecmp⟩, ⟨_, .offset⟩]

def wires : List (Σ w, WC w) :=
  let all : List (Σ w, WC w) := Core64.names.wires.map (fun ⟨_, x⟩ => ⟨_, .irq (.core x)⟩) ++
    [⟨_, .irq .mip⟩, ⟨_, .irq .pend⟩, ⟨_, .irq .somePend⟩, ⟨_, .irq .irqOn⟩, ⟨_, .irq .take⟩, ⟨_, .irq .wake⟩, ⟨_, .irq .code⟩,
     ⟨_, .irq .access⟩, ⟨_, .irq .mipHeld⟩, ⟨_, .irq .old⟩, ⟨_, .irq .new⟩, ⟨_, .irq .we⟩, ⟨_, .mtime⟩, ⟨_, .mtip⟩, ⟨_, .lines⟩,
     ⟨_, .atMsip⟩, ⟨_, .atCmp⟩, ⟨_, .atTime⟩, ⟨_, .dev⟩, ⟨_, .old⟩, ⟨_, .word⟩, ⟨_, .loaded⟩, ⟨_, .new⟩, ⟨_, .put⟩]
  all.mergeSort fun a b => depth a.2 ≤ depth b.2

/-! ### The circuit -/

abbrev Values := Std.HashMap String Nat

/-- The state of the circuit in tables. Memory 0 is the register file, memory `i + 1` the bank `i`. -/
structure Sim where
  regs : Values
  mems : Array (Array Nat)

def memIndex : {a d : Nat} → M a d → Nat
  | _, _, .regs => 0
  | _, _, .bank i => i.val + 1

def Sim.state (s : Sim) : State RC M where
  reg r := BitVec.ofNat _ (s.regs.getD (regName r) 0)
  mem m a := BitVec.ofNat _ ((s.mems.getD (memIndex m) #[]).getD a.toNat 0)

def look (v : Values) : Wires WC := fun x => BitVec.ofNat _ (v.getD (wireName x) 0)

/-- A fault: the wire with this name has another value. -/
abbrev Fault := Option (String × (Values → Values → Nat → Nat))

def Sim.wires (s : Sim) (all : List (Σ w, WC w)) (f : Fault) : Values :=
  all.foldl (init := {}) fun v ⟨_, x⟩ =>
    let r := ((coreClint.wire x).eval s.state (look v)).toNat
    v.insert (wireName x) (match f with | some (n, g) => if n == wireName x then g s.regs v r else r | none => r)

def Sim.step (s : Sim) (v : Values) : Sim :=
  let st := s.state
  let next := ClintTrace.regs.foldl (init := {}) fun (m : Values) ⟨_, r⟩ => m.insert (regName r) ((coreClint.next r).eval st (look v)).toNat
  let ports := (⟨_, _, M.regs⟩ :: Core64.banks.map fun i => ⟨_, _, M.bank i⟩ : List (Σ a, Σ d, M a d)).filterMap fun ⟨_, _, m⟩ =>
    let p := coreClint.write m
    if p.en.eval st (look v) = 1#1 then some (memIndex m, (p.addr.eval st (look v)).toNat, (p.data.eval st (look v)).toNat) else none
  { regs := next, mems := ports.foldl (init := s.mems) fun ms (i, a, d) => ms.modify i (·.setIfInBounds a d) }

/-! ### Programs -/

structure Program where
  words : List (Nat × BitVec 32)
  data  : List (Nat × Nat) := []
  xs    : Array Nat := .replicate 32 0
  csrs  : List (Csr × Nat) := []
  priv  : BitVec 2 := PRIV_M
  mie   : Nat := 0
  tick  : Nat := 0
  offset : Nat := 0
  cmp   : Nat := 2 ^ 64 - 1
  ext   : Nat → BitVec 1 := fun _ => 0#1
  steps : Nat := 100

def base : Nat := 0x80000000

def Program.bytes (p : Program) : Array Nat := Id.run do
  let mut m := Array.replicate 65536 0
  for (a, w) in p.words do
    for i in [0:4] do m := m.setIfInBounds (a - base + i) (w.toNat / 256 ^ i % 256)
  for (a, d) in p.data do
    for i in [0:8] do m := m.setIfInBounds (a - base + i) (d / 256 ^ i % 256)
  return m

def Program.csr (p : Program) (c : Csr) : Nat :=
  ((p.csrs.find? fun (d, _) => Core64.csrName d == Core64.csrName c).map (·.2)).getD (if Core64.csrName c == "mstatus" then 0xA00001800 else 0)

def Program.sim (p : Program) : Sim where
  regs := Id.run do
    let mut m : Values := {}
    for ⟨_, r⟩ in ClintTrace.regs do m := m.insert (regName r) (coreClint.init r).toNat
    for c in Core64.csrs do m := m.insert (Core64.csrName c) (p.csr c)
    return ((((m.insert "priv" p.priv.toNat).insert "mie" p.mie).insert "tick" p.tick).insert "offset" p.offset).insert "mtimecmp" p.cmp
  mems := #[p.xs] ++ (Array.range 8).map fun i => let b := p.bytes; (Array.range 8192).map fun r => b.getD (8 * r + i) 0

def Program.model (p : Program) : ClintState :=
  let b := p.bytes
  let c (x : Csr) : BitVec 64 := .ofNat 64 (p.csr x)
  { irq :=
      { base :=
          { regs := fun r => .ofNat 64 (p.xs.getD r.toNat 0)
            mem := fun a => if inDram a then .ofNat 8 (b.getD (a.toNat - base) 0) else 0#8
            privMode := p.priv, mstatus := c .mstatus, mtvec := c .mtvec, satp := c .satp, pmpcfg0 := c .pmpcfg0
            pmpaddr0 := c (.pmpaddr 0), pmpaddr1 := c (.pmpaddr 1), pmpaddr2 := c (.pmpaddr 2) }
        mie := .ofNat 64 p.mie }
    mtimecmp := .ofNat 64 p.cmp, offset := .ofNat 64 p.offset }

/-! ### Comparison -/

/-- The first difference between the circuit and the model. -/
def differs (s : Sim) (m : ClintState) (sent : List (BitVec 8)) : Option String := Id.run do
  let st := m.irq.base
  let reg (n : String) (v : Nat) : Option String :=
    if s.regs.getD n 0 == v then none else some s!"{n}: circuit {s.regs.getD n 0}, model {v}"
  let mut out := #[reg "pc" st.pc.toNat, reg "priv" st.privMode.toNat, reg "mie" m.irq.mie.toNat, reg "soft" m.irq.soft.toNat,
    reg "msip" m.msip.toNat, reg "mtimecmp" m.mtimecmp.toNat, reg "offset" m.offset.toNat]
  for c in Core64.csrs do out := out.push (reg (Core64.csrName c) (csrOf st c).toNat)
  for i in [1:32] do
    let a := (s.mems.getD 0 #[]).getD i 0; let b := (st.regs (.ofNat 5 i)).toNat
    if a != b then out := out.push (some s!"x{i}: circuit {a}, model {b}")
  if st.uartTx != sent then out := out.push (some "uart")
  if (s.regs.getD "phase" 0 == 5) != st.halted then out := out.push (some "halted")
  return out.findSome? id

def Program.memDiffers (_ : Program) (s : Sim) (m : ClintState) : Option String := Id.run do
  for a in [0:65536] do
    if (s.mems.getD (a % 8 + 1) #[]).getD (a / 8) 0 != (m.irq.base.mem (.ofNat 64 (base + a))).toNat then
      return some s!"memory at {base + a}"
  return none

abbrev Counts := Std.HashMap String Nat

def count (c : Counts) (n : String) : Counts := c.insert n (c.getD n 0 + 1)

/-- What kind of step the model does. -/
def kind (i : Sample) (m : ClintState) : List String :=
  let st := m.irq.base
  if st.halted then [if m.irq.pending (m.lines i) == 0#64 then "waiting" else "wfi ends"]
  else match m.irq.taken (m.lines i) with
  | some c => [s!"interrupt {c.toNat}"]
  | none => match clintAccess st with
    | some (a, r, p) =>
      let rs := match r with | .msip => "msip" | .mtimecmp => "mtimecmp" | .mtime => "mtime"
      let ps := match p with | .whole => "" | .low => " low" | .high => " high"
      let how := if st.privMode == PRIV_M then "M" else if satpMode st.satp == SATP_MODE_SV39 then "S/U translated" else "S/U"
      [s!"{if a.acc = .write then "store" else "load"} {rs}{ps}", s!"timer access from {how}"]
    | none => match irqAccess st with
      | some _ => ["mie or mip"]
      | none =>
        let st' := stepStage3 st
        let near := st'.mtval.toNat / 2 ^ 16 == 0x200
        if st'.pc == st.mtvec &&& ~~~3#64 && st'.mepc == st.pc && near then [s!"exception {st'.mcause.toNat} at the timer"] else ["other"]

/-- Runs both. An error is the first difference. -/
def Program.run (p : Program) (all : List (Σ w, WC w)) (f : Fault) (counts : Counts) (log : Bool := false) :
    Except String (Counts × ClintState) := do
  let mut s := p.sim
  let mut m := p.model
  let mut sent : List (BitVec 8) := []
  let mut counts := counts
  let mut since := 0
  let mut done := 0
  for cycle in [0:75 * p.steps] do
    if done ≥ p.steps then break
    let ext := p.ext cycle
    s := { s with regs := s.regs.insert "ext" ext.toNat }
    let v := s.wires all f
    if v.getD "begins" 0 == 1 || s.regs.getD "phase" 0 == 5 then
      if let some d := differs s m sent then throw s!"cycle {cycle}, step {done}, pc {m.irq.base.pc.toNat}: {d}"
      let i : Sample := ⟨ext, .ofNat 64 (s.regs.getD "tick" 0)⟩
      for k in kind i m do
        counts := count counts k
        if log && k != "other" && k != "waiting" then
          dbg_trace s!"  cycle {cycle}, mtime {(m.mtime i).toNat}: {k}"
      m := stepClint i m
      -- The registers go into an array, so that the function does not grow with every step.
      let xs := (Array.range 32).map fun r => m.irq.base.regs (.ofNat 5 r)
      m := { m with irq := { m.irq with base := { m.irq.base with regs := fun r => xs.getD r.toNat 0 } } }
      since := 0
      done := done + 1
    since := since + 1
    if since > 76 then throw s!"cycle {cycle}: no instruction ends"
    if v.getD "uart_we" 0 == 1 then sent := sent ++ [.ofNat 8 (v.getD "uart_data" 0)]
    s := s.step v
  if done < p.steps then throw s!"only {done} steps"
  -- Finish the instruction that is running, then compare the memory.
  for _ in [0:80] do
    let v := s.wires all f
    if v.getD "begins" 0 == 1 || s.regs.getD "phase" 0 == 5 then break
    s := s.step v
  if let some d := p.memDiffers s m then throw d
  return (counts, m)

/-- From reset. The program sets `mtimecmp` 200 cycles ahead and waits; the handler reads `mcause`, counts in `x16`, moves `mtimecmp` to the
    end of time and clears `msip`. Then the program raises a software interrupt, and at last stops for good. -/
def demoProgram : Program :=
  let main : List (BitVec 32) :=
    [ encLui 5#5 0x02004#20, encLui 7#5 0x0200C#20, encLui 12#5 0x02000#20, encAuipc 6#5 1#20, encAddi 6#5 6#5 0xFF4#12, encCsrrw 0#5 6#5 CSR_MTVEC,
      encLd 8#5 7#5 0xFF8#12, encAddi 9#5 8#5 200#12, encSd 5#5 9#5 0#12, encAddi 10#5 0#5 0x88#12, encCsrrw 0#5 10#5 CSR_MIE,
      encCsrrsi 0#5 8#5 CSR_MSTATUS, encWfi, encAddi 11#5 11#5 1#12,
      -- raises the software interrupt
      encAddi 13#5 0#5 1#12, encSw 12#5 13#5 0#12, encAddi 11#5 11#5 1#12, encWfi ]
  let handler : List (BitVec 32) :=
    [ encCsrrs 14#5 0#5 CSR_MCAUSE, encAddi 16#5 16#5 1#12, encLd 17#5 7#5 0xFF8#12,
      encAddi 18#5 0#5 0xFFF#12, encSd 5#5 18#5 0#12, encSw 12#5 0#5 0#12, encMret ]
  { words := main.zipIdx.map (fun (w, i) => (base + 4 * i, w)) ++ handler.zipIdx.map (fun (w, i) => (base + 0x1000 + 4 * i, w)),
    steps := 300 }

/-! ### Random programs -/

abbrev Rand := StateM UInt64

def rand (n : Nat) : Rand Nat := do
  let mut x ← get
  x := x ^^^ (x <<< 13); x := x ^^^ (x >>> 7); x := x ^^^ (x <<< 17)
  set x
  return (x >>> 11).toNat % n

def pick {α : Type} [Inhabited α] (l : List α) : Rand α := return l[← rand l.length]!

def randomInstr : Rand (BitVec 32) := do
  let r : Rand (BitVec 5) := return .ofNat 5 ((← rand 16) + 16)
  let ptr : Rand (BitVec 5) := pick [5#5, 6#5, 6#5, 7#5, 7#5, 8#5]
  let imm : Rand (BitVec 12) := pick [0#12, 0#12, 0#12, 0#12, 4#12, 4#12, 4#12, 8#12, 0xFFC#12, 0xFF8#12, 1#12, 2#12, 6#12]
  match ← rand 20 with
  | 0 | 1 | 2 | 3 | 4 => return (← pick [encLd, encLd, encLw, encLw, encLwu, encLwu, encLb, encLbu, encLh, encLhu]) (← r) (← ptr) (← imm)
  | 5 | 6 | 7 | 8 | 9 => return (← pick [encSd, encSd, encSd, encSw, encSw, encSw, encSb, encSh]) (← ptr) (← pick [9#5, 9#5, 10#5, 11#5, 0#5, ← r]) (← imm)
  | 10 => return (← pick [encCsrrw, encCsrrs, encCsrrc]) (← r) (← pick [10#5, 11#5, 12#5]) (← pick [CSR_MIE, CSR_MIP])
  | 11 => return (← pick [encCsrrsi, encCsrrsi, encCsrrci]) (← r) 8#5 CSR_MSTATUS
  | 12 => return encWfi
  | 13 => return encAdd (← r) (← r) (← r)
  | 14 => return encAddi 9#5 9#5 (← pick [40#12, 200#12, 0xFC0#12])
  | 15 => return encMul (← r) (← r) (← r)
  | 16 => return encBltu (← r) (← r) 8#13
  | 17 => return (← pick [encEcall, encMret, encAddi 0#5 0#5 0#12, encCsrrs 20#5 0#5 CSR_MCAUSE])
  -- the time to compare with: 9 is near `mtime`
  | 18 => return encLd 9#5 7#5 0#12
  | _  => return encAddi (← r) (← r) (← imm)

def big : Rand Nat := do
  let a ← rand (2 ^ 32); let b ← rand (2 ^ 32)
  return a * 2 ^ 32 + b

def randomProgram : Rand Program := do
  let mut words := []
  for i in [0:200] do words := words.concat (base + 4 * i, ← randomInstr)
  -- The handler: at `0x1000`, or one entry per cause that jumps to `0x1100`. It moves `mtimecmp`, clears `msip` and returns.
  let vectored := (← rand 2) == 1
  for i in [0:16] do words := words.concat (base + 0x1000 + 4 * i, encJal 0#5 (.ofNat 21 (0x100 - 4 * i)))
  let ahead ← pick [20, 100, 300]
  let clear := (← rand 4) != 0
  let skip := (← rand 2) != 0
  let body : List (BitVec 32) :=
    [encCsrrs 21#5 0#5 CSR_MCAUSE, encBlt 21#5 0#5 (.ofNat 13 20), encCsrrs 22#5 0#5 CSR_MEPC, encAddi 22#5 22#5 (if skip then 4#12 else 8#12),
     encCsrrw 0#5 22#5 CSR_MEPC, encMret, encLui 23#5 0x02004#20, encLui 24#5 0x0200C#20, encLd 25#5 24#5 0xFF8#12,
     encAddi 25#5 25#5 (.ofNat 12 ahead), encSd 23#5 25#5 0#12, encLui 26#5 0x02000#20, if clear then encSw 26#5 0#5 0#12 else encSw 26#5 26#5 0#12,
     encMret]
  words := words ++ body.zipIdx.map fun (w, i) => (base + 0x1100 + 4 * i, w)
  let tick ← pick [0, 0, 7, 2 ^ 64 - 100, ← big]
  let offset ← pick [0, 0, 0, 2 ^ 64 - 50, ← big]
  let mut xs := Array.replicate 32 0
  for i in [16:32] do xs := xs.set! i (← pick [← big, ← rand 100, 0, 1])
  xs := (((xs.set! 5 0x2000000).set! 6 0x2004000).set! 7 0x200BFF8).set! 8 (base + 0x4000)
  xs := (((xs.set! 9 ((tick + offset + (← rand 400)) % 2 ^ 64)).set! 10 (← big)).set! 11 (2 ^ 64 - 1)).set! 12 (← pick [0x80, 0x88, 0x888, 0x222])
  let priv ← pick [PRIV_M, PRIV_M, PRIV_M, PRIV_S, PRIV_U]
  -- PMP: entry 0 is the memory, entry 1 the timer with random rights, both blocks of 64 KB.
  let perm ← pick [0x1B, 0x1B, 0x19, 0x18, 0x99, 0x98, 0x1F, 0x00]
  let block (a : Nat) := a / 4 + 0x1FFF
  let paged := (← rand 2) == 1
  let u := if priv == PRIV_U then 0x10 else 0
  let mie ← pick [0, 0x80, 0x88, 0x888, 0xAAA]
  let line ← rand 8
  let phase ← rand 50
  return {
    words, xs, priv, mie, tick, offset
    data := [(base + 0xC000, 0xCF ||| u), (base + 0xC010, (0x80000 * 2 ^ 10) ||| 0xCF ||| u)]
    csrs := [(.mstatus, 0xA00000000 + (← pick [0, 0x1800]) + 8 * (← rand 2) + 0x20000 * (if priv == PRIV_M && (← rand 4) == 0 then 1 else 0)),
      (.mtvec, base + 0x1000 + if vectored then 1 else 0), (.pmpcfg0, 0x1F + 256 * perm), (.pmpaddr 0, block base), (.pmpaddr 1, block 0x2000000),
      (.satp, if paged then 2 ^ 63 + 0x8000C else 0)]
    cmp := ← pick [2 ^ 64 - 1, (tick + offset + 60) % 2 ^ 64, 0]
    ext := fun c => if line == 0 && (c + phase) % 97 < 9 then 1#1 else 0#1
    steps := 150 }

/-! ### Known faults -/

def faults : List (String × String × (Values → Values → Nat → Nat)) :=
  [ ("timer line for later than", "mtip", fun r v _ => if v.getD "mtime" 0 > r.getD "mtimecmp" 0 then 1 else 0),
    ("timer registers without PMP", "dev", fun r v x =>
      if r.getD "phase" 0 == 2 && v.getD "is_load" 0 + v.getD "is_store" 0 > 0 && v.getD "at_cmp" 0 == 1 && v.getD "need_walk" 0 == 0 then 1 else x),
    ("halves exchanged", "dev_word", fun _ v x => if v.getD "at_cmp" 0 == 1 then v.getD "dev_old" 0 / 2 ^ 32 else x),
    ("store of four bytes clears the other half", "dev_new", fun _ v x => if v.getD "size" 0 == 3 then x % 2 ^ 32 else x),
    ("lwu with sign", "dev_loaded", fun _ v x =>
      if v.getD "size" 0 == 3 && v.getD "dev_word" 0 ≥ 2 ^ 31 then v.getD "dev_word" 0 + (2 ^ 64 - 2 ^ 32) else x),
    ("mtime is now, not at the start of the instruction", "dev_old", fun _ v x => if v.getD "at_time" 0 == 1 then v.getD "mtime" 0 else x),
    ("msip takes eight bytes", "at_msip", fun _ v x => if v.getD "addr" 0 == 0x2000000 then 1 else x),
    ("access that is not aligned", "at_cmp", fun _ v x => if v.getD "addr" 0 / 8 == 0x2004000 / 8 && v.getD "size" 0 ≥ 3 then 1 else x),
    ("software line missing", "lines", fun _ _ x => x / 2 * 2) ]

def runAll (n : Nat) (seed : Nat) (all : List (Σ w, WC w)) (f : Fault) : Except String Counts := do
  let mut counts : Counts := {}
  for k in [0:n] do
    let (p, _) := randomProgram.run (UInt64.ofNat ((seed + k + 1) * 0x9E3779B97F4A7C15))
    match p.run all f counts with
    | .ok (c, _) => counts := c
    | .error e => throw s!"program {k}: {e}"
  return counts

def main (args : List String) : IO UInt32 := do
  let all := wires
  let nums := args.filterMap (·.toNat?)
  let n := nums.getD 0 200
  let seed := nums.getD 1 1
  if args.contains "--faults" then
    let mut ok := true
    for (name, w, g) in faults do
      match runAll n seed all (some (w, g)) with
      | .ok _ => IO.println s!"NOT FOUND: {name}"; ok := false
      | .error e => IO.println s!"found: {name} ({e})"
    return if ok then 0 else 1
  IO.println "A program sets the timer 200 cycles ahead, waits with wfi, takes the interrupt, then raises a software interrupt:"
  match demoProgram.run all none {} (log := true) with
  | .error e => IO.println s!"DIFFERENT: {e}"; return 1
  | .ok (_, m) =>
    let st := m.irq.base
    IO.println s!"  end: interrupts {(st.regs 16#5).toNat}, last mcause {(st.regs 14#5).toHex}, x11 {(st.regs 11#5).toNat}, stopped {st.halted}"
    unless (st.regs 16#5).toNat == 2 && (st.regs 11#5).toNat == 2 && st.halted do IO.println "UNEXPECTED END"; return 1
  match runAll n seed all none with
  | .error e => IO.println s!"DIFFERENT: {e}"; return 1
  | .ok c =>
    IO.println s!"{n} random programs, seed {seed}: no difference. Steps by kind:"
    for (k, v) in c.toList.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"  {v}  {k}"
    return 0

end PhysProofSoC.ClintTrace

def main (args : List String) : IO UInt32 := PhysProofSoC.ClintTrace.main args
