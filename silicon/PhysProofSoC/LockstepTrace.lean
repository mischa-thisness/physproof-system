import PhysProofSoC.SocCore
import PhysProofISA.Stage3Interrupts
import PhysProofISA.Stage3Clint

/-!
# Traces of the Lean machine models for the lockstep test

`lake exe lockstep_trace <model> <programs> [n]` runs every program in the file `<programs>` on one of
the Lean models and prints one line per step. `scripts/lockstep/README.md` describes both formats.

- `lean-isa` is `PhysProofISA.Stage3Isa.stepStage3`.
- `lean-soc` is `PhysProofSoC.SocCore.rtlStep`, four clock cycles per line.

`lake exe lockstep_trace lean-irq <programs> <lines>` does the same for `PhysProofISA.Stage3Irq.stepIrq`. The file `<lines>` has
one line `<program> <digits>` for each program. Digit `i` is the value of the interrupt lines at the beginning of step `i`, and
the number of digits is the number of steps. In place of the instruction word the trace has `irq` if the step takes an
interrupt, `wake` if it ends a `wfi`, and `idle` if the machine goes on waiting.

`lake exe lockstep_trace lean-irq-sail <programs>` runs `stepIrq` too, for `scripts/lockstep/irq_sail.py`. Here a line
`lines <digits>` in the program has the values of the interrupt lines.

This is a test program. No theorem depends on it and no default target of the package builds it. Its
output is as good as the Lean compiler; the theorems do not rely on compiled code.

A machine state holds memory and registers as functions, and every write wraps the function in another
one. The loop below therefore writes the changes of each step into arrays and continues from those. For
memory it looks only at the doublewords that the instruction can write; with the argument `n` it
compares all of DRAM after every step of each `n`-th program, and fails if another byte has changed.
-/

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofSoC.SocCore
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint

namespace PhysProofSoC.LockstepTrace

/-! ### Models -/

structure Model where
  State   : Type
  init    : Stage3State → State
  step    : State → State
  arch    : State → Stage3State
  setArch : State → Stage3State → State
  /-- The instruction word of a step, given the states before and after it. -/
  word    : State → State → BitVec 32
  /-- Counters for the last line of a program. -/
  totals  : State → List (String × Nat)

def leanIsa : Model where
  State := Stage3State
  init st := st
  step := stepStage3
  arch st := st
  setArch _ st := st
  word st _ :=
    match translateStage3 st st.pc 4 .exec with
    | .ok pa => readU32 st.mem pa
    | _ => 0#32
  totals st := [("walks", st.mmuWalks), ("trapped", st.trapped.toNat)]

def leanSoc : Model where
  State := SocState
  init st := { arch := st, pendingArch := st }
  step := rtlRun 4
  arch s := s.arch
  setArch s st := { s with arch := st, pendingArch := st }
  word _ s' := s'.ir
  totals s := [("walks", s.arch.mmuWalks), ("merasure", s.merasure), ("mtoggle", s.mtoggle), ("trapped", s.arch.trapped.toNat)]

/-! ### Text -/

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def hexWord (w : BitVec 32) : String :=
  let digits := hex w.toNat
  "".pushn '0' (8 - digits.length) ++ digits

def parseHex (s : String) : Except String Nat :=
  s.foldl (init := if s.isEmpty then .error "missing number" else .ok 0) fun acc c => do
    let n ← acc
    if '0' ≤ c ∧ c ≤ '9' then .ok (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then .ok (16 * n + (c.toNat - 'a'.toNat + 10))
    else .error s!"not a hexadecimal number: {s}"

/-! ### Memory image -/

def dramBytes : Nat := 0x10000

def imageOffset (a : BitVec 64) : Nat := a.toNat - DRAM_BASE.toNat

def imageByte (image : ByteArray) (a : BitVec 64) : BitVec 8 :=
  if inDram a then BitVec.ofNat 8 (image.get! (imageOffset a)).toNat else 0#8

def writeBytes (image : ByteArray) (a : BitVec 64) (value count : Nat) : ByteArray :=
  (List.range count).foldl (init := image) fun img i =>
    img.set! (imageOffset a + i) (UInt8.ofNat ((value >>> (8 * i)) % 256))

/-- Aligned doublewords that the instruction `w` can write when it is executed in `st`. -/
def writtenDwords (st : Stage3State) (w : BitVec 32) : List (BitVec 64) :=
  let v1 := readReg3 st (w.extractLsb' 15 5)
  let v2 := readReg3 st (w.extractLsb' 20 5)
  let opcode := w.extractLsb' 0 7
  let store :=
    if opcode == 0b0100011#7 then
      let offset : BitVec 12 := w.extractLsb' 25 7 ++ w.extractLsb' 7 5
      match translateStage3 st.dataView (v1 + offset.signExtend 64) (1 <<< (w.extractLsb' 12 2).toNat) .write with
      | .ok pa => [pa, pa + 7#64]
      | _ => []
    else []
  -- `pp.zeroize` and a store to the zeroizer clear a doubleword of the vault.
  let vaultSlot (v : BitVec 64) := VAULT_BASE + (v &&& 0xFF8#64)
  let zeroized := if opcode == 0b0100011#7 || opcode == OPCODE_CUSTOM0 then [vaultSlot v1, vaultSlot v2] else []
  ((store ++ zeroized).map (· &&& ~~~7#64)).filter inDram |>.eraseDups

/-! ### Trace -/

def archCsrs (st : Stage3State) : List (String × BitVec 64) :=
  [ ("mstatus", st.mstatus), ("mtvec", st.mtvec), ("mepc", st.mepc), ("mcause", st.mcause), ("mtval", st.mtval)
  , ("satp", st.satp), ("pmpcfg0", st.pmpcfg0), ("pmpaddr0", st.pmpaddr0), ("pmpaddr1", st.pmpaddr1)
  , ("pmpaddr2", st.pmpaddr2), ("pmpaddr3", st.pmpaddr3), ("pmpaddr4", st.pmpaddr4), ("pmpaddr5", st.pmpaddr5)
  , ("pmpaddr6", st.pmpaddr6), ("pmpaddr7", st.pmpaddr7)
  , ("stvec", st.aux.stvec), ("sscratch", st.aux.sscratch), ("sepc", st.aux.sepc), ("scause", st.aux.scause)
  , ("stval", st.aux.stval), ("mscratch", st.aux.mscratch), ("menvcfg", st.aux.menvcfg), ("senvcfg", st.aux.senvcfg) ]

/-- The step from `a` to `b` was a trap that went to the handler. -/
def tookTrap (a b : Stage3State) : Bool :=
  b.privMode == PRIV_M && b.pc == (b.mtvec &&& ~~~3#64) && b.mepc == a.pc

def fetchFailed (a b : Stage3State) : Bool :=
  [CAUSE_FETCH_MISALIGNED, CAUSE_FETCH_FAULT, CAUSE_FETCH_PAGE_FAULT].contains b.mcause && b.mtval == a.pc

structure Program where
  name  : String
  steps : Nat
  image : ByteArray
  /-- Values of the interrupt lines for `lean-irq-sail`, one for each step. -/
  lines : Array (BitVec 3) := #[]

/-- The changes of registers, memory, UART and CSRs in the step from `a` to `b`, the memory after it and the registers. -/
def changes (name : String) (a b : Stage3State) (written : List (BitVec 64)) (image : ByteArray) (checkAll : Bool) :
    IO (String × ByteArray × Array (BitVec 64)) := do
  let mut image := image
  let mut out := ""
  if b.pc != a.pc + 4#64 then out := out ++ s!" pc={hex b.pc.toNat}"
  if b.privMode != a.privMode then out := out ++ s!" priv={b.privMode.toNat}"
  let regs := (Array.range 32).map fun i => readReg3 b (BitVec.ofNat 5 i)
  for i in [1:32] do
    let v := regs.getD i 0#64
    if v != readReg3 a (BitVec.ofNat 5 i) then out := out ++ s!" x{i}={hex v.toNat}"
  if checkAll then
    for i in [0:dramBytes] do
      let addr := DRAM_BASE + BitVec.ofNat 64 i
      if b.mem addr != imageByte image addr && !written.contains (addr &&& ~~~7#64) then
        throw <| IO.userError s!"{name}: unexpected write to {hex addr.toNat} at pc {hex a.pc.toNat}"
  for addr in written.mergeSort (fun x y => x.toNat ≤ y.toNat) do
    let v := readU64 b.mem addr
    if v != readU64 a.mem addr then
      out := out ++ s!" [{hex addr.toNat}]={hex v.toNat}"
      image := writeBytes image addr v.toNat 8
  for byte in b.uartTx.drop a.uartTx.length do out := out ++ s!" uart={hex byte.toNat}"
  for ((name, old), (_, new)) in (archCsrs a).zip (archCsrs b) do
    if new != old then out := out ++ s!" {name}={hex new.toNat}"
  return (out, image, regs)

/-- `b` with registers and memory taken from arrays. -/
def rebuilt (b : Stage3State) (image : ByteArray) (regs : Array (BitVec 64)) : Stage3State :=
  { b with regs := (fun r => regs.getD r.toNat 0#64), mem := imageByte image }

/-- Address, word and mode of the instruction in the step from `a` to `b`, and the exception if there was one. -/
def instructionText (a b : Stage3State) (word : BitVec 32) : String :=
  let trap := tookTrap a b
  s!"{hex a.pc.toNat} {if trap && fetchFailed a b then "-" else hexWord word} {a.privMode.toNat}" ++
    if trap then s!" trap={b.mcause.toNat}:{hex b.mtval.toNat}" else ""

def runProgram (m : Model) (p : Program) (checkAll : Bool) : IO String := do
  let mut image := p.image
  let mut s := m.init (let img := image; { mem := imageByte img })
  let mut out := s!"program {p.name}\n"
  let mut result := "limit"
  for _ in [0:p.steps] do
    let a := m.arch s
    let s' := m.step s
    let b := m.arch s'
    let word := m.word s s'
    let written := if tookTrap a b && fetchFailed a b then [] else writtenDwords a word
    let (text, image', regs) ← changes p.name a b written image checkAll
    out := out ++ instructionText a b word ++ text ++ "\n"
    image := image'
    s := m.setArch s' (rebuilt b image regs)
    if b.halted then
      result := "halt"
      break
  let totals := (m.totals s).map fun (name, n) => s!" {name}={hex (n % 2 ^ 64)}"
  return out ++ s!"end {result}" ++ String.join totals ++ "\n"

/-- The machine with interrupts. Step `i` sees the interrupt lines `lines[i]`. -/
def runIrqProgram (p : Program) (lines : List Char) : IO String := do
  let mut image := p.image
  let mut m : IrqState := { base := (let img := image; { mem := imageByte img }) }
  let mut out := s!"program {p.name}\n"
  for c in lines do
    let l := BitVec.ofNat 3 (c.toNat - '0'.toNat)
    let a := m.base
    let m' := stepIrq l m
    let b := m'.base
    if a.halted then
      out := out ++ s!"{hex a.pc.toNat} {if b.halted then "idle" else "wake"} {a.privMode.toNat}"
      if b.pc != a.pc then throw <| IO.userError s!"{p.name}: `wfi` changes the program counter"
    let mut word := none
    if !a.halted then
      match m.taken l with
      | some code => out := out ++ s!"{hex a.pc.toNat} irq {a.privMode.toNat} code={code.toNat}"
      | none =>
        word := some (leanIsa.word a a)
        out := out ++ instructionText a b (leanIsa.word a a)
    let written := match word with
      | some w => if tookTrap a b && fetchFailed a b then [] else writtenDwords a w
      | none => []
    -- A step without an instruction does not go on to the next one.
    let (text, image', regs) ← changes p.name (if a.halted then { a with pc := a.pc - 4#64 } else a) b written image false
    out := out ++ text
    if m'.mie != m.mie then out := out ++ s!" mie={hex m'.mie.toNat}"
    if m'.soft != m.soft then out := out ++ s!" soft={hex m'.soft.toNat}"
    out := out ++ s!" cycle={hex (readCsr3 b CSR_MCYCLE).toNat} instret={hex (readCsr3 b CSR_MINSTRET).toNat}\n"
    image := image'
    m := { m' with base := rebuilt b image regs }
  return out ++ "end lines\n"

/-- The machine with interrupts and a programmable CLINT timer. Step `i` sees `(ext, tick)` from `samples[i]`. -/
def runClintProgram (p : Program) (samples : List (BitVec 1 × BitVec 64)) : IO String := do
  let mut image := p.image
  let mut m : ClintState := { irq := { base := (let img := image; { mem := imageByte img }) } }
  let mut out := s!"program {p.name}\n"
  for (ext, tick) in samples do
    let smp : Sample := ⟨ext, tick⟩
    let a := m.irq.base
    let m' := stepClint smp m
    let b := m'.irq.base
    if a.halted then
      out := out ++ s!"{hex a.pc.toNat} {if b.halted then "idle" else "wake"} {a.privMode.toNat}"
      if b.pc != a.pc then throw <| IO.userError s!"{p.name}: `wfi` changes the program counter"
    let mut word := none
    if !a.halted then
      match m.irq.taken (m.lines smp) with
      | some code => out := out ++ s!"{hex a.pc.toNat} irq {a.privMode.toNat} code={code.toNat}"
      | none =>
        word := some (leanIsa.word a a)
        out := out ++ instructionText a b (leanIsa.word a a)
    let written := match word with
      | some w => if (clintAccess a).isSome || (tookTrap a b && fetchFailed a b) then [] else writtenDwords a w
      | none => []
    let (text, image', regs) ← changes p.name (if a.halted then { a with pc := a.pc - 4#64 } else a) b written image false
    out := out ++ text
    if m'.irq.mie != m.irq.mie then out := out ++ s!" mie={hex m'.irq.mie.toNat}"
    if m'.irq.soft != m.irq.soft then out := out ++ s!" soft={hex m'.irq.soft.toNat}"
    if m'.msip != m.msip then out := out ++ s!" msip={hex m'.msip.toNat}"
    if m'.mtimecmp != m.mtimecmp then out := out ++ s!" mtimecmp={hex m'.mtimecmp.toNat}"
    if m'.offset != m.offset then out := out ++ s!" offset={hex m'.offset.toNat}"
    out := out ++ s!" cycle={hex (readCsr3 b CSR_MCYCLE).toNat} instret={hex (readCsr3 b CSR_MINSTRET).toNat}\n"
    image := image'
    m := { m' with irq := { m'.irq with base := rebuilt b image regs } }
  return out ++ "end samples\n"

/-- One line for each step of `stepIrq`: program counter and mode before it, `irq=<code>` if an interrupt is taken, `halted=1`
    if the machine waits after the step, and what has changed. -/
def runSailProgram (p : Program) : IO String := do
  let mut image := p.image
  let mut s : IrqState := { base := let img := image; { mem := imageByte img } }
  let mut out := s!"program {p.name}\n"
  for lines in p.lines do
    let a := s.base
    let s' := stepIrq lines s
    let b := s'.base
    out := out ++ s!"{hex a.pc.toNat} {a.privMode.toNat}"
    if !a.halted then
      if let some code := s.taken lines then out := out ++ s!" irq={code.toNat}"
    if b.halted then out := out ++ " halted=1"
    if b.pc != a.pc then out := out ++ s!" pc={hex b.pc.toNat}"
    if b.privMode != a.privMode then out := out ++ s!" priv={b.privMode.toNat}"
    let regs := (Array.range 32).map fun i => readReg3 b (BitVec.ofNat 5 i)
    for i in [1:32] do
      let v := regs.getD i 0#64
      if v != readReg3 a (BitVec.ofNat 5 i) then out := out ++ s!" x{i}={hex v.toNat}"
    let word := match translateStage3 a a.pc 4 .exec with
      | .ok pa => readU32 a.mem pa
      | _ => 0#32
    for addr in (writtenDwords a word).mergeSort (fun x y => x.toNat ≤ y.toNat) do
      let v := readU64 b.mem addr
      if v != readU64 a.mem addr then
        out := out ++ s!" [{hex addr.toNat}]={hex v.toNat}"
        image := writeBytes image addr v.toNat 8
    let csrs (m : IrqState) := archCsrs m.base ++ [("mie", m.mie), ("mip", m.soft)]
    for ((name, old), (_, new)) in (csrs s).zip (csrs s') do
      if new != old then out := out ++ s!" {name}={hex new.toNat}"
    out := out ++ "\n"
    s := { s' with base := { b with regs := (fun r => regs.getD r.toNat 0#64), mem := (let img := image; imageByte img) } }
  return out ++ "end limit\n"

/-! ### Programs -/

def emptyImage : ByteArray := ByteArray.mk (Array.replicate dramBytes 0)

/-- `program <name> <steps>` starts a program; `@<address> <word> ...` puts words into its memory. `lines <digits>` gives the
    values of the interrupt lines, one digit for each step. -/
def parseLine (ps : Array Program) (line : String) : Except String (Array Program) := do
  match (line.splitOn " ").filter (· ≠ "") with
  | [] => return ps
  | ["program", name, steps] =>
    let some n := steps.toNat? | throw s!"bad step count: {line}"
    return ps.push { name, steps := n, image := emptyImage }
  | first :: words =>
    if first.startsWith "#" then return ps
    let some p := ps.back? | throw s!"text before the first program: {line}"
    if first == "lines" then
      let digits := (String.join words).toList.map fun c => BitVec.ofNat 3 (c.toNat - '0'.toNat)
      return ps.pop.push { p with lines := digits.toArray }
    unless first.startsWith "@" do throw s!"unknown line: {line}"
    let mut addr ← parseHex (String.ofList (first.toList.drop 1))
    let mut image := p.image
    for word in words do
      if addr < DRAM_BASE.toNat || DRAM_BASE.toNat + dramBytes < addr + 4 then throw s!"outside DRAM: {line}"
      image := writeBytes image (BitVec.ofNat 64 addr) (← parseHex word) 4
      addr := addr + 4
    return ps.pop.push { p with image }

/-- Runs `one` for every program in the file, with its number. -/
def run (label path : String) (one : Program → Nat → IO String) : IO Unit := do
  let out ← IO.getStdout
  out.putStr s!"# lockstep trace 1 {label}\n"
  let file ← IO.FS.Handle.mk path .read
  let mut pending : Array Program := #[]
  let mut count := 0
  -- One program at a time, so that only one image is in memory.
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.startsWith "program " then
      for p in pending do
        out.putStr (← one p count)
        count := count + 1
      pending := #[]
    match parseLine pending line with
    | .ok ps => pending := ps
    | .error e => throw <| IO.userError s!"{path}: {e}"
  for p in pending do
    out.putStr (← one p count)

def runModel (m : Model) (label path : String) (checkEvery : Nat) : IO Unit :=
  run label path fun p count => runProgram m p (checkEvery != 0 && count % checkEvery == 0)

def runIrqs (path linesPath : String) : IO Unit := do
  let samples := (← IO.FS.lines linesPath).map (·.splitOn " ")
  run "lean-irq" path fun p count => do
    let some [name, digits] := samples[count]? | throw <| IO.userError s!"{linesPath}: nothing for {p.name}"
    unless name == p.name do throw <| IO.userError s!"{linesPath}: {name} in place of {p.name}"
    runIrqProgram p digits.toList

def parseClintSamples (s : String) : Except String (List (BitVec 1 × BitVec 64)) := do
  if s.isEmpty then return []
  let mut out : Array (BitVec 1 × BitVec 64) := #[]
  for tok in s.splitOn "," do
    match tok.splitOn ":" with
    | [eStr, tStr] =>
      let e ← parseHex eStr
      let t ← parseHex tStr
      out := out.push (BitVec.ofNat 1 e, BitVec.ofNat 64 t)
    | _ => throw s!"bad sample token: {tok}"
  return out.toList

def runClints (path samplesPath : String) : IO Unit := do
  let lines := (← IO.FS.lines samplesPath).map (·.splitOn " ")
  run "lean-clint" path fun p count => do
    let some [name, payload] := lines[count]? | throw <| IO.userError s!"{samplesPath}: nothing for {p.name}"
    unless name == p.name do throw <| IO.userError s!"{samplesPath}: {name} in place of {p.name}"
    match parseClintSamples payload with
    | .ok smps => runClintProgram p smps
    | .error e => throw <| IO.userError s!"{samplesPath} ({p.name}): {e}"

end PhysProofSoC.LockstepTrace

open PhysProofSoC.LockstepTrace in
def main (args : List String) : IO UInt32 := do
  let usage := "usage: lockstep_trace lean-isa|lean-soc <programs> [compare all memory in every n-th program]\n\
    \x20      lockstep_trace lean-irq <programs> <lines>\n\
    \x20      lockstep_trace lean-clint <programs> <samples>\n\
    \x20      lockstep_trace lean-irq-sail <programs>"
  if ["lean-irq-sail"] == args.take 1 && args.length == 2 then
    run "lean-irq-sail" (args.getD 1 "") fun p _ => runSailProgram p
    return 0
  if let ["lean-irq", path, lines] := args then
    runIrqs path lines
    return 0
  if let ["lean-clint", path, samples] := args then
    runClints path samples
    return 0
  let some (model, path, every) := (match args with
    | [m, p] => some (m, p, 0)
    | [m, p, n] => n.toNat?.map (m, p, ·)
    | _ => none) | do IO.eprintln usage; return 2
  match model with
  | "lean-isa" => runModel leanIsa model path every
  | "lean-soc" => runModel leanSoc model path every
  | _ => do IO.eprintln usage; return 2
  return 0
