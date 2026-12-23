import PhysProofOS.Stage3Sv39Ipc

/-!
# Mutation sweep over the Stage-3 kernel ROMs

Replaces one instruction word of a ROM by `nop`, for every word, and evaluates the two parts of
`passesStage3Contract` on the result. A word that can be removed without either part noticing is a
survivor: it is either not needed or not checked. Every survivor has to be listed below with the reason
why it survives. The sweep fails if it finds one that is not listed, and also if a listed one no longer
survives.

The cycle count of the contract is not used to reject a mutant: `passesStage3Boot` gets the cycle count
that the mutant itself needs. Otherwise a mutant could be rejected for its timing alone.

This is a test that evaluates the definitions with the Lean interpreter. It proves nothing.

Usage, in `os/`: `lake env lean --run scripts/stage3_nop_sweep.lean`
-/

open PhysProofISA.Rv64 PhysProofISA.Stage3Isa PhysProofOS.Stage3Sv39Ipc

def nopWord : BitVec 32 := 0x00000013#32

/-- Whether a ROM satisfies the contract, for the cycle count it needs itself. The boot run is done
    once up front, because most mutants already fail there: they do not reach the final `wfi`, print
    something else, or leave a register uncleared. -/
def acceptedByContract (rom : List (BitVec 32)) : Bool :=
  let boot := verifyStage3Trace STAGE3_FUEL (mkStage3State rom domAPayload domBPayload) true 0
  boot.1 && boot.2.2.halted && boot.2.2.uartTx == expectedUartStage3 &&
    passesStage3Contract rom boot.2.2.mcycle

structure Survivor where
  offset : Nat
  word   : BitVec 32
  reason : String

def noTlb : String := "sfence.vma: the model has no TLB, so a missing flush has no effect in it"
def afterWfi : String := "jump behind the final wfi: the model halts at the wfi"

structure Target where
  name      : String
  rom       : List (BitVec 32)
  cycles    : Nat
  survivors : List Survivor

def targets : List Target :=
  [ { name := "stage3_superopt", rom := bootStage3SuperoptRom, cycles := 330, survivors :=
      [ ⟨0x130, 0x12000073#32, noTlb⟩
      , ⟨0x1CC, 0x12000073#32, noTlb⟩
      , ⟨0x314, 0xFFDFF06F#32, afterWfi⟩ ] }
  , { name := "stage3_baseline", rom := bootStage3BaselineRom, cycles := 353, survivors :=
      [ ⟨0x194, 0x12000073#32, noTlb⟩
      , ⟨0x280, 0x12000073#32, noTlb⟩
      , ⟨0x454, 0x04D00313#32, "loads 'M' into t1 a second time: t1 still holds it from \"MMU_\""⟩
      , ⟨0x4A0, 0xFFDFF06F#32, afterWfi⟩ ] } ]

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Sweeps one ROM and returns the number of problems. -/
def sweep (t : Target) : IO Nat := do
  unless passesStage3Contract t.rom t.cycles do
    IO.eprintln s!"{t.name}: the unmodified ROM does not satisfy the contract"
    return 1
  let words := t.rom.toArray
  let tasks := (Array.range words.size).map fun i =>
    Task.spawn fun _ => words[i]! != nopWord && acceptedByContract (words.set! i nopWord).toList
  let mut found : List Nat := []
  for i in Array.range words.size do
    if tasks[i]!.get then found := found ++ [4 * i]
  let mut problems := 0
  for off in found do
    let word := words[off / 4]!
    match t.survivors.find? (fun s => s.offset == off && s.word == word) with
    | some s => IO.println s!"{t.name} {hex off} {hex word.toNat}: {s.reason}"
    | none =>
      IO.eprintln s!"{t.name} {hex off} {hex word.toNat}: NOT CHECKED by the contract and not explained"
      problems := problems + 1
  for s in t.survivors do
    unless found.contains s.offset && words[s.offset / 4]! == s.word do
      IO.eprintln s!"{t.name} {hex s.offset} {hex s.word.toNat}: listed as a survivor but did not survive"
      problems := problems + 1
  IO.println s!"{t.name}: {words.size} words, {found.length} survivors, {problems} problems"
  return problems

def main : IO UInt32 := do
  let mut problems := 0
  for t in targets do
    problems := problems + (← sweep t)
  return if problems == 0 then 0 else 1
