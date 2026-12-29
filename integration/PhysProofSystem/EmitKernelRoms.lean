import PhysProofOS.Stage3Sv39Ipc
import PhysProofOS.Isolation
import PhysProofOS.PreemptStrictRom
import PhysProofOS.RoundRobinRom
import PhysProofOS.RoundRobinIsolation

/-!
# PhysProofSystem.EmitKernelRoms — Exact Lean-to-JSON Kernel ROM & Payload Emitter (`lake exe emit_kernel_roms`)

Emits the exact 32-bit machine words for all verified Stage-3 kernel ROMs
(`bootStage3SuperoptRom`, `bootStage3PreemptStrictRom`, `bootStage3RoundRobinRom`) and all
verified Domain A / Domain B user payloads (`domAPayload`, `domBPayload`, `sends1`, `flips`,
`loads0`, `rrWitnessDomA`, `rrWitnessDomB`, `rrCleanExitPayload`, infinite loop, `ebreak`)
directly from Lean to stdout as JSON so `silicon/scripts/core_kernel_verilog.py` tests the
exact verified machine words on printed Verilog `pp_rv64im_clint_core.v` with zero hand-copied hex.
-/

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.PreemptStrict
open PhysProofOS.RoundRobin

private def u32Hex (w : BitVec 32) : String :=
  let digits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let rec go : Nat → Nat → List Char → String
    | 0, _, acc => String.ofList acc
    | k + 1, v, acc => go k (v / 16) (digits[v % 16]! :: acc)
  go 8 w.toNat []

private def wordsJson (ws : List (BitVec 32)) : String :=
  "[" ++ String.intercalate "," (ws.map fun w => s!"\"0x{u32Hex w}\"") ++ "]"

def main : IO Unit := do
  let json :=
    "{\n" ++
    "  \"roms\": {\n" ++
    s!"    \"superopt\": {wordsJson bootStage3SuperoptRom},\n" ++
    s!"    \"preempt_strict\": {wordsJson bootStage3PreemptStrictRom},\n" ++
    s!"    \"round_robin\": {wordsJson bootStage3RoundRobinRom}\n" ++
    "  },\n" ++
    "  \"payloads\": {\n" ++
    s!"    \"domA_demo\": {wordsJson domAPayload},\n" ++
    s!"    \"domB_demo\": {wordsJson domBPayload},\n" ++
    s!"    \"sends1\": {wordsJson PhysProofOS.Isolation.sends1},\n" ++
    s!"    \"flips\": {wordsJson PhysProofOS.Isolation.flips},\n" ++
    s!"    \"loads0\": {wordsJson PhysProofOS.Isolation.loads0},\n" ++
    s!"    \"infinite_loop\": {wordsJson [encJal 0#5 0#21]},\n" ++
    s!"    \"ebreak\": {wordsJson [encEbreak]},\n" ++
    s!"    \"clean_exit\": {wordsJson rrCleanExitPayload},\n" ++
    s!"    \"rr_witness_A\": {wordsJson rrWitnessDomA},\n" ++
    s!"    \"rr_witness_B\": {wordsJson rrWitnessDomB}\n" ++
    "  },\n" ++
    "  \"constants\": {\n" ++
    s!"    \"domA_code_base\": {DOMA_CODE_BASE.toNat},\n" ++
    s!"    \"domB_code_base\": {DOMB_CODE_BASE.toNat},\n" ++
    s!"    \"satp_domA\": {SATP_DOMA.toNat},\n" ++
    s!"    \"satp_domB\": {SATP_DOMB.toNat},\n" ++
    s!"    \"rr_switch_count_addr\": {RR_SWITCH_COUNT_ADDR.toNat}\n" ++
    "  }\n" ++
    "}\n"
  IO.print json
