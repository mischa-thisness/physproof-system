import Init

/-!
# PhysProofOS.CartPoleBytecode — the committed RV64IM CartPole payload computes its integer network

`import Init` only: no `BitVec`, no Mathlib, no `native_decide`, no `bv_decide`, no `sorry`. The
headline theorems use the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The kernel
runs the large computations itself (`decide +kernel`).

The theorems are about the 1,106 bytes of `metal/integration/vm-integration/fixtures/cartpole4d_rv64im.pcbm`,
the 4D CartPole controller emitted by `emit_verified_metal_pcbm_zoh` of `physproof-forge`
(`control/polytope_crown_nd.py`): 72 header bytes, 242 straight-line RV64IM instruction words and a
66-byte VMP1 container. `fixture_sha256` recomputes their SHA-256 in the kernel; it is the value pinned
in `flight.rs`.

1. **Model (Part 2).** A self-contained model of exactly the instructions the payload uses (`lui`,
   `addi`, `xori`, `slli`, `srli`, `srai`, `add`, `sub`, `and`, `mul`, `ld`, `sd`, `ecall`), decoded
   from the words. It is not `PhysProofISA.Stage3Isa` and not the official ISA model. Registers hold the
   signed value of a 64-bit word; every result wraps modulo `2^64`, `srai` is a floor shift in two's
   complement. A fetch outside `[CODE_BASE, CODE_BASE + 4 · 242)` or misaligned, any other word, and a
   load or store that is not an 8-aligned doubleword inside the arena `[ARENA_BASE, ARENA_BASE + 64 KiB)`
   fault. Memory is a map of aligned doublewords; `ecall` halts if `a7 = 93` and faults otherwise. A
   flag `ovf` records whether an `add`, `sub`, `mul`, `addi` or `slli` ever had a result outside the
   signed 64-bit range (it does not change the results).
2. **Network (Part 3).** `cartpoleNet` is `eval_mlp4_exact_q20` with `u_clamp_q20 = 4194304`: 4 → 8 → 1,
   Q4.11 weights scaled to Q20 (those of the embedded CartPole certificate), floor shift by 20 after
   each dot product, ReLU, output clamp.
3. **Headline (Part 7).** `cartpole_bytecode_correct : CorrectOn cartpoleWords (InBox wideBox)`: for every
   Q20 state `x` with `|x_i| ≤ 2^39` stored at arena `+0, +8, +16, +24`, and for all other register and
   memory contents, the run from `CODE_BASE` is still running after 241 steps and halts at step 242
   (so the `ecall` with `a7 = 93` is the 242nd instruction), `ovf` stays false, and `a0` and the arena
   doubleword at `+32` equal `cartpoleNet x`. Since every step that leaves a window faults, all fetches
   lie in the code window and all loads and stores in the arena. `cartpole_bytecode_correct_certified`
   restricts this to `certBox`, an outward box around the certificate's parallelotope `T(domain_z)`.
4. **Method (Parts 5 and 6).** `check` executes the words symbolically: each register holds an
   expression over the four inputs and an integer interval. It rejects any interval that leaves the
   signed 64-bit range, and recognises the branchless ReLU (`srai 63`, `xori -1`, `and`). `check_sound`
   proves that acceptance implies `CorrectOn`. The final expression must equal `specE`, which
   `specE_eval` proves equal to `cartpoleNet`.
5. **Negative control (Part 8).** `mutantWords` changes byte 3 of word 9 (file offset 111) from `0x20` to
   `0x00`: `addi t2, t2, 512` becomes `addi t2, t2, 0`, the first weight of hidden neuron 0 drops by one
   Q4.11 step. `mutant_not_correct` shows that `CorrectOn` fails for it already on `certBox`: on the
   flight start state the mutant returns `101051`, `cartpoleNet` gives `101132`.

Not covered: the official RV64 model, timing, interrupts, privilege changes, caches, compressed or
misaligned accesses (they fault here), the Rust loader and VM that run the payload, and the closed
loop. That the certified sublevel set lies in `T(domain_z)`, and the outward rounding of `certBox`,
come from `physproof-forge` and are not proved here. The box `|x_i| ≤ 2^39` contains far more than the
physically meaningful states; the theorem holds on all of it.
-/

namespace PhysProofOS.CartPoleBytecode

/-! ### Part 1: The committed bytes

`fixtureHeader`, `cartpoleWords` and `fixtureProof` are generated from the fixture by
`scripts/extract_cartpole_words.py`, which also checks them (`--check`). Independently of the script,
`fixture_sha256` recomputes in the kernel the SHA-256 of the 1,106 bytes they encode, and it equals
`CARTPOLE4D_RV64IM_SHA256` of `metal/integration/vm-integration/src/flight.rs`. -/

def CODE_BASE : Nat := 0x80020000
def ARENA_BASE : Nat := 0x80030000
def ARENA_SIZE : Nat := 0x10000

def fixtureHeader : List Nat := [
  0x50, 0x43, 0x42, 0x4d, 0x01, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0xc8, 0x03, 0x00, 0x00, 0x42, 0x00, 0x00, 0x00,
  0xf2, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x80,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x90, 0x90, 0xfa, 0x09, 0xaf, 0xc7, 0x87, 0xdb]

def cartpoleWords : List Nat := [
  0x40018337, 0x00131313, 0x00033403, 0x00833483, 0x01033903, 0x01833983, 0x00000a13, 0x00000293,
  0x000933b7, 0x20038393, 0x02838e33, 0x01c282b3, 0x0008e3b7, 0x80038393, 0x02938e33, 0x01c282b3,
  0x002563b7, 0xe0038393, 0x03238e33, 0x01c282b3, 0x000943b7, 0x60038393, 0x03338e33, 0x01c282b3,
  0x4142d293, 0x000a63b7, 0x60038393, 0x007282b3, 0x43f2de93, 0xfffece93, 0x01d2f2b3, 0x001723b7,
  0xc0038393, 0x02538e33, 0x01ca0a33, 0x00000293, 0xfff6d3b7, 0xe0038393, 0x02838e33, 0x01c282b3,
  0xfff733b7, 0x80038393, 0x02938e33, 0x01c282b3, 0xffdaa3b7, 0x03238e33, 0x01c282b3, 0xfff6c3b7,
  0xa0038393, 0x03338e33, 0x01c282b3, 0x4142d293, 0x000a63b7, 0x60038393, 0x007282b3, 0x43f2de93,
  0xfffece93, 0x01d2f2b3, 0xffe8e3b7, 0x40038393, 0x02538e33, 0x01ca0a33, 0x00000293, 0x000843b7,
  0x60038393, 0x02838e33, 0x01c282b3, 0x0006a3b7, 0x80038393, 0x02938e33, 0x01c282b3, 0x001f93b7,
  0xa0038393, 0x03238e33, 0x01c282b3, 0x000713b7, 0x40038393, 0x03338e33, 0x01c282b3, 0x4142d293,
  0x000a63b7, 0x60038393, 0x007282b3, 0x43f2de93, 0xfffece93, 0x01d2f2b3, 0x001723b7, 0xa0038393,
  0x02538e33, 0x01ca0a33, 0x00000293, 0xfff7c3b7, 0xa0038393, 0x02838e33, 0x01c282b3, 0xfff973b7,
  0x80038393, 0x02938e33, 0x01c282b3, 0xffe073b7, 0x60038393, 0x03238e33, 0x01c282b3, 0xfff8f3b7,
  0xc0038393, 0x03338e33, 0x01c282b3, 0x4142d293, 0x000a63b7, 0x60038393, 0x007282b3, 0x43f2de93,
  0xfffece93, 0x01d2f2b3, 0xffe8e3b7, 0x60038393, 0x02538e33, 0x01ca0a33, 0x00000293, 0x000123b7,
  0x40038393, 0x02838e33, 0x01c282b3, 0x0001a3b7, 0xe0038393, 0x02938e33, 0x01c282b3, 0x001633b7,
  0x80038393, 0x03238e33, 0x01c282b3, 0x000523b7, 0xa0038393, 0x03338e33, 0x01c282b3, 0x4142d293,
  0xfffe43b7, 0xa0038393, 0x007282b3, 0x43f2de93, 0xfffece93, 0x01d2f2b3, 0x000443b7, 0x40038393,
  0x02538e33, 0x01ca0a33, 0x00000293, 0xfffeb3b7, 0x20038393, 0x02838e33, 0x01c282b3, 0xfffe63b7,
  0x02938e33, 0x01c282b3, 0xffe9e3b7, 0xa0038393, 0x03238e33, 0x01c282b3, 0xfffaf3b7, 0x80038393,
  0x03338e33, 0x01c282b3, 0x4142d293, 0xfffe43b7, 0x80038393, 0x007282b3, 0x43f2de93, 0xfffece93,
  0x01d2f2b3, 0xfffbc3b7, 0xc0038393, 0x02538e33, 0x01ca0a33, 0x00000293, 0x0004c3b7, 0x60038393,
  0x02838e33, 0x01c282b3, 0x0002c3b7, 0xe0038393, 0x02938e33, 0x01c282b3, 0x000cd3b7, 0x03238e33,
  0x01c282b3, 0x0005e3b7, 0x40038393, 0x03338e33, 0x01c282b3, 0x4142d293, 0xfffe43b7, 0x80038393,
  0x007282b3, 0x43f2de93, 0xfffece93, 0x01d2f2b3, 0x000443b7, 0xc0038393, 0x02538e33, 0x01ca0a33,
  0x00000293, 0xfffb43b7, 0xa0038393, 0x02838e33, 0x01c282b3, 0xfffd43b7, 0x20038393, 0x02938e33,
  0x01c282b3, 0xfff333b7, 0x03238e33, 0x01c282b3, 0xfffa23b7, 0xc0038393, 0x03338e33, 0x01c282b3,
  0x4142d293, 0xfffe43b7, 0x80038393, 0x007282b3, 0x43f2de93, 0xfffece93, 0x01d2f2b3, 0xfffbc3b7,
  0x40038393, 0x02538e33, 0x01ca0a33, 0x414a5513, 0x00400ab7, 0x015502b3, 0x43f2de93, 0xfffece93,
  0x01d2f2b3, 0x015a8f33, 0x405f0f33, 0x43ff5e93, 0xfffece93, 0x01df7f33, 0x41ea8533, 0x02a33023,
  0x05d00893, 0x00000073]

def fixtureProof : List Nat := [
  0x56, 0x4d, 0x50, 0x31, 0x01, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00,
  0x07, 0x00, 0x00, 0x00, 0x13, 0x00, 0x00, 0x00, 0x0b, 0x00, 0x00, 0x00,
  0x56, 0x4a, 0xe4, 0x09, 0x90, 0x90, 0xfa, 0x09, 0x84, 0x35, 0xe7, 0xf8,
  0x02, 0x00, 0x04, 0x00, 0x06, 0x00, 0x08, 0x00, 0x0a, 0x00, 0x0c, 0x00,
  0x03, 0x05, 0x07, 0x09, 0x0b, 0x0d, 0x00, 0x61, 0x08, 0x00, 0x01, 0x02,
  0x03, 0x04, 0x05, 0x06, 0x07, 0x00]

def leBytes : List Nat → List Nat
  | [] => []
  | w :: ws => w % 256 :: (w / 256) % 256 :: (w / 65536) % 256 :: (w / 16777216) % 256 :: leBytes ws

def fixtureBytes : List Nat := fixtureHeader ++ leBytes cartpoleWords ++ fixtureProof

def rotr (x n : Nat) : Nat := (x >>> n) ||| ((x <<< (32 - n)) % 4294967296)
def shaK : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
def shaH0 : List Nat := [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | w :: _, 0 => w
  | _ :: ws, n + 1 => nthD ws n
def ssig0 (x : Nat) : Nat := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def ssig1 (x : Nat) : Nat := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
def bsig0 (x : Nat) : Nat := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def bsig1 (x : Nat) : Nat := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def extend : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, win =>
    let w := (ssig1 (nthD win 14) + nthD win 9 + ssig0 (nthD win 1) + nthD win 0) % 4294967296
    w :: extend n (win.tail ++ [w])
def schedule (blk : List Nat) : List Nat := blk ++ extend 48 blk
def shaRound (st : List Nat) (kw : Nat × Nat) : List Nat :=
  match st with
  | [a, b, c, d, e, f, g, h] =>
    let t1 := (h + bsig1 e + ((e &&& f) ^^^ ((4294967295 - e) &&& g)) + kw.1 + kw.2) % 4294967296
    let t2 := (bsig0 a + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))) % 4294967296
    [(t1 + t2) % 4294967296, a, b, c, (d + t1) % 4294967296, e, f, g]
  | _ => st
def compress (hs blk : List Nat) : List Nat :=
  let st := (shaK.zip (schedule blk)).foldl shaRound hs
  (hs.zip st).map (fun p => (p.1 + p.2) % 4294967296)
def beWords : List Nat → List Nat
  | a :: b :: c :: d :: rest => (a * 16777216 + b * 65536 + c * 256 + d) :: beWords rest
  | _ => []
def shaBlocks : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, ws => if ws.isEmpty then [] else ws.take 16 :: shaBlocks n (ws.drop 16)
def zeros : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zeros n
def beBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => beBytes n (v / 256) ++ [v % 256]
def pad (msg : List Nat) : List Nat :=
  msg ++ [0x80] ++ zeros ((119 - msg.length % 64) % 64) ++ beBytes 8 (msg.length * 8)
def sha256 (msg : List Nat) : List Nat :=
  let p := pad msg
  (shaBlocks (p.length / 64) (beWords p)).foldl compress shaH0

theorem fixture_sha256 :
    fixtureBytes.length = 1106 ∧ cartpoleWords.length = 242 ∧
    sha256 fixtureBytes = [0x9daaef7f, 0x519c263f, 0xc6c2c8e3, 0xa47ea8b7,
                           0xd05a4d60, 0x4c7ac19e, 0xd032533b, 0x9a690b8e] := by
  decide +kernel

def leField (bs : List Nat) (off n : Nat) : Nat :=
  ((bs.drop off).take n).foldr (fun b acc => b + 256 * acc) 0

/-- The `.pcbm` v1 header: magic `PCBM`, version 1, entry offset 0, `.text` size `4 · 242`, VMP1 size
66, and the arena window `ARENA_BASE`, `ARENA_SIZE` that `arenaOK` below admits. -/
theorem fixture_header_fields :
    fixtureHeader.take 4 = [0x50, 0x43, 0x42, 0x4d] ∧ leField fixtureHeader 4 4 = 1 ∧
    leField fixtureHeader 12 4 = 0 ∧ leField fixtureHeader 16 4 = 4 * cartpoleWords.length ∧
    leField fixtureHeader 20 4 = fixtureProof.length ∧
    leField fixtureHeader 32 8 = ARENA_BASE ∧ leField fixtureHeader 40 8 = ARENA_SIZE := by
  decide +kernel

/-! ### Part 2: A 64-bit model of the RV64IM instructions that the payload uses -/


def InRange (v : Int) : Prop := -9223372036854775808 ≤ v ∧ v < 9223372036854775808

def inRangeB (v : Int) : Bool := decide (-9223372036854775808 ≤ v) && decide (v < 9223372036854775808)

def wrap (v : Int) : Int := (v + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

def toU (v : Int) : Nat := (v % 18446744073709551616).toNat

def ofU (n : Nat) : Int := if n < 9223372036854775808 then (n : Int) else (n : Int) - 18446744073709551616

def bitAnd (a b : Int) : Int := ofU (toU a &&& toU b)

def bitXor (a b : Int) : Int := ofU (toU a ^^^ toU b)

inductive Op where
  | add | sub | mul | and | xor | sll | srl | sra
  deriving DecidableEq

def alu : Op → Int → Int → Int × Bool
  | .add, a, b => (wrap (a + b), !inRangeB (a + b))
  | .sub, a, b => (wrap (a - b), !inRangeB (a - b))
  | .mul, a, b => (wrap (a * b), !inRangeB (a * b))
  | .and, a, b => (bitAnd a b, false)
  | .xor, a, b => (bitXor a b, false)
  | .sll, a, b => (wrap (a * 2 ^ (toU b % 64)), !inRangeB (a * 2 ^ (toU b % 64)))
  | .srl, a, b => (ofU (toU a >>> (toU b % 64)), false)
  | .sra, a, b => (wrap a / 2 ^ (toU b % 64), false)

inductive Instr where
  | opi (op : Op) (rd rs1 : Nat) (imm : Int)
  | opr (op : Op) (rd rs1 rs2 : Nat)
  | lui (rd : Nat) (imm : Int)
  | ld (rd rs1 : Nat) (imm : Int)
  | sd (rs1 rs2 : Nat) (imm : Int)
  | ecall
  deriving DecidableEq

def sext (bits : Nat) (v : Nat) : Int :=
  if v < 2 ^ (bits - 1) then (v : Int) else (v : Int) - 2 ^ bits

def decode (w : Nat) : Option Instr :=
  let op := w % 128
  let rd := (w / 128) % 32
  let f3 := (w / 4096) % 8
  let rs1 := (w / 32768) % 32
  let rs2 := (w / 1048576) % 32
  let f7 := w / 33554432
  let f6 := w / 67108864
  let immI := sext 12 (w / 1048576)
  let sh : Int := ((w / 1048576) % 64 : Nat)
  if 4294967296 ≤ w then none
  else if op = 0x37 then some (.lui rd (sext 32 ((w / 4096) * 4096)))
  else if op = 0x13 then
    if f3 = 0 then some (.opi .add rd rs1 immI)
    else if f3 = 4 then some (.opi .xor rd rs1 immI)
    else if f3 = 1 ∧ f6 = 0 then some (.opi .sll rd rs1 sh)
    else if f3 = 5 ∧ f6 = 0 then some (.opi .srl rd rs1 sh)
    else if f3 = 5 ∧ f6 = 16 then some (.opi .sra rd rs1 sh)
    else none
  else if op = 0x33 then
    if f7 = 0 ∧ f3 = 0 then some (.opr .add rd rs1 rs2)
    else if f7 = 32 ∧ f3 = 0 then some (.opr .sub rd rs1 rs2)
    else if f7 = 0 ∧ f3 = 7 then some (.opr .and rd rs1 rs2)
    else if f7 = 1 ∧ f3 = 0 then some (.opr .mul rd rs1 rs2)
    else none
  else if op = 0x03 ∧ f3 = 3 then some (.ld rd rs1 immI)
  else if op = 0x23 ∧ f3 = 3 then some (.sd rs1 rs2 (sext 12 (f7 * 32 + rd)))
  else if w = 0x73 then some .ecall
  else none

structure Mach where
  pc : Nat
  regs : Nat → Int
  mem : Nat → Int
  ovf : Bool

inductive Out where
  | run (m : Mach)
  | halt (m : Mach)
  | fault

def Mach.reg (m : Mach) (r : Nat) : Int := if r = 0 then 0 else wrap (m.regs r)

def setReg (regs : Nat → Int) (rd : Nat) (v : Int) : Nat → Int := fun r => if r = rd then v else regs r

def arenaOK (addr : Nat) : Bool :=
  decide (ARENA_BASE ≤ addr) && decide (addr + 8 ≤ ARENA_BASE + ARENA_SIZE) && decide (addr % 8 = 0)

def nth : List Nat → Nat → Option Nat
  | [], _ => none
  | w :: _, 0 => some w
  | _ :: ws, n + 1 => nth ws n

def fetch (code : List Nat) (pc : Nat) : Option Nat :=
  if CODE_BASE ≤ pc ∧ pc % 4 = 0 then nth code ((pc - CODE_BASE) / 4) else none

def execInstr : Instr → Mach → Out
  | .opi op rd rs1 imm, m =>
    let r := alu op (m.reg rs1) imm
    .run { m with pc := m.pc + 4, regs := setReg m.regs rd r.1, ovf := m.ovf || r.2 }
  | .opr op rd rs1 rs2, m =>
    let r := alu op (m.reg rs1) (m.reg rs2)
    .run { m with pc := m.pc + 4, regs := setReg m.regs rd r.1, ovf := m.ovf || r.2 }
  | .lui rd imm, m => .run { m with pc := m.pc + 4, regs := setReg m.regs rd (wrap imm) }
  | .ld rd rs1 imm, m =>
    let addr := toU (m.reg rs1 + imm)
    if arenaOK addr then .run { m with pc := m.pc + 4, regs := setReg m.regs rd (wrap (m.mem addr)) }
    else .fault
  | .sd rs1 rs2 imm, m =>
    let addr := toU (m.reg rs1 + imm)
    if arenaOK addr then .run { m with pc := m.pc + 4, mem := setReg m.mem addr (m.reg rs2) }
    else .fault
  | .ecall, m => if m.reg 17 = 93 then .halt m else .fault

def step (code : List Nat) (m : Mach) : Out :=
  match fetch code m.pc with
  | none => .fault
  | some w =>
    match decode w with
    | none => .fault
    | some i => execInstr i m

def run (code : List Nat) : Nat → Mach → Out
  | 0, m => .run m
  | n + 1, m =>
    match step code m with
    | .run m' => run code n m'
    | o => o

def initMach (regs mem : Nat → Int) : Mach := ⟨CODE_BASE, regs, mem, false⟩

/-! ### Part 3: The integer network -/

abbrev In4 := Int × Int × Int × Int

def relu (a : Int) : Int := if 0 < a then a else 0

def dot4 (w x : In4) : Int := w.1 * x.1 + w.2.1 * x.2.1 + w.2.2.1 * x.2.2.1 + w.2.2.2 * x.2.2.2

def U_CLAMP : Int := 4194304

def B2 : Int := 0

def layer : List (In4 × Int × Int) := [
  ((602624, 579584, 2448896, 607744), 681472, 1514496),
  ((-602624, -579584, -2449408, -607744), 681472, -1514496),
  ((542208, 432128, 2066944, 463872), 681472, 1513984),
  ((-542208, -432128, -2066944, -463872), 681472, -1513984),
  ((74752, 105984, 1452032, 334336), -116224, 279552),
  ((-85504, -106496, -1451520, -333824), -116736, -279552),
  ((312832, 179712, 839680, 386048), -116736, 277504),
  ((-312832, -179712, -839680, -386048), -116736, -277504)]

def hiddenSum (x : In4) : Int :=
  layer.foldl (fun acc n => acc + n.2.2 * relu (dot4 n.1 x / 2 ^ 20 + n.2.1)) 0

def clampU (u : Int) : Int := if u < -U_CLAMP then -U_CLAMP else if U_CLAMP < u then U_CLAMP else u

def cartpoleNet (x : In4) : Int := clampU (hiddenSum x / 2 ^ 20 + B2)

/-! ### Part 4: The statement -/

def CorrectOn (code : List Nat) (inBox : In4 → Prop) : Prop :=
  ∀ x : In4, inBox x → ∀ regs mem : Nat → Int,
    mem ARENA_BASE = x.1 → mem (ARENA_BASE + 8) = x.2.1 →
    mem (ARENA_BASE + 16) = x.2.2.1 → mem (ARENA_BASE + 24) = x.2.2.2 →
    (∃ m, run code 241 (initMach regs mem) = .run m) ∧
    ∃ m, run code 242 (initMach regs mem) = .halt m ∧ m.ovf = false ∧ m.reg 17 = 93 ∧
      m.reg 10 = cartpoleNet x ∧ m.mem (ARENA_BASE + 32) = cartpoleNet x

structure Box where
  lo : In4
  hi : In4

def InBox (b : Box) (x : In4) : Prop :=
  b.lo.1 ≤ x.1 ∧ x.1 ≤ b.hi.1 ∧ b.lo.2.1 ≤ x.2.1 ∧ x.2.1 ≤ b.hi.2.1 ∧
  b.lo.2.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ b.hi.2.2.1 ∧ b.lo.2.2.2 ≤ x.2.2.2 ∧ x.2.2.2 ≤ b.hi.2.2.2

/-! ### Part 5: Symbolic execution with intervals -/

inductive Expr where
  | const (c : Int)
  | inp (i : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | sra (a : Expr) (k : Nat)
  | bnot (a : Expr)
  | relu (a : Expr)
  deriving DecidableEq

def sel (x : In4) : Nat → Int
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | _ => x.2.2.2

def Expr.eval (x : In4) : Expr → Int
  | .const c => c
  | .inp i => sel x i
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .sra a k => a.eval x / 2 ^ k
  | .bnot a => -a.eval x - 1
  | .relu a => CartPoleBytecode.relu (a.eval x)

def Expr.asConst : Expr → Option Int
  | .const c => some c
  | _ => none

structure AV where
  e : Expr
  lo : Int
  hi : Int

def mkAV (e : Expr) (lo hi : Int) : Option AV :=
  if inRangeB lo && inRangeB hi then some ⟨e, lo, hi⟩ else none

def constFold (op : Op) (ca cb : Int) : Option AV :=
  if (alu op ca cb).2 then none else mkAV (.const (alu op ca cb).1) (alu op ca cb).1 (alu op ca cb).1

def sLo (c lo hi : Int) : Int := if 0 ≤ c then c * lo else c * hi
def sHi (c lo hi : Int) : Int := if 0 ≤ c then c * hi else c * lo

def sGen (op : Op) (a b : AV) : Option AV :=
  match op with
  | .add => mkAV (.add a.e b.e) (a.lo + b.lo) (a.hi + b.hi)
  | .sub => mkAV (.sub a.e b.e) (a.lo - b.hi) (a.hi - b.lo)
  | .mul =>
    match a.e.asConst with
    | some c => mkAV (.mul (.const c) b.e) (sLo c b.lo b.hi) (sHi c b.lo b.hi)
    | none =>
      match b.e.asConst with
      | some c => mkAV (.mul a.e (.const c)) (sLo c a.lo a.hi) (sHi c a.lo a.hi)
      | none => none
  | .sra =>
    match b.e.asConst with
    | some k =>
      if decide (0 ≤ k) && decide (k < 64) then
        mkAV (.sra a.e k.toNat) (a.lo / 2 ^ k.toNat) (a.hi / 2 ^ k.toNat)
      else none
    | none => none
  | .xor =>
    match b.e.asConst with
    | some c =>
      if decide (c = -1) && decide (-1 ≤ a.lo) && decide (a.hi ≤ 0) then
        mkAV (.bnot a.e) (-a.hi - 1) (-a.lo - 1)
      else none
    | none => none
  | .and =>
    if decide (b.e = .bnot (.sra a.e 63)) then
      mkAV (.relu a.e) (CartPoleBytecode.relu a.lo) (CartPoleBytecode.relu a.hi)
    else none
  | .sll => none
  | .srl => none

def salu (op : Op) (a b : AV) : Option AV :=
  match a.e.asConst, b.e.asConst with
  | some ca, some cb => constFold op ca cb
  | _, _ => sGen op a b

structure SState where
  pc : Nat
  regs : Nat → Option AV
  mem : Nat → Option AV

inductive SOut where
  | run (s : SState)
  | halt (s : SState)

def sread (s : SState) (r : Nat) : Option AV := if r = 0 then some ⟨.const 0, 0, 0⟩ else s.regs r

def setR (s : SState) (rd : Nat) (v : AV) : SState :=
  if rd = 0 then { s with pc := s.pc + 4 }
  else { s with pc := s.pc + 4, regs := fun r => if r = rd then some v else s.regs r }

def symExec (i : Instr) (s : SState) : Option SOut :=
  match i with
  | .opi op rd rs1 imm =>
    match sread s rs1, mkAV (.const imm) imm imm with
    | some a, some b =>
      match salu op a b with
      | some c => some (.run (setR s rd c))
      | none => none
    | _, _ => none
  | .opr op rd rs1 rs2 =>
    match sread s rs1, sread s rs2 with
    | some a, some b =>
      match salu op a b with
      | some c => some (.run (setR s rd c))
      | none => none
    | _, _ => none
  | .lui rd imm =>
    match mkAV (.const imm) imm imm with
    | some c => some (.run (setR s rd c))
    | none => none
  | .ld rd rs1 imm =>
    match sread s rs1 with
    | some a =>
      match a.e.asConst with
      | some ca =>
        if arenaOK (toU (ca + imm)) then
          match s.mem (toU (ca + imm)) with
          | some v => some (.run (setR s rd v))
          | none => none
        else none
      | none => none
    | none => none
  | .sd rs1 rs2 imm =>
    match sread s rs1, sread s rs2 with
    | some a, some b =>
      match a.e.asConst with
      | some ca =>
        if arenaOK (toU (ca + imm)) then
          some (.run { s with pc := s.pc + 4,
                              mem := fun q => if q = toU (ca + imm) then some b else s.mem q })
        else none
      | none => none
    | _, _ => none
  | .ecall =>
    match sread s 17 with
    | some a => if decide (a.e = .const 93) then some (.halt s) else none
    | none => none

def symStep (code : List Nat) (s : SState) : Option SOut :=
  match fetch code s.pc with
  | none => none
  | some w =>
    match decode w with
    | none => none
    | some i => symExec i s

def symRun (code : List Nat) : Nat → SState → Option SOut
  | 0, s => some (.run s)
  | n + 1, s =>
    match symStep code s with
    | some (.run s') => symRun code n s'
    | o => o

def boxOK (b : Box) : Bool :=
  inRangeB b.lo.1 && inRangeB b.hi.1 && inRangeB b.lo.2.1 && inRangeB b.hi.2.1 &&
  inRangeB b.lo.2.2.1 && inRangeB b.hi.2.2.1 && inRangeB b.lo.2.2.2 && inRangeB b.hi.2.2.2

def sInit (b : Box) : SState where
  pc := CODE_BASE
  regs := fun _ => none
  mem := fun q =>
    if q = ARENA_BASE then some ⟨.inp 0, b.lo.1, b.hi.1⟩
    else if q = ARENA_BASE + 8 then some ⟨.inp 1, b.lo.2.1, b.hi.2.1⟩
    else if q = ARENA_BASE + 16 then some ⟨.inp 2, b.lo.2.2.1, b.hi.2.2.1⟩
    else if q = ARENA_BASE + 24 then some ⟨.inp 3, b.lo.2.2.2, b.hi.2.2.2⟩
    else none

def dotE (w : In4) : Expr :=
  .add (.add (.add (.add (.const 0) (.mul (.const w.1) (.inp 0))) (.mul (.const w.2.1) (.inp 1)))
    (.mul (.const w.2.2.1) (.inp 2))) (.mul (.const w.2.2.2) (.inp 3))

def hiddenE : Expr :=
  layer.foldl (fun acc n => .add acc (.mul (.const n.2.2) (.relu (.add (.sra (dotE n.1) 20) (.const n.2.1))))) (.const 0)

def specE : Expr :=
  .sub (.const U_CLAMP) (.relu (.sub (.const (2 * U_CLAMP))
    (.relu (.add (.sra hiddenE 20) (.const U_CLAMP)))))

def check (b : Box) (code : List Nat) : Bool :=
  boxOK b &&
  (match symRun code 241 (sInit b) with
   | some (.run _) => true
   | _ => false) &&
  (match symRun code 242 (sInit b) with
   | some (.halt s) =>
     match s.regs 10, s.mem (ARENA_BASE + 32) with
     | some a, some c => decide (a.e = specE) && decide (c.e = specE)
     | _, _ => false
   | _ => false)


/-! ### Part 6: Soundness of the symbolic execution -/

theorem wrap_id {v : Int} (h1 : -9223372036854775808 ≤ v) (h2 : v < 9223372036854775808) :
    wrap v = v := by
  unfold wrap; omega

theorem inRangeB_true {v : Int} (h1 : -9223372036854775808 ≤ v) (h2 : v < 9223372036854775808) :
    inRangeB v = true := by
  simp [inRangeB, h1, h2]

def Good (x : In4) (a : AV) (v : Int) : Prop :=
  v = a.e.eval x ∧ a.lo ≤ v ∧ v ≤ a.hi ∧ -9223372036854775808 ≤ a.lo ∧ a.hi < 9223372036854775808

theorem mkAV_spec {e : Expr} {lo hi : Int} {c : AV} (h : mkAV e lo hi = some c) :
    c = ⟨e, lo, hi⟩ ∧ -9223372036854775808 ≤ lo ∧ hi < 9223372036854775808 := by
  unfold mkAV at h
  split at h
  · rename_i hc
    simp only [inRangeB, Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    exact ⟨rfl, hc.1.1, hc.2.2⟩
  · cases h

theorem good_mk {x : In4} {e : Expr} {lo hi v : Int} {c : AV} (h : mkAV e lo hi = some c)
    (hv : v = e.eval x) (h1 : lo ≤ v) (h2 : v ≤ hi) : Good x c v := by
  obtain ⟨rfl, h3, h4⟩ := mkAV_spec h
  exact ⟨hv, h1, h2, h3, h4⟩

theorem asConst_eq {e : Expr} {c : Int} (h : e.asConst = some c) : e = .const c := by
  cases e <;> simp [Expr.asConst] at h
  subst h; rfl

theorem good_const {x : In4} {a : AV} {v c : Int} (g : Good x a v) (h : a.e.asConst = some c) :
    v = c := by
  have := g.1; rw [asConst_eq h] at this; exact this

theorem two_pow_63 : (2 : Int) ^ 63 = 9223372036854775808 := by decide

theorem toU_neg_one : toU (-1) = 2 ^ 64 - 1 := by decide

theorem bitAnd_neg_one {v : Int} (h1 : -9223372036854775808 ≤ v) (h2 : v < 9223372036854775808) :
    bitAnd v (-1) = v := by
  unfold bitAnd
  rw [toU_neg_one, Nat.and_two_pow_sub_one_eq_mod]
  unfold ofU toU
  simp only [Nat.reducePow]
  split <;> omega

theorem bitAnd_zero (v : Int) : bitAnd v 0 = 0 := by
  unfold bitAnd
  rw [show toU 0 = 0 by decide, Nat.and_zero]
  decide

theorem bitAnd_relu {v : Int} (h1 : -9223372036854775808 ≤ v) (h2 : v < 9223372036854775808) :
    bitAnd v (-(v / 2 ^ 63) - 1) = relu v := by
  rw [two_pow_63]
  by_cases hv : 0 ≤ v
  · have : v / 9223372036854775808 = 0 := by omega
    rw [this, show -(0 : Int) - 1 = -1 by decide, bitAnd_neg_one h1 h2]
    unfold relu; split <;> omega
  · have : v / 9223372036854775808 = -1 := by omega
    rw [this, show -(-1 : Int) - 1 = 0 by decide, bitAnd_zero]
    unfold relu; split <;> omega

theorem relu_mono {a b : Int} (h : a ≤ b) : relu a ≤ relu b := by
  unfold relu; split <;> split <;> omega

theorem scale_bounds {c lo hi v : Int} (h1 : lo ≤ v) (h2 : v ≤ hi) :
    sLo c lo hi ≤ c * v ∧ c * v ≤ sHi c lo hi := by
  unfold sLo sHi
  split
  · rename_i hc
    exact ⟨Int.mul_le_mul_of_nonneg_left h1 hc, Int.mul_le_mul_of_nonneg_left h2 hc⟩
  · rename_i hc
    have hc' : c ≤ 0 := by omega
    exact ⟨Int.mul_le_mul_of_nonpos_left hc' h2, Int.mul_le_mul_of_nonpos_left hc' h1⟩

theorem toU_small {k : Int} (h0 : 0 ≤ k) (h1 : k < 64) : toU k % 64 = k.toNat := by
  unfold toU; omega

theorem good_lit {x : In4} {e : Expr} {lo hi v : Int} (hv : v = e.eval x) (h1 : lo ≤ v) (h2 : v ≤ hi)
    (h3 : -9223372036854775808 ≤ lo) (h4 : hi < 9223372036854775808) : Good x ⟨e, lo, hi⟩ v :=
  ⟨hv, h1, h2, h3, h4⟩

theorem sGen_sound {x : In4} {op : Op} {a b c : AV} {va vb : Int} (h : sGen op a b = some c)
    (ga : Good x a va) (gb : Good x b vb) :
    Good x c (alu op va vb).1 ∧ (alu op va vb).2 = false := by
  obtain ⟨ea, la, ua, ra1, ra2⟩ := ga
  obtain ⟨eb, lb, ub, rb1, rb2⟩ := gb
  cases op with
  | add =>
    obtain ⟨rfl, h3, h4⟩ := mkAV_spec h
    have r1 : -9223372036854775808 ≤ va + vb := by omega
    have r2 : va + vb < 9223372036854775808 := by omega
    have hres : alu .add va vb = (va + vb, false) := by
      simp only [alu, wrap_id r1 r2, inRangeB_true r1 r2, Bool.not_true]
    rw [hres]
    exact ⟨good_lit (by simp [Expr.eval, ea, eb]) (by omega) (by omega) h3 h4, rfl⟩
  | sub =>
    obtain ⟨rfl, h3, h4⟩ := mkAV_spec h
    have r1 : -9223372036854775808 ≤ va - vb := by omega
    have r2 : va - vb < 9223372036854775808 := by omega
    have hres : alu .sub va vb = (va - vb, false) := by
      simp only [alu, wrap_id r1 r2, inRangeB_true r1 r2, Bool.not_true]
    rw [hres]
    exact ⟨good_lit (by simp [Expr.eval, ea, eb]) (by omega) (by omega) h3 h4, rfl⟩
  | mul =>
    simp only [sGen] at h
    split at h
    · rename_i k hk
      obtain ⟨rfl, h3, h4⟩ := mkAV_spec h
      have hva : va = k := by rw [ea, asConst_eq hk]; rfl
      subst hva
      obtain ⟨s1, s2⟩ := scale_bounds (c := va) lb ub
      have r1 : -9223372036854775808 ≤ va * vb := by omega
      have r2 : va * vb < 9223372036854775808 := by omega
      have hres : alu .mul va vb = (va * vb, false) := by
        simp only [alu, wrap_id r1 r2, inRangeB_true r1 r2, Bool.not_true]
      rw [hres]
      exact ⟨good_lit (by simp [Expr.eval, eb]) s1 s2 h3 h4, rfl⟩
    · split at h
      · rename_i k hk
        obtain ⟨rfl, h3, h4⟩ := mkAV_spec h
        have hvb : vb = k := by rw [eb, asConst_eq hk]; rfl
        subst hvb
        obtain ⟨s1, s2⟩ := scale_bounds (c := vb) la ua
        rw [Int.mul_comm vb va] at s1 s2
        have r1 : -9223372036854775808 ≤ va * vb := by omega
        have r2 : va * vb < 9223372036854775808 := by omega
        have hres : alu .mul va vb = (va * vb, false) := by
          simp only [alu, wrap_id r1 r2, inRangeB_true r1 r2, Bool.not_true]
        rw [hres]
        exact ⟨good_lit (by simp [Expr.eval, ea]) s1 s2 h3 h4, rfl⟩
      · cases h
  | sra =>
    simp only [sGen] at h
    split at h
    · rename_i k hk
      split at h
      · rename_i hk2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk2
        obtain ⟨rfl, h3, h4⟩ := mkAV_spec h
        have hvb : vb = k := by rw [eb, asConst_eq hk]; rfl
        subst hvb
        have hp : (0 : Int) < 2 ^ vb.toNat := Int.pow_pos (by decide)
        have r1 : -9223372036854775808 ≤ va := by omega
        have r2 : va < 9223372036854775808 := by omega
        have hres : alu .sra va vb = (va / 2 ^ vb.toNat, false) := by
          simp only [alu, wrap_id r1 r2, toU_small hk2.1 hk2.2]
        rw [hres]
        exact ⟨good_lit (by simp [Expr.eval, ea]) (Int.ediv_le_ediv hp la) (Int.ediv_le_ediv hp ua) h3 h4, rfl⟩
      · cases h
    · cases h
  | xor =>
    simp only [sGen] at h
    split at h
    · rename_i k hk
      split at h
      · rename_i hk2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk2
        obtain ⟨⟨hk1, hlo⟩, hhi⟩ := hk2
        obtain ⟨rfl, h3, h4⟩ := mkAV_spec h
        have hvb : vb = k := by rw [eb, asConst_eq hk]; rfl
        subst hvb; subst hk1
        have hcases : va = -1 ∨ va = 0 := by omega
        rcases hcases with hv | hv
        · have hres : alu .xor va (-1) = (0, false) := by rw [hv]; decide
          rw [hres]
          exact ⟨good_lit (by simp [Expr.eval, ← ea, hv]) (by omega) (by omega) h3 h4, rfl⟩
        · have hres : alu .xor va (-1) = (-1, false) := by rw [hv]; decide
          rw [hres]
          exact ⟨good_lit (by simp [Expr.eval, ← ea, hv]) (by omega) (by omega) h3 h4, rfl⟩
      · cases h
    · cases h
  | and =>
    simp only [sGen] at h
    split at h
    · rename_i hpat
      simp only [decide_eq_true_eq] at hpat
      obtain ⟨rfl, h3, h4⟩ := mkAV_spec h
      have r1 : -9223372036854775808 ≤ va := by omega
      have r2 : va < 9223372036854775808 := by omega
      have hvb : vb = -(va / 2 ^ 63) - 1 := by rw [eb, hpat, ea]; rfl
      have hres : alu .and va vb = (relu va, false) := by
        simp only [alu, hvb, bitAnd_relu r1 r2]
      rw [hres]
      exact ⟨good_lit (by simp [Expr.eval, ea]) (relu_mono la) (relu_mono ua) h3 h4, rfl⟩
    · cases h
  | sll => simp [sGen] at h
  | srl => simp [sGen] at h

theorem salu_sound {x : In4} {op : Op} {a b c : AV} {va vb : Int} (h : salu op a b = some c)
    (ga : Good x a va) (gb : Good x b vb) :
    Good x c (alu op va vb).1 ∧ (alu op va vb).2 = false := by
  unfold salu at h
  split at h
  · rename_i ca cb ha hb
    have hva := good_const ga ha
    have hvb := good_const gb hb
    subst hva; subst hvb
    unfold constFold at h
    split at h
    · cases h
    · rename_i hov
      refine ⟨good_mk h (by simp [Expr.eval]) (Int.le_refl _) (Int.le_refl _), ?_⟩
      simpa using hov
  · exact sGen_sound h ga gb

structure Rel (x : In4) (s : SState) (m : Mach) : Prop where
  pc : m.pc = s.pc
  ovf : m.ovf = false
  regs : ∀ r av, r ≠ 0 → s.regs r = some av → Good x av (m.regs r)
  mem : ∀ q av, s.mem q = some av → Good x av (m.mem q)

theorem good_range {x : In4} {a : AV} {v : Int} (g : Good x a v) :
    -9223372036854775808 ≤ v ∧ v < 9223372036854775808 := by
  obtain ⟨_, h1, h2, h3, h4⟩ := g; omega

theorem good_wrap {x : In4} {a : AV} {v : Int} (g : Good x a v) : Good x a (wrap v) := by
  rw [wrap_id (good_range g).1 (good_range g).2]; exact g

theorem sread_sound {x : In4} {s : SState} {m : Mach} {r : Nat} {av : AV} (hR : Rel x s m)
    (h : sread s r = some av) : Good x av (m.reg r) := by
  unfold sread at h
  unfold Mach.reg
  split at h
  · rename_i hr
    cases h
    simp only [hr, ite_true]
    exact ⟨rfl, Int.le_refl _, Int.le_refl _, by decide, by decide⟩
  · rename_i hr
    simp only [hr, ite_false]
    exact good_wrap (hR.regs r av hr h)

theorem rel_setR {x : In4} {s : SState} {m : Mach} {rd : Nat} {c : AV} {v : Int}
    (hR : Rel x s m) (g : Good x c v) (m' : Mach) (hpc : m'.pc = m.pc + 4) (hov : m'.ovf = false)
    (hr : m'.regs = setReg m.regs rd v) (hm : m'.mem = m.mem) : Rel x (setR s rd c) m' := by
  unfold setR
  split
  · rename_i hrd
    refine ⟨by rw [hpc, hR.pc], hov, ?_, ?_⟩
    · intro r av hr0 hs
      have hne : r ≠ rd := by omega
      rw [hr]; simp only [setReg, hne, ite_false]
      exact hR.regs r av hr0 hs
    · intro q av hs; rw [hm]; exact hR.mem q av hs
  · refine ⟨by rw [hpc, hR.pc], hov, ?_, ?_⟩
    · intro r av hr0 hs
      rw [hr]; simp only [setReg]
      by_cases hrr : r = rd
      · simp only [hrr, ite_true] at hs ⊢; cases hs; exact g
      · simp only [hrr, ite_false] at hs ⊢; exact hR.regs r av hr0 hs
    · intro q av hs; rw [hm]; exact hR.mem q av hs

def ORel (x : In4) : SOut → Out → Prop
  | .run s, .run m => Rel x s m
  | .halt s, .halt m => Rel x s m
  | _, _ => False

theorem symExec_sound {x : In4} {i : Instr} {s : SState} {m : Mach} {so : SOut}
    (h : symExec i s = some so) (hR : Rel x s m) : ORel x so (execInstr i m) := by
  cases i with
  | opi op rd rs1 imm =>
    simp only [symExec] at h
    split at h
    · rename_i a b ha hb
      split at h
      · rename_i c hc
        cases h
        have ga := sread_sound hR ha
        have gb : Good x b imm := good_mk hb rfl (Int.le_refl _) (Int.le_refl _)
        obtain ⟨gc, hov⟩ := salu_sound hc ga gb
        simp only [execInstr, ORel]
        exact rel_setR hR gc _ rfl (by simp [hR.ovf, hov]) rfl rfl
      · cases h
    · cases h
  | opr op rd rs1 rs2 =>
    simp only [symExec] at h
    split at h
    · rename_i a b ha hb
      split at h
      · rename_i c hc
        cases h
        obtain ⟨gc, hov⟩ := salu_sound hc (sread_sound hR ha) (sread_sound hR hb)
        simp only [execInstr, ORel]
        exact rel_setR hR gc _ rfl (by simp [hR.ovf, hov]) rfl rfl
      · cases h
    · cases h
  | lui rd imm =>
    simp only [symExec] at h
    split at h
    · rename_i c hc
      cases h
      have gc : Good x c imm := good_mk hc rfl (Int.le_refl _) (Int.le_refl _)
      simp only [execInstr, ORel]
      exact rel_setR hR (good_wrap gc) _ rfl hR.ovf rfl rfl
    · cases h
  | ld rd rs1 imm =>
    simp only [symExec] at h
    split at h
    · rename_i a ha
      split at h
      · rename_i ca hca
        have hb : m.reg rs1 = ca := good_const (sread_sound hR ha) hca
        split at h
        · rename_i hok
          split at h
          · rename_i v hv
            cases h
            simp only [execInstr, hb, hok, ite_true, ORel]
            exact rel_setR hR (good_wrap (hR.mem _ v hv)) _ rfl hR.ovf rfl rfl
          · cases h
        · cases h
      · cases h
    · cases h
  | sd rs1 rs2 imm =>
    simp only [symExec] at h
    split at h
    · rename_i a b ha hb
      split at h
      · rename_i ca hca
        have hbase : m.reg rs1 = ca := good_const (sread_sound hR ha) hca
        split at h
        · rename_i hok
          cases h
          simp only [execInstr, hbase, hok, ite_true, ORel]
          refine ⟨by simp [hR.pc], hR.ovf, hR.regs, ?_⟩
          intro q av hs
          simp only [setReg]
          by_cases hq : q = toU (ca + imm)
          · simp only [hq, ite_true] at hs ⊢; cases hs; exact sread_sound hR hb
          · simp only [hq, ite_false] at hs ⊢; exact hR.mem q av hs
        · cases h
      · cases h
    · cases h
  | ecall =>
    simp only [symExec] at h
    split at h
    · rename_i a ha
      split at h
      · rename_i h93
        cases h
        simp only [decide_eq_true_eq] at h93
        have g := sread_sound hR ha
        have h17 : m.reg 17 = 93 := by rw [g.1, h93]; rfl
        simp only [execInstr, h17, ite_true, ORel]
        exact hR
      · cases h
    · cases h

theorem symStep_sound {x : In4} {code : List Nat} {s : SState} {m : Mach} {so : SOut}
    (h : symStep code s = some so) (hR : Rel x s m) : ORel x so (step code m) := by
  unfold symStep at h
  unfold step
  rw [hR.pc]
  cases hf : fetch code s.pc with
  | none => rw [hf] at h; cases h
  | some w =>
    rw [hf] at h
    simp only at h ⊢
    cases hd : decode w with
    | none => rw [hd] at h; cases h
    | some i => rw [hd] at h; exact symExec_sound h hR

theorem symRun_sound {x : In4} {code : List Nat} :
    ∀ (n : Nat) (s : SState) (m : Mach) (so : SOut),
      symRun code n s = some so → Rel x s m → ORel x so (run code n m) := by
  intro n
  induction n with
  | zero =>
    intro s m so h hR
    simp only [symRun] at h
    cases h
    exact hR
  | succ n ih =>
    intro s m so h hR
    simp only [symRun] at h
    cases hs : symStep code s with
    | none => rw [hs] at h; cases h
    | some o =>
      rw [hs] at h
      have hstep := symStep_sound hs hR
      cases o with
      | run s' =>
        simp only at h
        cases hm : step code m with
        | run m' => rw [hm] at hstep; simp only [run, hm]; exact ih s' m' so h hstep
        | halt m' => rw [hm] at hstep; exact hstep.elim
        | fault => rw [hm] at hstep; exact hstep.elim
      | halt s' =>
        simp only at h
        cases h
        cases hm : step code m with
        | run m' => rw [hm] at hstep; exact hstep.elim
        | halt m' => rw [hm] at hstep; simp only [run, hm]; exact hstep
        | fault => rw [hm] at hstep; exact hstep.elim

theorem execInstr_halt {i : Instr} {m m' : Mach} (h : execInstr i m = .halt m') : m'.reg 17 = 93 := by
  cases i with
  | ecall =>
    simp only [execInstr] at h
    split at h
    · rename_i h93; cases h; exact h93
    · cases h
  | ld rd rs1 imm =>
    simp only [execInstr] at h
    split at h <;> cases h
  | sd rs1 rs2 imm =>
    simp only [execInstr] at h
    split at h <;> cases h
  | opi => simp [execInstr] at h
  | opr => simp [execInstr] at h
  | lui => simp [execInstr] at h

theorem step_halt {code : List Nat} {m m' : Mach} (h : step code m = .halt m') : m'.reg 17 = 93 := by
  unfold step at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact execInstr_halt h

theorem run_halt {code : List Nat} :
    ∀ (n : Nat) (m m' : Mach), run code n m = .halt m' → m'.reg 17 = 93 := by
  intro n
  induction n with
  | zero => intro m m' h; simp [run] at h
  | succ n ih =>
    intro m m' h
    simp only [run] at h
    split at h
    · rename_i m'' _; exact ih m'' m' h
    · exact step_halt h

theorem rel_init {x : In4} {b : Box} {regs mem : Nat → Int} (hb : boxOK b = true) (hx : InBox b x)
    (h0 : mem ARENA_BASE = x.1) (h1 : mem (ARENA_BASE + 8) = x.2.1)
    (h2 : mem (ARENA_BASE + 16) = x.2.2.1) (h3 : mem (ARENA_BASE + 24) = x.2.2.2) :
    Rel x (sInit b) (initMach regs mem) := by
  simp only [boxOK, inRangeB, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := hx
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro r av _ hs; simp [sInit] at hs
  · intro q av hs
    simp only [sInit] at hs
    simp only [initMach]
    split at hs
    · rename_i hq; cases hs; subst hq; rw [h0]
      exact good_lit rfl hx0 hx1 (by omega) (by omega)
    · split at hs
      · rename_i hq; cases hs; subst hq; rw [h1]
        exact good_lit rfl hx2 hx3 (by omega) (by omega)
      · split at hs
        · rename_i hq; cases hs; subst hq; rw [h2]
          exact good_lit rfl hx4 hx5 (by omega) (by omega)
        · split at hs
          · rename_i hq; cases hs; subst hq; rw [h3]
            exact good_lit rfl hx6 hx7 (by omega) (by omega)
          · cases hs

theorem dotE_eval (w x : In4) : (dotE w).eval x = dot4 w x := by
  simp [dotE, Expr.eval, dot4, sel]

theorem foldl_eval (x : In4) :
    ∀ (l : List (In4 × Int × Int)) (acc : Expr),
      (l.foldl (fun acc n => .add acc (.mul (.const n.2.2) (.relu (.add (.sra (dotE n.1) 20) (.const n.2.1))))) acc).eval x =
      l.foldl (fun acc n => acc + n.2.2 * relu (dot4 n.1 x / 2 ^ 20 + n.2.1)) (acc.eval x) := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons n l ih =>
    intro acc
    simp only [List.foldl]
    rw [ih]
    simp [Expr.eval, dotE_eval]

theorem clamp_idiom (u : Int) :
    U_CLAMP - relu (2 * U_CLAMP - relu (u + U_CLAMP)) = clampU u := by
  unfold clampU relu U_CLAMP
  split <;> split <;> split <;> (try split) <;> omega

theorem specE_eval (x : In4) : specE.eval x = cartpoleNet x := by
  have hh : hiddenE.eval x = hiddenSum x := foldl_eval x layer (.const 0)
  simp only [specE, Expr.eval, hh, cartpoleNet, B2, Int.add_zero]
  exact clamp_idiom _

/-- The checker `check` is sound: if it accepts a box and a list of words, the words compute
`cartpoleNet` on every input of the box, in the sense of `CorrectOn`. -/
theorem check_sound {b : Box} {code : List Nat} (h : check b code = true) :
    CorrectOn code (InBox b) := by
  intro x hx regs mem h0 h1 h2 h3
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hb, h241⟩, h242⟩ := h
  have hR := rel_init (regs := regs) hb hx h0 h1 h2 h3
  constructor
  · split at h241
    · rename_i s' hs
      have hO := symRun_sound 241 _ _ _ hs hR
      cases hr : run code 241 (initMach regs mem) with
      | run m => exact ⟨m, rfl⟩
      | halt m => rw [hr] at hO; exact hO.elim
      | fault => rw [hr] at hO; exact hO.elim
    · cases h241
  · split at h242
    · rename_i s hs
      split at h242
      · rename_i a c ha hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h242
        obtain ⟨hae, hce⟩ := h242
        have hO := symRun_sound 242 _ _ _ hs hR
        cases hr : run code 242 (initMach regs mem) with
        | run m => rw [hr] at hO; exact hO.elim
        | fault => rw [hr] at hO; exact hO.elim
        | halt m =>
          rw [hr] at hO
          have ga := hO.regs 10 a (by decide) ha
          have gc := hO.mem (ARENA_BASE + 32) c hc
          refine ⟨m, rfl, hO.ovf, run_halt 242 _ _ hr, ?_, ?_⟩
          · have hreg : m.reg 10 = m.regs 10 := by
              simp only [Mach.reg]
              exact wrap_id (good_range ga).1 (good_range ga).2
            rw [hreg, ga.1, hae, specE_eval]
          · rw [gc.1, hce, specE_eval]
      · cases h242
    · cases h242

/-! ### Part 7: The theorems about the committed payload -/

/-- The headline box: every coordinate of the Q20 state in `[-2^39, 2^39]`. -/
def wideBox : Box :=
  ⟨(-549755813888, -549755813888, -549755813888, -549755813888),
   (549755813888, 549755813888, 549755813888, 549755813888)⟩

theorem cartpole_check_wide : check wideBox cartpoleWords = true := by decide +kernel

/-- **Headline.** For every Q20 state `x` with `|x_i| ≤ 2^39` in the arena at `+0..+24`, and for every
other register and memory content, the 242 committed words run from `CODE_BASE` reach `ecall` with
`a7 = 93` after exactly 242 steps, every fetch lies in the code window and every load and store in the
arena (otherwise `step` faults), no add, sub, mul, addi or slli leaves the signed 64-bit range, and
`a0` and the arena doubleword at `+32` both equal `cartpoleNet x`. -/
theorem cartpole_bytecode_correct : CorrectOn cartpoleWords (InBox wideBox) :=
  check_sound cartpole_check_wide

/-- The parallelotope `T(domain_z)` of the embedded CartPole certificate, as an outward-rounded box:
`certBound i = (Σ_j |T_ij| · 377856) / 2^20 + 1` with the certificate's `T` (Q20) and `domain_z`
radius `377856` (Q20). The certified sublevel set lies inside `T(domain_z)` (checked in
`physproof-forge`, not here). -/
def certT : List (List Int) :=
  [[342960, -576104, 16298, 59749], [0, 1130217, -1649676, -2070031],
   [0, 0, 553344, -374566], [0, 0, 0, 4262634]]

def certBound (row : List Int) : Int := (row.foldl (fun acc t => acc + (t.natAbs : Int)) 0 * 377856) / 2 ^ 20 + 1

def certBox : Box :=
  ⟨(-358590, -1747678, -334374, -1536047), (358590, 1747678, 334374, 1536047)⟩

theorem certBox_bounds : certT.map certBound = [358590, 1747678, 334374, 1536047] := by decide +kernel

theorem certBox_sub_wide (x : In4) (h : InBox certBox x) : InBox wideBox x := by
  simp only [InBox, certBox, wideBox] at h ⊢; omega

theorem cartpole_bytecode_correct_certified : CorrectOn cartpoleWords (InBox certBox) := by
  intro x hx
  exact cartpole_bytecode_correct x (certBox_sub_wide x hx)

/-! ### Part 8: Negative control — one byte of one weight -/

theorem nth_set_ne : ∀ (l : List Nat) (i k v : Nat), k ≠ i → nth (l.set i v) k = nth l k
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: ws, i + 1, k + 1, v, h => nth_set_ne ws i k v (by omega)

/-- Word 9 is `addi t2, t2, 512`, the low part of the first weight `602624 = 0x93000 + 512` of hidden
neuron 0 (`lui t2, 0x93` is word 8). Its byte 3 (file offset `72 + 9·4 + 3 = 111`) is `0x20`; the
mutant sets it to `0x00`, so the word becomes `addi t2, t2, 0` and the weight `602112`, one Q4.11
step lower. -/
def mutantWords : List Nat := cartpoleWords.set 9 0x00038393

theorem mutant_one_byte :
    nth cartpoleWords 9 = some 0x20038393 ∧ nth mutantWords 9 = some 0x00038393 ∧
    0x20038393 - 0x00038393 = 0x20 * 2 ^ 24 ∧ mutantWords.length = cartpoleWords.length ∧
    decode 0x20038393 = some (.opi .add 7 7 512) ∧ decode 0x00038393 = some (.opi .add 7 7 0) ∧
    ∀ k, k ≠ 9 → nth mutantWords k = nth cartpoleWords k := by
  refine ⟨by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, fun k hk => nth_set_ne cartpoleWords 9 k 0x00038393 hk⟩

/-- The flight initial state of `flight.rs` (`CARTPOLE4D_INIT_STATE_Q20`), inside `certBox`. -/
def xInit : In4 := (114739, -152186, 109600, -406517)

def memInit : Nat → Int := fun q =>
  if q = ARENA_BASE then 114739 else if q = ARENA_BASE + 8 then -152186
  else if q = ARENA_BASE + 16 then 109600 else if q = ARENA_BASE + 24 then -406517 else 0

def outA0 : Out → Option Int
  | .halt m => some (m.reg 10)
  | _ => none

theorem net_xInit : cartpoleNet xInit = 101132 := by decide +kernel

theorem original_xInit : outA0 (run cartpoleWords 242 (initMach (fun _ => 0) memInit)) = some 101132 := by
  decide +kernel

theorem mutant_xInit : outA0 (run mutantWords 242 (initMach (fun _ => 0) memInit)) = some 101051 := by
  decide +kernel

theorem mutant_not_correct : ¬ CorrectOn mutantWords (InBox certBox) := by
  intro h
  have hx : InBox certBox xInit := by simp only [InBox, certBox, xInit]; decide
  obtain ⟨_, m, hrun, _, _, h10, _⟩ := h xInit hx (fun _ => 0) memInit rfl rfl rfl rfl
  have hc := mutant_xInit
  rw [hrun] at hc
  simp only [outA0, Option.some.injEq] at hc
  rw [h10, net_xInit] at hc
  cases hc

theorem mutant_not_correct_wide : ¬ CorrectOn mutantWords (InBox wideBox) :=
  fun h => mutant_not_correct (fun x hx => h x (certBox_sub_wide x hx))

end PhysProofOS.CartPoleBytecode
