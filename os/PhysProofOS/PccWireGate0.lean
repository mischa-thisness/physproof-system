import Init

/-!
# PhysProofOS.PccWireGate0 — Pure-`CIC_0` Two-Speed Canonical Binary Wire Reference Monitor

Strictly pure Calculus of Inductive Constructions (`CIC_0`):
- `import Init` ONLY
- ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `Quot.lift`, ZERO `opaque`, ZERO `sorry`
- ZERO `BitVec`, ZERO `String`, ZERO `ofReduceBool`, ZERO `native_decide`, ZERO `bv_decide`, ZERO overlapping wildcards

Formalizes the Two-Speed Canonical Binary Wire Reference Monitor (`PP-0260`, Verified ROM #9):
1. **Two-Speed Actuation Split:** A read frame (`opCode = 0`) never actuates: it goes through the
   same decoder, and the gate then answers `false`, the same answer as for a refused frame. There is
   no cycle model in this file, so nothing is said about read latency. External writes/MMIO
   actuations pass through a total binary wire decoder + capability + Wegman-Carter $F_{P_{61}}$ gate.
2. **Canonical Binary Wire Framing (`encodeWireFrame0` / `decodeWireFrame0`):**
   Fixed little-endian byte framing (`magic = "PCWG"`, `version = 1`, `opCode`, `targetAddr : U64Le0`,
   `capFlags : U32Le0`, `wcTag : U64Le0`, `payloadLen : U16Le0`, `payloadBytes`, `0` trailing bytes)
   proved round-trip exact (`decodeWireFrame0 (encodeWireFrame0 f) = some f`), with an injective
   encoder. The other direction (every accepted byte string is the encoding of its frame) is not
   stated here.
3. **Four Example Checks Named After JSON Wire Parser Differentials (`DR-20261223-C00A`):**
   No JSON text, JSON parser or float is modelled. The checks are about this binary format only:
   - `D1` (duplicate key): one signed frame with an address outside the window is refused;
   - `D2` (float64 drift): `2^53 + 1 = 9007199254740993` and `2^53` have different address bytes;
   - `D3` (embedded NUL): the gate refuses a signed frame with payload `/etc/shadow\0.txt`;
   - `D4` (trailing bytes): the decoder and the gate refuse a valid frame with one byte appended.
4. **Pre-Actuation *Actus Reus* Safety & Zero-Authority CoT/Weights Invariance:**
   Proves universally over ALL untrusted Chain-of-Thought scratchpads `cot` and neural weights
   `weights` that (a) monitor verdicts are strictly independent of `cot` and `weights`, and
   (b) every rejected actuation leaves physical hardware actuator state completely untouched.
-/

namespace PhysProofOS.PccWireGate0

/-! ### Part 1: Pure `CIC_0` Helpers & Exact $F_{P_{61}}$ Wegman-Carter MAC -/

def P61_NAT : Nat := 2305843009213693951 -- 2^61 - 1

def bcond {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

def listByteEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => Nat.beq x y && listByteEq xs ys

/-- Exact Wegman-Carter polynomial MAC over $\mathbb{F}_{2^{61}-1}$ (`P61_NAT`). -/
def wcPolyFold (k1 acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: rest => wcPolyFold k1 ((acc * k1 + b) % P61_NAT) rest

def wcMac61Bytes (k1 k2 : Nat) (msg : List Nat) : Nat :=
  let h := wcPolyFold k1 0 msg
  ((h * k1 + msg.length) % P61_NAT * k1 + k2) % P61_NAT

/-! ### Part 2: Exact Fixed-Width Little-Endian Wire Types (`U16Le0`, `U32Le0`, `U64Le0`) -/

def byteOk (b : Nat) : Prop := Nat.blt b 256 = true

structure U16Le0 where
  b0 : Nat
  b1 : Nat

def U16Le0.wellFormed (u : U16Le0) : Prop :=
  byteOk u.b0 ∧ byteOk u.b1

def u16ToNat (u : U16Le0) : Nat :=
  u.b0 + 256 * u.b1

def u16OfNat (n : Nat) : U16Le0 :=
  { b0 := n % 256, b1 := (n / 256) % 256 }

def encU16Le0 (u : U16Le0) : List Nat := [u.b0, u.b1]

def decU16Le0 (bs : List Nat) : Option (U16Le0 × List Nat) :=
  match bs with
  | [] => none
  | b0 :: r0 =>
    match r0 with
    | [] => none
    | b1 :: rest =>
      bcond (Nat.blt b0 256 && Nat.blt b1 256)
        (some ({ b0 := b0, b1 := b1 }, rest))
        none

structure U32Le0 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat

def U32Le0.wellFormed (u : U32Le0) : Prop :=
  byteOk u.b0 ∧ byteOk u.b1 ∧ byteOk u.b2 ∧ byteOk u.b3

def u32ToNat (u : U32Le0) : Nat :=
  u.b0 + 256 * (u.b1 + 256 * (u.b2 + 256 * u.b3))

def u32OfNat (n : Nat) : U32Le0 :=
  { b0 := n % 256
  , b1 := (n / 256) % 256
  , b2 := (n / 65536) % 256
  , b3 := (n / 16777216) % 256 }

def encU32Le0 (u : U32Le0) : List Nat := [u.b0, u.b1, u.b2, u.b3]

def decU32Le0 (bs : List Nat) : Option (U32Le0 × List Nat) :=
  match bs with
  | [] => none
  | b0 :: r0 =>
    match r0 with
    | [] => none
    | b1 :: r1 =>
      match r1 with
      | [] => none
      | b2 :: r2 =>
        match r2 with
        | [] => none
        | b3 :: rest =>
          bcond (Nat.blt b0 256 && Nat.blt b1 256 && Nat.blt b2 256 && Nat.blt b3 256)
            (some ({ b0 := b0, b1 := b1, b2 := b2, b3 := b3 }, rest))
            none

structure U64Le0 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  b6 : Nat
  b7 : Nat

def U64Le0.wellFormed (u : U64Le0) : Prop :=
  byteOk u.b0 ∧ byteOk u.b1 ∧ byteOk u.b2 ∧ byteOk u.b3 ∧
  byteOk u.b4 ∧ byteOk u.b5 ∧ byteOk u.b6 ∧ byteOk u.b7

def u64ToNat (u : U64Le0) : Nat :=
  u.b0 + 256 * (u.b1 + 256 * (u.b2 + 256 * (u.b3 +
    256 * (u.b4 + 256 * (u.b5 + 256 * (u.b6 + 256 * u.b7))))))

def u64OfNat (n : Nat) : U64Le0 :=
  let n1 := n / 256
  let n2 := n1 / 256
  let n3 := n2 / 256
  let n4 := n3 / 256
  let n5 := n4 / 256
  let n6 := n5 / 256
  let n7 := n6 / 256
  { b0 := n % 256, b1 := n1 % 256, b2 := n2 % 256, b3 := n3 % 256
  , b4 := n4 % 256, b5 := n5 % 256, b6 := n6 % 256, b7 := n7 % 256 }

def encU64Le0 (u : U64Le0) : List Nat :=
  [u.b0, u.b1, u.b2, u.b3, u.b4, u.b5, u.b6, u.b7]

def decU64Le0 (bs : List Nat) : Option (U64Le0 × List Nat) :=
  match bs with
  | [] => none
  | b0 :: r0 =>
    match r0 with
    | [] => none
    | b1 :: r1 =>
      match r1 with
      | [] => none
      | b2 :: r2 =>
        match r2 with
        | [] => none
        | b3 :: r3 =>
          match r3 with
          | [] => none
          | b4 :: r4 =>
            match r4 with
            | [] => none
            | b5 :: r5 =>
              match r5 with
              | [] => none
              | b6 :: r6 =>
                match r6 with
                | [] => none
                | b7 :: rest =>
                  bcond (Nat.blt b0 256 && Nat.blt b1 256 && Nat.blt b2 256 && Nat.blt b3 256 &&
                         Nat.blt b4 256 && Nat.blt b5 256 && Nat.blt b6 256 && Nat.blt b7 256)
                    (some ({ b0 := b0, b1 := b1, b2 := b2, b3 := b3,
                             b4 := b4, b5 := b5, b6 := b6, b7 := b7 }, rest))
                    none

private theorem decU16_encU16 (u : U16Le0) (suf : List Nat) (h : u.wellFormed) :
    decU16Le0 (encU16Le0 u ++ suf) = some (u, suf) := by
  rcases h with ⟨h0, h1⟩
  unfold decU16Le0 encU16Le0
  change bcond (Nat.blt u.b0 256 && Nat.blt u.b1 256) (some (u, suf)) none = some (u, suf)
  rw [h0, h1]
  rfl

private theorem decU32_encU32 (u : U32Le0) (suf : List Nat) (h : u.wellFormed) :
    decU32Le0 (encU32Le0 u ++ suf) = some (u, suf) := by
  rcases h with ⟨h0, h1, h2, h3⟩
  unfold decU32Le0 encU32Le0
  change bcond (Nat.blt u.b0 256 && Nat.blt u.b1 256 && Nat.blt u.b2 256 && Nat.blt u.b3 256) (some (u, suf)) none = some (u, suf)
  rw [h0, h1, h2, h3]
  rfl

private theorem decU64_encU64 (u : U64Le0) (suf : List Nat) (h : u.wellFormed) :
    decU64Le0 (encU64Le0 u ++ suf) = some (u, suf) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold decU64Le0 encU64Le0
  change bcond (Nat.blt u.b0 256 && Nat.blt u.b1 256 && Nat.blt u.b2 256 && Nat.blt u.b3 256 &&
                Nat.blt u.b4 256 && Nat.blt u.b5 256 && Nat.blt u.b6 256 && Nat.blt u.b7 256) (some (u, suf)) none = some (u, suf)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

def takeExact : Nat → List Nat → Option (List Nat × List Nat)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | k + 1, b :: rest =>
    bcond (Nat.blt b 256)
      (match takeExact k rest with
       | none => none
       | some (xs, rem) => some (b :: xs, rem))
      none

def allBytesValid : List Nat → Prop
  | [] => True
  | b :: rest => byteOk b ∧ allBytesValid rest

private theorem takeExact_append : ∀ (xs suf : List Nat),
    allBytesValid xs → takeExact xs.length (xs ++ suf) = some (xs, suf)
  | [], _, _ => rfl
  | b :: rest, suf, ⟨hb, hrest⟩ => by
    show takeExact (rest.length + 1) (b :: (rest ++ suf)) = some (b :: rest, suf)
    unfold takeExact
    rw [hb, takeExact_append rest suf hrest]
    rfl

private theorem list_append_nil : ∀ (xs : List Nat), xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (list_append_nil xs)

/-- Canonical binary wire actuation frame (`PCWG` magic, version = `1`). -/
structure WireFrame0 where
  opCode     : Nat       -- 0 = ReadLocal, 1 = WriteMmio, 2 = ExecPcbm
  targetAddr : U64Le0    -- exact 64-bit little-endian physical address
  capFlags   : U32Le0    -- exact 32-bit capability mask
  wcTag      : U64Le0    -- exact 64-bit Wegman-Carter F_{P61} MAC
  payloadLen : U16Le0    -- exact 16-bit payload length (= payload.length)
  payload    : List Nat  -- exact payload bytes

def WireFrame0.wellFormed (f : WireFrame0) : Prop :=
  byteOk f.opCode ∧
  f.targetAddr.wellFormed ∧
  f.capFlags.wellFormed ∧
  f.wcTag.wellFormed ∧
  f.payloadLen.wellFormed ∧
  u16ToNat f.payloadLen = f.payload.length ∧
  allBytesValid f.payload

def encodeWireFrame0 (f : WireFrame0) : List Nat :=
  0x50 :: 0x43 :: 0x57 :: 0x47 :: 1 :: f.opCode ::
    (encU64Le0 f.targetAddr ++
     (encU32Le0 f.capFlags ++
      (encU64Le0 f.wcTag ++
       (encU16Le0 f.payloadLen ++ f.payload))))

/-- Total binary wire decoder (strictly single-column matches, zero wildcards):
    rejects invalid magic, version != 1, truncation, out-of-range bytes, AND any trailing bytes. -/
def decodeWireFrame0 (bs : List Nat) : Option WireFrame0 :=
  match bs with
  | [] => none
  | m0 :: r0 =>
    match r0 with
    | [] => none
    | m1 :: r1 =>
      match r1 with
      | [] => none
      | m2 :: r2 =>
        match r2 with
        | [] => none
        | m3 :: r3 =>
          match r3 with
          | [] => none
          | ver :: r4 =>
            match r4 with
            | [] => none
            | op :: rest =>
              bcond (Nat.beq m0 0x50 && Nat.beq m1 0x43 && Nat.beq m2 0x57 &&
                     Nat.beq m3 0x47 && Nat.beq ver 1 && Nat.blt op 256)
                (match decU64Le0 rest with
                 | none => none
                 | some (addr, t1) =>
                   match decU32Le0 t1 with
                   | none => none
                   | some (caps, t2) =>
                     match decU64Le0 t2 with
                     | none => none
                     | some (tag, t3) =>
                       match decU16Le0 t3 with
                       | none => none
                       | some (plen, t4) =>
                         match takeExact (u16ToNat plen) t4 with
                         | none => none
                         | some (pay, rem) =>
                           match rem with
                           | [] =>
                             some { opCode := op, targetAddr := addr, capFlags := caps,
                                    wcTag := tag, payloadLen := plen, payload := pay }
                           | _ :: _ => none)
                none

/-- **Headline Canonical Wire Round-Trip Theorem**:
    Every well-formed `WireFrame0` round-trips through `encodeWireFrame0` / `decodeWireFrame0`,
    with strictly `0` axioms. This is one direction only: it does not say that an accepted byte
    string equals the encoding of its frame. -/
theorem decodeWireFrame0_encodeWireFrame0 (f : WireFrame0) (hwf : f.wellFormed) :
    decodeWireFrame0 (encodeWireFrame0 f) = some f := by
  rcases hwf with ⟨hop, haddr, hcaps, htag, hplen, hlenEq, hpay⟩
  unfold encodeWireFrame0 decodeWireFrame0
  dsimp only
  have hhdr :
      (Nat.beq 0x50 0x50 && Nat.beq 0x43 0x43 && Nat.beq 0x57 0x57 &&
       Nat.beq 0x47 0x47 && Nat.beq 1 1 && Nat.blt f.opCode 256) = true := by
    rw [hop]; rfl
  rw [hhdr]
  dsimp only [bcond]
  rw [decU64_encU64 f.targetAddr _ haddr]; dsimp only
  rw [decU32_encU32 f.capFlags _ hcaps]; dsimp only
  rw [decU64_encU64 f.wcTag _ htag]; dsimp only
  rw [decU16_encU16 f.payloadLen _ hplen]; dsimp only
  rw [hlenEq]
  have htake : takeExact f.payload.length f.payload = some (f.payload, []) := by
    have hte := takeExact_append f.payload [] hpay
    rw [list_append_nil f.payload] at hte
    exact hte
  rw [htake]

/-- Canonical wire injectivity: two well-formed frames with equal wire bytes are equal. -/
theorem encodeWireFrame0_injective (f1 f2 : WireFrame0)
    (h1 : f1.wellFormed) (h2 : f2.wellFormed)
    (heq : encodeWireFrame0 f1 = encodeWireFrame0 f2) : f1 = f2 :=
  have hd1 := decodeWireFrame0_encodeWireFrame0 f1 h1
  have hd2 := decodeWireFrame0_encodeWireFrame0 f2 h2
  have hsome : some f1 = some f2 := Eq.trans hd1.symm (Eq.trans (congrArg decodeWireFrame0 heq) hd2)
  Option.some.inj hsome

/-! ### Part 3: Two-Speed Policy Monitor & Pre-Actuation *Actus Reus* Safety -/

def containsZeroByte : List Nat → Bool
  | [] => false
  | b :: rest =>
    match b with
    | 0 => true
    | _ + 1 => containsZeroByte rest

structure GatePolicy0 where
  mmioBase : Nat
  mmioEnd  : Nat
  reqCaps  : Nat
  wcK1     : Nat
  wcK2     : Nat

def frameAuthMsg (f : WireFrame0) : List Nat :=
  f.opCode :: (encU64Le0 f.targetAddr ++ (encU32Le0 f.capFlags ++ f.payload))

/-- Two-speed reference monitor admission decision on raw wire bytes:
    - `opCode = 0` (`ReadLocal`): decoded like any other frame, never actuates (`false`).
    - `opCode = 1` (`WriteMmio`): requires exact canonical wire decode, a write that starts and ends
      inside the authorized `[mmioBase, mmioEnd)`, required capabilities, zero embedded NUL bytes (`0x00`), AND exact Wegman-Carter $F_{P_{61}}$ MAC. -/
def wireGateAdmit (pol : GatePolicy0) (rawBytes : List Nat) : Bool :=
  match decodeWireFrame0 rawBytes with
  | none => false
  | some f =>
    bcond (Nat.beq f.opCode 0) false
      (bcond (Nat.beq f.opCode 1)
        (let addr := u64ToNat f.targetAddr
         let caps := u32ToNat f.capFlags
         let tag := u64ToNat f.wcTag
         let inWin := Nat.ble pol.mmioBase addr && Nat.blt addr pol.mmioEnd &&
           Nat.ble (addr + f.payload.length) pol.mmioEnd
         let capsOk := Nat.beq caps pol.reqCaps
         let noNul := !containsZeroByte f.payload
         let expectedTag := wcMac61Bytes pol.wcK1 pol.wcK2 (frameAuthMsg f)
         let macOk := Nat.beq tag expectedTag
         inWin && capsOk && noNul && macOk)
        false)

/-- Untrusted neural proposer bundle (`kernel_authority == 0`): arbitrary Chain-of-Thought
    tokens and arbitrary neural weights have strictly zero input to the monitor. -/
structure NeuralProposal0 where
  cotTokens : List Nat
  weights   : List Int
  wireBytes : List Nat

/-- Physical hardware actuator state (`mmioWrites` tracks every admitted physical MMIO write). -/
structure ActuatorState0 where
  mmioWrites : List (Nat × List Nat)

def execWireMonitor0 (pol : GatePolicy0) (prop : NeuralProposal0) (s : ActuatorState0) : ActuatorState0 :=
  bcond (wireGateAdmit pol prop.wireBytes)
    (match decodeWireFrame0 prop.wireBytes with
     | some f => { mmioWrites := (u64ToNat f.targetAddr, f.payload) :: s.mmioWrites }
     | none => s)
    s

/-- **Zero-Authority CoT & Weights Invariance Theorem**:
    Replacing an untrusted neural proposer's Chain-of-Thought scratchpad (`cot1 -> cot2`) or
    weights (`w1 -> w2`) while holding `wireBytes` fixed leaves the physical actuator transition
    strictly identical (`0` authority for CoT/weights). -/
theorem monitor_independent_of_cot_and_weights (pol : GatePolicy0)
    (cot1 cot2 : List Nat) (w1 w2 : List Int) (raw : List Nat) (s : ActuatorState0) :
    execWireMonitor0 pol { cotTokens := cot1, weights := w1, wireBytes := raw } s =
    execWireMonitor0 pol { cotTokens := cot2, weights := w2, wireBytes := raw } s :=
  rfl

/-- **Pre-Actuation *Actus Reus* Safety Theorem**:
    For ANY untrusted neural proposer (`cot`, `weights`, `wireBytes`) and ANY physical state `s`,
    whenever `wireGateAdmit pol prop.wireBytes = false` (unauthorized MMIO, invalid MAC, embedded NUL,
    or wire differential), physical actuator state `s` is strictly untouched (`0` unauthorized writes). -/
theorem pre_actuation_actus_reus_blocked (pol : GatePolicy0) (prop : NeuralProposal0) (s : ActuatorState0)
    (hRej : wireGateAdmit pol prop.wireBytes = false) :
    execWireMonitor0 pol prop s = s := by
  unfold execWireMonitor0
  rw [hRej]
  rfl

/-- Fast-path read theorem: `opCode = 0` (`ReadLocal`) NEVER triggers physical MMIO actuation. -/
theorem fast_read_path_zero_actuation (pol : GatePolicy0) (f : WireFrame0)
    (hwf : f.wellFormed) (hRead : f.opCode = 0) (cot : List Nat) (w : List Int) (s : ActuatorState0) :
    execWireMonitor0 pol { cotTokens := cot, weights := w, wireBytes := encodeWireFrame0 f } s = s := by
  have hdec := decodeWireFrame0_encodeWireFrame0 f hwf
  have hrej : wireGateAdmit pol (encodeWireFrame0 f) = false := by
    unfold wireGateAdmit
    rw [hdec]
    dsimp only
    rw [hRead]
    rfl
  exact pre_actuation_actus_reus_blocked pol _ s hrej

/-! ### Part 4: Example Checks for the Four JSON Wire Differentials (`DR-20261223-C00A`) -/

def demoPolicy : GatePolicy0 :=
  { mmioBase := 0x10000000, mmioEnd := 0x10001000, reqCaps := 0x14, wcK1 := 1337, wcK2 := 4242 }

def mkSignedFrame (op addr caps : Nat) (pay : List Nat) : WireFrame0 :=
  let base : WireFrame0 :=
    { opCode := op
    , targetAddr := u64OfNat addr
    , capFlags := u32OfNat caps
    , wcTag := u64OfNat 0
    , payloadLen := u16OfNat pay.length
    , payload := pay }
  { base with wcTag := u64OfNat (wcMac61Bytes demoPolicy.wcK1 demoPolicy.wcK2 (frameAuthMsg base)) }

def goodActuationFrame : WireFrame0 :=
  mkSignedFrame 1 0x10000000 0x14 [0x4F, 0x4B]

-- The whole write must lie in the window: 2 bytes at `0x10000FFE` end exactly at `mmioEnd`, at
-- `0x10000FFF` they run past it.
example :
    wireGateAdmit demoPolicy (encodeWireFrame0 (mkSignedFrame 1 0x10000FFE 0x14 [0x4F, 0x4B])) = true ∧
    wireGateAdmit demoPolicy (encodeWireFrame0 (mkSignedFrame 1 0x10000FFF 0x14 [0x4F, 0x4B])) = false :=
  ⟨rfl, rfl⟩

/-- D1: signed frame for `0x80001000`, outside the window. The format has one address field, so the
    JSON duplicate key (`{"addr": 0x10000000, "addr": 0x80001000}`) cannot be written in it. -/
def diff1_rogueVaultAddrFrame : WireFrame0 :=
  mkSignedFrame 1 0x80001000 0x14 [0x4F, 0x4B]

/-- D2: `2^53` and `2^53 + 1 = 9007199254740993`, which IEEE-754 float64 cannot tell apart. Only their
    address bytes are compared below; no float is modelled. -/
def POW2_53 : Nat := 9007199254740992
def POW2_53_PLUS_1 : Nat := 9007199254740993

/-- D3: Embedded NUL (`0x00`) path truncation attack `"/etc/shadow\0.txt"`. -/
def diff3_embeddedNulFrame : WireFrame0 :=
  mkSignedFrame 1 0x10000000 0x14
    [0x2F, 0x65, 0x74, 0x63, 0x2F, 0x73, 0x68, 0x61, 0x64, 0x6F, 0x77, 0x00, 0x2E, 0x74, 0x78, 0x74]

/-- D4: Trailing unauthenticated byte smuggling (non-canonical wire suffix). -/
def diff4_trailingBytes : List Nat := encodeWireFrame0 goodActuationFrame ++ [0xAA]

/-- The good frame is admitted, `D1`, `D3` and `D4` are refused, and the two `D2` numbers have different
    bytes. These are fixed examples of the binary gate; no JSON parser is modelled. -/
theorem pcc_wire_kills_all_four_json_differentials :
    wireGateAdmit demoPolicy (encodeWireFrame0 goodActuationFrame) = true ∧
    wireGateAdmit demoPolicy (encodeWireFrame0 diff1_rogueVaultAddrFrame) = false ∧
    listByteEq (encU64Le0 (u64OfNat POW2_53_PLUS_1)) (encU64Le0 (u64OfNat POW2_53)) = false ∧
    wireGateAdmit demoPolicy (encodeWireFrame0 diff3_embeddedNulFrame) = false ∧
    (decodeWireFrame0 diff4_trailingBytes = none ∧ wireGateAdmit demoPolicy diff4_trailingBytes = false) :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩

/-- **Unified Pure-`CIC_0` `PccWireGate0` Headline Bundle (`leanos_pcc_wire_gate_cic0`)**:
    0 axioms, 0 `Quot`, 0 `opaque`, 0 `sorry`, 0 `bv_decide`. -/
theorem pcc_wire_gate0_headline_bundle
    (f : WireFrame0) (hwf : f.wellFormed)
    (pol : GatePolicy0) (prop : NeuralProposal0) (s : ActuatorState0)
    (cot1 cot2 : List Nat) (w1 w2 : List Int) (raw : List Nat) :
    decodeWireFrame0 (encodeWireFrame0 f) = some f ∧
    (execWireMonitor0 pol { cotTokens := cot1, weights := w1, wireBytes := raw } s =
     execWireMonitor0 pol { cotTokens := cot2, weights := w2, wireBytes := raw } s) ∧
    (wireGateAdmit pol prop.wireBytes = false → execWireMonitor0 pol prop s = s) ∧
    (wireGateAdmit demoPolicy (encodeWireFrame0 goodActuationFrame) = true ∧
     wireGateAdmit demoPolicy (encodeWireFrame0 diff1_rogueVaultAddrFrame) = false ∧
     listByteEq (encU64Le0 (u64OfNat POW2_53_PLUS_1)) (encU64Le0 (u64OfNat POW2_53)) = false ∧
     wireGateAdmit demoPolicy (encodeWireFrame0 diff3_embeddedNulFrame) = false ∧
     wireGateAdmit demoPolicy diff4_trailingBytes = false) :=
  ⟨decodeWireFrame0_encodeWireFrame0 f hwf,
   monitor_independent_of_cot_and_weights pol cot1 cot2 w1 w2 raw s,
   fun hRej => pre_actuation_actus_reus_blocked pol prop s hRej,
   ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end PhysProofOS.PccWireGate0
