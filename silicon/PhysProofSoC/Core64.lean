import PhysProofSoC.Hdl
import PhysProofISA.Rv64Isa

/-!
# PhysProofSoC.Core64 — an RV64IM processor as a circuit

`core` is a multi-cycle processor with 64 KB of memory and a transmit-only UART, written in `PhysProofSoC.Hdl`.
`lake exe emit_core64` prints it as Verilog. `PhysProofSoC.Core64Correct` proves that it runs programs as
`PhysProofISA.Stage3Isa.stepStage3` does.

* **Instructions:** RV64I with the `*w` instructions, the 13 instructions of the M extension (multiplication and
  division), `fence` (does nothing) and `wfi` (stops the processor).
* **Not implemented:** CSRs, `mret`, `sret` and `sfence.vma`. The processor stops at such an instruction in the phase
  `unsupported` and changes nothing. There is one privilege level, no PMP and no address translation.
* **Exceptions** stop the processor in the phase `trapped`, with cause and value in two registers. There is no handler,
  because that needs CSRs.
* **Time:** 3 cycles per instruction, 4 for a load from memory, 68 for an instruction of the M extension.
* **Multiplication and division** share one unit that does one bit per cycle on absolute values (`PhysProofSoC.MulDiv`).
  The registers `hi` and `a` hold the pair of numbers that the rounds work on, `b` the multiplicand or the divisor. The
  number of cycles does not depend on the operands.
* **Memory:** eight byte-wide banks. Eight consecutive bytes always lie in eight different banks, so an access that is
  not aligned takes no extra cycle.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64

/-! ### Names -/

/-- Registers. -/
inductive R : Nat → Type where
  /-- See `Phase`. -/
  | phase : R 3
  | pc    : R 64
  /-- The instruction in execution. -/
  | ir    : R 32
  /-- Operands: the values of `rs1` and `rs2`. -/
  | a     : R 64
  | b     : R 64
  /-- Upper half of the pair in a multiplication or division; `a` is the lower half. -/
  | hi    : R 64
  /-- Rounds that are left. -/
  | cnt   : R 7
  /-- The result has the opposite sign of what the rounds give. -/
  | neg   : R 1
  /-- What the memory banks have read. -/
  | q (bank : Fin 8) : R 8
  /-- Position in its doubleword of the address that a load reads. -/
  | loadOff : R 3
  | cause : R 4
  | tval  : R 64

/-- Wires. -/
inductive W : Nat → Type where
  | inFetch : W 1
  | inExec : W 1
  | inMem : W 1
  | inMulDiv : W 1
  /-- Last cycle of an instruction that takes longer than `exec`. -/
  | late : W 1
  -- memory
  | addr : W 64
  | last : W 64
  | size : W 3
  | inRam : W 1
  | isUart : W 1
  | row (bank : Fin 8) : W 16
  | lane (bank : Fin 8) : W 3
  | off : W 3
  | rbyte (k : Fin 8) : W 8
  -- fields of the instruction
  | op : W 7
  | f3 : W 3
  | f7 : W 7
  | rd : W 5
  | immI : W 12
  | immS : W 12
  | immB : W 13
  | immJ : W 21
  | immU : W 32
  | immIx : W 64
  | immSx : W 64
  | immBx : W 64
  | immJx : W 64
  | immUx : W 64
  | immIw : W 32
  -- which instruction
  | isLui : W 1
  | isAuipc : W 1
  | isJal : W 1
  | isJalr : W 1
  | isBranch : W 1
  | isLoad : W 1
  | isStore : W 1
  | isImm : W 1
  | isReg : W 1
  | isImmW : W 1
  | isRegW : W 1
  | isFence : W 1
  | isEcall : W 1
  | isEbreak : W 1
  | isWfi : W 1
  | isCsr : W 1
  | isPriv : W 1
  | isMulDiv : W 1
  | unsupported : W 1
  | illegal : W 1
  -- arithmetic
  | opB : W 64
  | shamt : W 6
  | alu : W 64
  | aw : W 32
  | opBw : W 32
  | shamtw : W 5
  | aluw : W 32
  | aluwx : W 64
  -- multiplication and division
  | bw : W 32
  /-- Operands: the instructions on words use the lower halves. -/
  | mdA : W 64
  | mdB : W 64
  | mdNegA : W 1
  | mdNegB : W 1
  | mdNeg : W 1
  | mdStart : W 1
  | mdDone : W 1
  /-- `hi` plus the multiplicand, if this round adds it. -/
  | mdSum : W 65
  /-- What this round of a division subtracts from. -/
  | mdRest : W 65
  | mdDiff : W 65
  | mdFits : W 1
  | mdSel : W 64
  | mdCarry : W 1
  | mdSigned : W 64
  | mdLow : W 32
  | mdVal : W 64
  -- jumps
  | pc4 : W 64
  | target : W 64
  | taken : W 1
  | jump : W 1
  | misaligned : W 1
  | npc : W 64
  -- loads and stores
  | isByte : W 1
  | loadUart : W 1
  | storeUart : W 1
  | memFault : W 1
  | startLoad : W 1
  | store : W 1
  | half : W 16
  | word : W 32
  | loaded : W 64
  -- results
  | trap : W 1
  | result : W 64
  | writeRd : W 1
  | uartValid : W 1
  | uartByte : W 8

/-- Memories: the register file and the eight banks of the main memory. -/
inductive M : Nat → Nat → Type where
  | regs : M 5 64
  | bank (i : Fin 8) : M 13 8

/-- Values of the register `phase`. -/
abbrev Phase.fetch : BitVec 3 := 0#3
abbrev Phase.decode : BitVec 3 := 1#3
abbrev Phase.exec : BitVec 3 := 2#3
abbrev Phase.mem : BitVec 3 := 3#3
abbrev Phase.mulDiv : BitVec 3 := 4#3
/-- After `wfi`. -/
abbrev Phase.halted : BitVec 3 := 5#3
/-- After an exception. -/
abbrev Phase.trapped : BitVec 3 := 6#3
/-- Before an instruction that the processor does not implement. -/
abbrev Phase.unsupported : BitVec 3 := 7#3

/-! ### Notation -/

abbrev E := Expr R W M

instance {w : Nat} : Coe (W w) (E w) := ⟨fun x => .ref (.wire x)⟩
instance {w : Nat} : Coe (R w) (E w) := ⟨fun r => .ref (.reg r)⟩
instance {w : Nat} : Coe (BitVec w) (E w) := ⟨.lit⟩

@[simp] abbrev wi {w : Nat} (x : W w) : Ref R W w := .wire x
@[simp] abbrev re {w : Nat} (r : R w) : Ref R W w := .reg r

local infixl:60 " &. " => Expr.and
local infixl:55 " |. " => Expr.or
local infixl:58 " ^. " => Expr.xor
local infixl:65 " +. " => Expr.add
local infixl:65 " -. " => Expr.sub
local infix:63 " =. " => Expr.eq

/-- One of eight expressions, chosen by a three-bit signal. -/
def sel8 {w : Nat} (s : Ref R W 3) (f : Fin 8 → E w) : E w :=
  .mux (.bits s 2 1)
    (.mux (.bits s 1 1) (.mux (.bits s 0 1) (f 7) (f 6)) (.mux (.bits s 0 1) (f 5) (f 4)))
    (.mux (.bits s 1 1) (.mux (.bits s 0 1) (f 3) (f 2)) (.mux (.bits s 0 1) (f 1) (f 0)))

/-- `x` is one of the values in the list. -/
def oneOf {w : Nat} (x : E w) : List (BitVec w) → E 1
  | []      => .lit 0#1
  | [v]     => x =. .lit v
  | v :: vs => (x =. .lit v) |. oneOf x vs

/-- A word from its bytes, the lowest first. -/
def word (f : Fin 4 → E 8) : E 32 := ((((f 3).cat (f 2)).cat (f 1)).cat (f 0) : E (8 + 8 + 8 + 8))

/-- A doubleword from its bytes, the lowest first. -/
def dword (f : Fin 8 → E 8) : E 64 :=
  ((((((((f 7).cat (f 6)).cat (f 5)).cat (f 4)).cat (f 3)).cat (f 2)).cat (f 1)).cat (f 0) :
    E (8 + 8 + 8 + 8 + 8 + 8 + 8 + 8))

/-! ### The circuit -/

/-- Definition of each wire. -/
def wire : {w : Nat} → W w → E w
  | _, .inFetch => .ref (re .phase) =. .lit Phase.fetch
  | _, .inExec  => .ref (re .phase) =. .lit Phase.exec
  | _, .inMem   => .ref (re .phase) =. .lit Phase.mem
  | _, .inMulDiv => .ref (re .phase) =. .lit Phase.mulDiv
  | _, .late    => W.inMem |. W.mdDone

  -- The memory serves the next instruction in the phase `fetch` and loads and stores in `exec`.
  | _, .addr => .mux W.inExec (R.a +. .mux W.isStore W.immSx W.immIx) R.pc
  -- number of bytes, minus 1
  | _, .size => .mux W.inExec
      (.cat (.cat (.bits (wi .f3) 0 1 &. .bits (wi .f3) 1 1) (.bits (wi .f3) 1 1))
            (.bits (wi .f3) 0 1 |. .bits (wi .f3) 1 1))
      (.lit 3#3)
  | _, .last => W.addr +. .zext (wi .size) 64
  | _, .inRam => (.bits (wi .addr) 16 48 =. .lit 0x8000#48) &. (.bits (wi .last) 16 48 =. .lit 0x8000#48)
  | _, .isUart => .bits (wi .addr) 3 61 =. .lit 0x2000000#61
  -- The bytes of the access start at `addr`. Bank `i` holds one of them, in the row of `addr + (7 - i)`.
  | _, .row i => .bits (wi .addr) 0 16 +. .lit (BitVec.ofNat 16 (7 - i.val))

  -- Which byte of the access bank `i` holds; it is part of the access if the number is at most `size`.
  | _, .lane i => .lit (BitVec.ofFin i) -. .bits (wi .addr) 0 3

  -- What was read, in the order of the addresses.
  | _, .off => .mux W.inMem R.loadOff (.bits (re .pc) 0 3)
  | _, .rbyte k => sel8 (wi .off) fun o => R.q (o + k)

  | _, .op => .bits (re .ir) 0 7
  | _, .f3 => .bits (re .ir) 12 3
  | _, .f7 => .bits (re .ir) 25 7
  | _, .rd => .bits (re .ir) 7 5
  | _, .immI => .bits (re .ir) 20 12
  | _, .immS => .cat (.bits (re .ir) 25 7) (.bits (re .ir) 7 5)
  | _, .immB => .cat (.cat (.cat (.cat (.bits (re .ir) 31 1) (.bits (re .ir) 7 1)) (.bits (re .ir) 25 6))
                  (.bits (re .ir) 8 4)) (.lit 0#1)
  | _, .immJ => .cat (.cat (.cat (.cat (.bits (re .ir) 31 1) (.bits (re .ir) 12 8)) (.bits (re .ir) 20 1))
                  (.bits (re .ir) 21 10)) (.lit 0#1)
  | _, .immU => .cat (.bits (re .ir) 12 20) (.lit 0#12)
  | _, .immIx => .sext (wi .immI) 64
  | _, .immSx => .sext (wi .immS) 64
  | _, .immBx => .sext (wi .immB) 64
  | _, .immJx => .sext (wi .immJ) 64
  | _, .immUx => .sext (wi .immU) 64
  | _, .immIw => .sext (wi .immI) 32

  | _, .isLui    => W.op =. .lit 0b0110111#7
  | _, .isAuipc  => W.op =. .lit 0b0010111#7
  | _, .isJal    => W.op =. .lit 0b1101111#7
  | _, .isJalr   => (W.op =. .lit 0b1100111#7) &. (W.f3 =. .lit 0#3)
  | _, .isBranch => (W.op =. .lit 0b1100011#7) &. oneOf W.f3 [0#3, 1#3, 4#3, 5#3, 6#3, 7#3]
  | _, .isLoad   => (W.op =. .lit 0b0000011#7) &. oneOf W.f3 [0#3, 1#3, 2#3, 3#3, 4#3, 5#3, 6#3]
  | _, .isStore  => (W.op =. .lit 0b0100011#7) &. oneOf W.f3 [0#3, 1#3, 2#3, 3#3]
  | _, .isImm    => (W.op =. .lit 0b0010011#7) &.
      (oneOf W.f3 [0#3, 2#3, 3#3, 4#3, 6#3, 7#3] |.
        ((W.f3 =. .lit 1#3) &. (.bits (re .ir) 26 6 =. .lit 0#6)) |.
        ((W.f3 =. .lit 5#3) &. oneOf (.bits (re .ir) 26 6) [0#6, 0b010000#6]))
  | _, .isReg    => (W.op =. .lit 0b0110011#7) &.
      ((W.f7 =. .lit 0#7) |. ((W.f7 =. .lit 0b0100000#7) &. oneOf W.f3 [0#3, 5#3]))
  | _, .isImmW   => (W.op =. .lit 0b0011011#7) &.
      ((W.f3 =. .lit 0#3) |. ((W.f3 =. .lit 1#3) &. (W.f7 =. .lit 0#7)) |.
        ((W.f3 =. .lit 5#3) &. oneOf W.f7 [0#7, 0b0100000#7]))
  | _, .isRegW   => (W.op =. .lit 0b0111011#7) &.
      (((W.f7 =. .lit 0#7) &. oneOf W.f3 [0#3, 1#3, 5#3]) |.
        ((W.f7 =. .lit 0b0100000#7) &. oneOf W.f3 [0#3, 5#3]))
  | _, .isFence  => (W.op =. .lit 0b0001111#7) &. oneOf W.f3 [0#3, 1#3]
  | _, .isEcall  => R.ir =. .lit encEcall
  | _, .isEbreak => R.ir =. .lit encEbreak
  | _, .isWfi    => R.ir =. .lit encWfi
  | _, .isCsr    => (W.op =. .lit 0b1110011#7) &. oneOf W.f3 [1#3, 2#3, 3#3, 5#3, 6#3, 7#3]
  | _, .isPriv   => oneOf R.ir [encMret, 0x10200073#32] |.
      ((W.op =. .lit 0b1110011#7) &. (W.f3 =. .lit 0#3) &. (W.f7 =. .lit 0b0001001#7) &. (W.rd =. .lit 0#5))
  | _, .isMulDiv => (W.f7 =. .lit 1#7) &.
      ((W.op =. .lit 0b0110011#7) |. ((W.op =. .lit 0b0111011#7) &. oneOf W.f3 [0#3, 4#3, 5#3, 6#3, 7#3]))
  | _, .unsupported => W.isCsr |. W.isPriv
  | _, .illegal  => .not (W.isLui |. W.isAuipc |. W.isJal |. W.isJalr |. W.isBranch |. W.isLoad |. W.isStore |.
      W.isImm |. W.isReg |. W.isImmW |. W.isRegW |. W.isFence |. W.isEcall |. W.isEbreak |. W.isWfi |.
      W.isMulDiv)

  | _, .opB   => .mux W.isReg R.b W.immIx
  | _, .shamt => .mux W.isReg (.bits (re .b) 0 6) (.bits (re .ir) 20 6)
  | _, .alu   => sel8 (wi .f3) fun
      | 0 => .mux (W.isReg &. .bits (re .ir) 30 1) (R.a -. W.opB) (R.a +. W.opB)
      | 1 => .shl R.a (.ref (wi .shamt))
      | 2 => .cat (.lit 0#63) (.slt (w := 64) R.a W.opB)
      | 3 => .cat (.lit 0#63) (.ult (w := 64) R.a W.opB)
      | 4 => R.a ^. W.opB
      | 5 => .mux (.bits (re .ir) 30 1) (.ashr R.a (.ref (wi .shamt))) (.lshr R.a (.ref (wi .shamt)))
      | 6 => R.a |. W.opB
      | 7 => R.a &. W.opB
  | _, .aw     => .bits (re .a) 0 32
  | _, .opBw   => .mux W.isRegW (.bits (re .b) 0 32) W.immIw
  | _, .shamtw => .mux W.isRegW (.bits (re .b) 0 5) (.bits (re .ir) 20 5)
  | _, .aluw   => .mux (W.f3 =. .lit 0#3)
      (.mux (W.isRegW &. .bits (re .ir) 30 1) (W.aw -. W.opBw) (W.aw +. W.opBw))
      (.mux (W.f3 =. .lit 1#3) (.shl W.aw (.ref (wi .shamtw)))
        (.mux (.bits (re .ir) 30 1) (.ashr W.aw (.ref (wi .shamtw))) (.lshr W.aw (.ref (wi .shamtw)))))
  | _, .aluwx  => .sext (wi .aluw) 64

  -- `mul` and `mulw` have the lowest bits of the product, which are the same for signed and unsigned operands.
  | _, .bw      => .bits (re .b) 0 32
  | _, .mdA     => .mux (.bits (wi .op) 3 1)
      (.mux (oneOf W.f3 [1#3, 2#3, 4#3, 6#3]) (.sext (wi .aw) 64) (.zext (wi .aw) 64)) R.a
  | _, .mdB     => .mux (.bits (wi .op) 3 1)
      (.mux (oneOf W.f3 [1#3, 4#3, 6#3]) (.sext (wi .bw) 64) (.zext (wi .bw) 64)) R.b
  | _, .mdNegA  => oneOf W.f3 [1#3, 2#3, 4#3, 6#3] &. .bits (wi .mdA) 63 1
  | _, .mdNegB  => oneOf W.f3 [1#3, 4#3, 6#3] &. .bits (wi .mdB) 63 1
  -- A remainder has the sign of the dividend. The quotient of a division by zero is -1 as it comes.
  | _, .mdNeg   => .mux (.bits (wi .f3) 2 1)
      (.mux (.bits (wi .f3) 1 1) W.mdNegA ((W.mdNegA ^. W.mdNegB) &. .not (W.mdB =. .lit 0#64)))
      (W.mdNegA ^. W.mdNegB)
  | _, .mdStart => W.inExec &. W.isMulDiv
  | _, .mdDone  => W.inMulDiv &. (R.cnt =. .lit 0#7)
  | _, .mdSum   => .zext (re .hi) 65 +. .mux (.bits (re .a) 0 1) (.zext (re .b) 65) (.lit 0#65)
  | _, .mdRest  => .cat (.ref (re .hi)) (.bits (re .a) 63 1)
  | _, .mdDiff  => W.mdRest -. .zext (re .b) 65
  | _, .mdFits  => .not (.ult (w := 65) W.mdRest (.zext (re .b) 65))
  | _, .mdSel   => .mux (oneOf W.f3 [0#3, 4#3, 5#3]) R.a R.hi
  -- The upper half of the negated product has a carry from the lower half only if that is 0.
  | _, .mdCarry => .bits (wi .f3) 2 1 |. (R.a =. .lit 0#64)
  | _, .mdSigned => .mux R.neg (.not W.mdSel +. .mux W.mdCarry (.lit 1#64) (.lit 0#64)) W.mdSel
  | _, .mdLow   => .bits (wi .mdSigned) 0 32
  | _, .mdVal   => .mux (.bits (wi .op) 3 1) (.sext (wi .mdLow) 64) W.mdSigned

  | _, .pc4    => R.pc +. .lit 4#64
  | _, .target => .mux W.isJalr ((R.a +. W.immIx) &. .lit (~~~1#64)) (R.pc +. .mux W.isJal W.immJx W.immBx)
  | _, .taken  => .mux (.bits (wi .f3) 2 1)
      (.mux (.bits (wi .f3) 1 1) (.ult (w := 64) R.a R.b) (.slt (w := 64) R.a R.b)) (.eq (w := 64) R.a R.b) ^.
      .bits (wi .f3) 0 1
  | _, .jump   => W.isJal |. W.isJalr |. (W.isBranch &. W.taken)
  | _, .misaligned => W.jump &. .not (.bits (wi .target) 0 2 =. .lit 0#2)
  | _, .npc    => .mux W.jump W.target W.pc4

  | _, .isByte    => .bits (wi .f3) 0 2 =. .lit 0#2
  | _, .loadUart  => W.isLoad &. W.isByte &. W.isUart
  | _, .storeUart => W.isStore &. W.isByte &. W.isUart
  | _, .memFault  => (W.isLoad |. W.isStore) &. .not (W.inRam |. (W.isByte &. W.isUart))
  | _, .startLoad => W.inExec &. W.isLoad &. W.inRam
  | _, .store     => W.inExec &. W.isStore &. W.inRam
  | _, .half => .cat (.ref (wi (.rbyte 1))) (.ref (wi (.rbyte 0)))
  | _, .word => word fun k => W.rbyte (k.castLE (by decide))
  | _, .loaded => sel8 (wi .f3) fun
      | 0 => .sext (wi (.rbyte 0)) 64
      | 1 => .sext (wi .half) 64
      | 2 => .sext (wi .word) 64
      | 4 => .zext (wi (.rbyte 0)) 64
      | 5 => .zext (wi .half) 64
      | 6 => .zext (wi .word) 64
      | _ => dword fun k => W.rbyte k

  | _, .trap   => W.illegal |. W.isEcall |. W.isEbreak |. W.misaligned |. W.memFault
  | _, .result => .mux W.inMem W.loaded <|
      .mux W.inMulDiv W.mdVal <|
      .mux W.isLui W.immUx <|
      .mux W.isAuipc (R.pc +. W.immUx) <|
      .mux (W.isJal |. W.isJalr) W.pc4 <|
      .mux (W.isImmW |. W.isRegW) W.aluwx <|
      .mux W.isLoad (.mux (.bits (wi .addr) 0 3 =. .lit 5#3) (.lit 0x60#64) (.lit 0#64)) W.alu
  | _, .writeRd => .not (W.rd =. .lit 0#5) &. (W.late |. (W.inExec &. .not W.unsupported &. .not W.trap &.
      (W.isLui |. W.isAuipc |. W.isJal |. W.isJalr |. W.isImm |. W.isReg |. W.isImmW |. W.isRegW |. W.loadUart)))
  | _, .uartValid => W.inExec &. W.storeUart &. (.bits (wi .addr) 0 3 =. .lit 0#3)
  | _, .uartByte => .bits (re .b) 0 8

/-- Order in which the wires can be computed. -/
def depth : {w : Nat} → W w → Nat
  | _, .inFetch | _, .inExec | _, .inMem | _, .inMulDiv | _, .bw | _, .mdSum | _, .mdRest
  | _, .op | _, .f3 | _, .f7 | _, .rd | _, .immI | _, .immS | _, .immB
  | _, .immJ | _, .immU | _, .isEcall | _, .isEbreak | _, .isWfi | _, .aw | _, .pc4 | _, .uartByte => 0
  | _, .immIx | _, .immSx | _, .immBx | _, .immJx | _, .immUx | _, .immIw | _, .size | _, .off | _, .isByte
  | _, .isLui | _, .isAuipc | _, .isJal | _, .isJalr | _, .isBranch | _, .isLoad | _, .isStore | _, .isImm | _, .isReg
  | _, .isImmW | _, .isRegW | _, .isFence | _, .isCsr | _, .isPriv | _, .isMulDiv | _, .taken
  | _, .mdA | _, .mdB | _, .mdDone | _, .mdDiff | _, .mdFits | _, .mdSel | _, .mdCarry => 1
  | _, .addr | _, .unsupported | _, .illegal | _, .opB | _, .shamt | _, .opBw | _, .shamtw | _, .target | _, .jump
  | _, .rbyte _ | _, .mdNegA | _, .mdNegB | _, .mdStart | _, .late | _, .mdSigned => 2
  | _, .last | _, .isUart | _, .row _ | _, .lane _ | _, .alu | _, .aluw | _, .misaligned | _, .npc
  | _, .half | _, .word | _, .mdNeg | _, .mdLow => 3
  | _, .inRam | _, .loadUart | _, .storeUart | _, .aluwx | _, .loaded | _, .mdVal => 4
  | _, .memFault | _, .startLoad | _, .store | _, .result | _, .uartValid => 5
  | _, .trap => 6
  | _, .writeRd => 7

/-- Next value of each register. -/
def next : {w : Nat} → R w → E w
  | _, .phase =>
    .mux W.inFetch (.mux W.inRam (.lit Phase.decode) (.lit Phase.trapped)) <|
    .mux (R.phase =. .lit Phase.decode) (.lit Phase.exec) <|
    .mux W.inExec
      (.mux W.unsupported (.lit Phase.unsupported) <| .mux W.trap (.lit Phase.trapped) <|
        .mux W.isWfi (.lit Phase.halted) <| .mux W.startLoad (.lit Phase.mem) <|
        .mux W.mdStart (.lit Phase.mulDiv) (.lit Phase.fetch)) <|
    .mux W.late (.lit Phase.fetch) R.phase
  | _, .pc => .mux W.late W.pc4 <|
      .mux (W.inExec &. .not (W.unsupported |. W.trap |. W.startLoad |. W.mdStart)) W.npc R.pc
  | _, .ir => .mux (R.phase =. .lit Phase.decode) W.word R.ir
  | _, .a => .mux (R.phase =. .lit Phase.decode) (readReg 15) <|
      .mux W.mdStart (.mux W.mdNegA (.lit 0#64 -. W.mdA) W.mdA) <|
      .mux W.inMulDiv
        (.mux (.bits (wi .f3) 2 1) (.cat (.bits (re .a) 0 63) (.ref (wi .mdFits)))
          (.cat (.bits (wi .mdSum) 0 1) (.bits (re .a) 1 63))) R.a
  | _, .b => .mux (R.phase =. .lit Phase.decode) (readReg 20) <|
      .mux W.mdStart (.mux W.mdNegB (.lit 0#64 -. W.mdB) W.mdB) R.b
  | _, .hi => .mux W.inMulDiv
      (.mux (.bits (wi .f3) 2 1)
        (.mux W.mdFits (.bits (wi .mdDiff) 0 64) (.bits (wi .mdRest) 0 64)) (.bits (wi .mdSum) 1 64))
      (.lit 0#64)
  | _, .cnt => .mux W.inMulDiv (R.cnt -. .lit 1#7) (.lit 64#7)
  | _, .neg => .mux W.inExec W.mdNeg R.neg
  | _, .q i => .read (.bank i) (.bits (wi (.row i)) 3 13)
  | _, .loadOff => .bits (wi .addr) 0 3
  | _, .cause =>
    .mux W.inFetch (.lit 1#4) <|
    .mux W.inExec
      (.mux W.isEcall (.lit 11#4) <| .mux W.isEbreak (.lit 3#4) <| .mux W.illegal (.lit 2#4) <|
        .mux W.jump (.lit 0#4) <| .mux W.isLoad (.lit 5#4) (.lit 7#4)) R.cause
  | _, .tval =>
    .mux W.inFetch R.pc <|
    .mux W.inExec
      (.mux (W.isEcall |. W.isEbreak) (.lit 0#64) <| .mux W.illegal (.zext (re .ir) 64) <|
        .mux W.jump W.target W.addr) R.tval
where
  /-- The register whose number is in the five bits from `lo` of the fetched word. `x0` is 0. -/
  readReg (lo : Nat) : E 64 :=
    .mux (.bits (wi .word) lo 5 =. .lit 0#5) (.lit 0#64) (.read .regs (.bits (wi .word) lo 5))

/-- Write ports of the memories. -/
def write : {a d : Nat} → M a d → WritePort R W M a d
  | _, _, .regs => { en := W.writeRd, addr := W.rd, data := W.result }
  | _, _, .bank i =>
    { en := W.store &. .not (.ult (w := 3) W.size (W.lane i))
      addr := .bits (wi (.row i)) 3 13
      data := sel8 (wi (.lane i)) fun k => .bits (re .b) (8 * k.val) 8 }

/-- Value of each register at reset. -/
def init : {w : Nat} → R w → BitVec w
  | _, .pc => RESET_PC
  | _, _   => 0

def core : Module R W M where
  wire  := wire
  depth := depth
  init  := init
  next  := next
  write := write

theorem core_acyclic : core.Acyclic := by
  intro w x
  cases x
  case row k => revert k; decide
  case lane k => revert k; decide
  case rbyte k => revert k; decide
  all_goals rfl

/-! ### Printing -/

/-- The numbers of the banks. -/
def banks : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

def bankName (s : String) (i : Fin 8) : String := s!"{s}{i.val}"

def names : Names R W M where
  module := "pp_rv64im_core"
  header :=
    [ "RV64IM processor with 64 KB of memory and a transmit-only UART."
    , "Printed from PhysProofSoC.Core64.core (Lean). Do not edit." ]
  reg := fun
    | .phase => "phase" | .pc => "pc" | .ir => "ir" | .a => "a" | .b => "b" | .hi => "hi" | .cnt => "cnt"
    | .neg => "neg" | .q i => bankName "q" i
    | .loadOff => "load_off" | .cause => "cause" | .tval => "tval"
  wire := fun
    | .inFetch => "in_fetch" | .inExec => "in_exec" | .inMem => "in_mem" | .inMulDiv => "in_mul_div"
    | .late => "late" | .addr => "addr" | .last => "last"
    | .size => "size" | .inRam => "in_ram" | .isUart => "is_uart" | .row i => bankName "row" i | .off => "off"
    | .lane i => bankName "lane" i | .rbyte k => bankName "rbyte" k | .op => "op" | .f3 => "f3" | .f7 => "f7"
    | .rd => "rd" | .immI => "imm_i" | .immS => "imm_s" | .immB => "imm_b" | .immJ => "imm_j" | .immU => "imm_u"
    | .immIx => "imm_ix" | .immSx => "imm_sx" | .immBx => "imm_bx" | .immJx => "imm_jx" | .immUx => "imm_ux"
    | .immIw => "imm_iw" | .isLui => "is_lui" | .isAuipc => "is_auipc" | .isJal => "is_jal" | .isJalr => "is_jalr"
    | .isBranch => "is_branch" | .isLoad => "is_load" | .isStore => "is_store" | .isImm => "is_imm"
    | .isReg => "is_reg" | .isImmW => "is_imm_w" | .isRegW => "is_reg_w" | .isFence => "is_fence"
    | .isEcall => "is_ecall" | .isEbreak => "is_ebreak" | .isWfi => "is_wfi" | .isCsr => "is_csr"
    | .isPriv => "is_priv" | .isMulDiv => "is_mul_div" | .unsupported => "unsupported" | .illegal => "illegal"
    | .opB => "op_b" | .shamt => "shamt" | .alu => "alu" | .aw => "aw" | .opBw => "op_bw" | .shamtw => "shamtw"
    | .aluw => "alu_w" | .aluwx => "alu_wx" | .bw => "bw" | .mdA => "md_a" | .mdB => "md_b" | .mdNegA => "md_neg_a"
    | .mdNegB => "md_neg_b" | .mdNeg => "md_neg" | .mdStart => "md_start" | .mdDone => "md_done" | .mdSum => "md_sum"
    | .mdRest => "md_rest" | .mdDiff => "md_diff" | .mdFits => "md_fits" | .mdSel => "md_sel" | .mdCarry => "md_carry"
    | .mdSigned => "md_signed" | .mdLow => "md_low" | .mdVal => "md_val"
    | .pc4 => "pc4" | .target => "target" | .taken => "taken"
    | .jump => "jump" | .misaligned => "misaligned" | .npc => "npc" | .isByte => "is_byte"
    | .loadUart => "load_uart" | .storeUart => "store_uart" | .memFault => "mem_fault"
    | .startLoad => "start_load" | .store => "store" | .half => "half" | .word => "word" | .loaded => "loaded"
    | .trap => "trap" | .result => "result" | .writeRd => "write_rd" | .uartValid => "uart_we"
    | .uartByte => "uart_data"
  mem := fun
    | .regs => "regs" | .bank i => bankName "bank" i
  regs := [⟨_, .phase⟩, ⟨_, .pc⟩, ⟨_, .ir⟩, ⟨_, .a⟩, ⟨_, .b⟩, ⟨_, .hi⟩, ⟨_, .cnt⟩, ⟨_, .neg⟩] ++
    banks.map (fun i => ⟨_, .q i⟩) ++
    [⟨_, .loadOff⟩, ⟨_, .cause⟩, ⟨_, .tval⟩]
  wires :=
    [⟨_, .inFetch⟩, ⟨_, .inExec⟩, ⟨_, .inMem⟩, ⟨_, .inMulDiv⟩, ⟨_, .late⟩, ⟨_, .addr⟩, ⟨_, .last⟩,
     ⟨_, .size⟩, ⟨_, .inRam⟩, ⟨_, .isUart⟩] ++
    banks.map (fun i => ⟨_, .row i⟩) ++ banks.map (fun i => ⟨_, .lane i⟩) ++ [⟨_, .off⟩] ++
    banks.map (fun i => ⟨_, .rbyte i⟩) ++
    [⟨_, .op⟩, ⟨_, .f3⟩, ⟨_, .f7⟩, ⟨_, .rd⟩, ⟨_, .immI⟩, ⟨_, .immS⟩, ⟨_, .immB⟩, ⟨_, .immJ⟩, ⟨_, .immU⟩, ⟨_, .immIx⟩,
     ⟨_, .immSx⟩, ⟨_, .immBx⟩, ⟨_, .immJx⟩, ⟨_, .immUx⟩, ⟨_, .immIw⟩, ⟨_, .isLui⟩, ⟨_, .isAuipc⟩, ⟨_, .isJal⟩,
     ⟨_, .isJalr⟩, ⟨_, .isBranch⟩, ⟨_, .isLoad⟩, ⟨_, .isStore⟩, ⟨_, .isImm⟩, ⟨_, .isReg⟩, ⟨_, .isImmW⟩, ⟨_, .isRegW⟩,
     ⟨_, .isFence⟩, ⟨_, .isEcall⟩, ⟨_, .isEbreak⟩, ⟨_, .isWfi⟩, ⟨_, .isCsr⟩, ⟨_, .isPriv⟩, ⟨_, .isMulDiv⟩,
     ⟨_, .unsupported⟩, ⟨_, .illegal⟩, ⟨_, .opB⟩, ⟨_, .shamt⟩, ⟨_, .alu⟩, ⟨_, .aw⟩, ⟨_, .opBw⟩, ⟨_, .shamtw⟩,
     ⟨_, .aluw⟩, ⟨_, .aluwx⟩, ⟨_, .bw⟩, ⟨_, .mdA⟩, ⟨_, .mdB⟩, ⟨_, .mdNegA⟩, ⟨_, .mdNegB⟩, ⟨_, .mdNeg⟩, ⟨_, .mdStart⟩,
     ⟨_, .mdDone⟩, ⟨_, .mdSum⟩, ⟨_, .mdRest⟩, ⟨_, .mdDiff⟩, ⟨_, .mdFits⟩, ⟨_, .mdSel⟩, ⟨_, .mdCarry⟩, ⟨_, .mdSigned⟩,
     ⟨_, .mdLow⟩, ⟨_, .mdVal⟩, ⟨_, .pc4⟩, ⟨_, .target⟩, ⟨_, .taken⟩, ⟨_, .jump⟩, ⟨_, .misaligned⟩, ⟨_, .npc⟩,
     ⟨_, .isByte⟩, ⟨_, .loadUart⟩, ⟨_, .storeUart⟩, ⟨_, .memFault⟩, ⟨_, .startLoad⟩, ⟨_, .store⟩, ⟨_, .half⟩,
     ⟨_, .word⟩, ⟨_, .loaded⟩, ⟨_, .trap⟩, ⟨_, .result⟩, ⟨_, .writeRd⟩, ⟨_, .uartValid⟩, ⟨_, .uartByte⟩]
  mems := ⟨_, _, .regs⟩ :: banks.map fun i => ⟨_, _, .bank i⟩
  outputs :=
    [ ("phase_o", ⟨_, re .phase⟩), ("pc_o", ⟨_, re .pc⟩), ("cause_o", ⟨_, re .cause⟩), ("tval_o", ⟨_, re .tval⟩)
    , ("uart_valid", ⟨_, wi .uartValid⟩), ("uart_byte", ⟨_, .wire .uartByte⟩) ]

/-- The lists above are complete, so the printer leaves no signal out. -/
theorem names_complete :
    (∀ {w} (r : R w), (⟨w, r⟩ : Σ w, R w) ∈ names.regs) ∧ (∀ {w} (x : W w), (⟨w, x⟩ : Σ w, W w) ∈ names.wires) ∧
    (∀ {a d} (m : M a d), (⟨a, d, m⟩ : Σ a, Σ d, M a d) ∈ names.mems) := by
  have fin8 : ∀ {p : Fin 8 → Prop}, p 0 → p 1 → p 2 → p 3 → p 4 → p 5 → p 6 → p 7 → ∀ i, p i := by
    intro p h0 h1 h2 h3 h4 h5 h6 h7 i
    match i with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
    | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  refine ⟨fun r => ?_, fun x => ?_, fun m => ?_⟩
  · cases r
    case q k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    all_goals repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
  · cases x
    case row k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case lane k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case rbyte k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    all_goals repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
  · cases m
    case bank k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    all_goals repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

/-- Every expression of the circuit has a form that Verilog can express. -/
theorem core_printable :
    (∀ {w} (r : R w), (core.next r).printable = true) ∧ (∀ {w} (x : W w), (core.wire x).printable = true) ∧
    (∀ {a d} (m : M a d), ((core.write m).en.printable && (core.write m).addr.printable &&
      (core.write m).data.printable) = true) := by
  refine ⟨fun r => ?_, fun x => ?_, fun m => ?_⟩
  · cases r <;> rfl
  · cases x
    case rbyte k => revert k; decide
    all_goals rfl
  · cases m
    case bank k => revert k; decide
    all_goals rfl

def verilog : String := core.verilog names

end PhysProofSoC.Core64
