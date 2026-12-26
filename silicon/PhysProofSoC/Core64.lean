import PhysProofSoC.Hdl
import PhysProofISA.Stage3Isa

/-!
# PhysProofSoC.Core64 — an RV64IM processor with control registers as a circuit

`core` is a multi-cycle processor with 64 KB of memory and a transmit-only UART, written in `PhysProofSoC.Hdl`.
`lake exe emit_core64` prints it as Verilog. `PhysProofSoC.Core64Correct` proves that it runs programs as
`PhysProofISA.Stage3Isa.stepStage3` does.

* **Instructions:** RV64I with the `*w` instructions, the 13 instructions of the M extension (multiplication and
  division), the six instructions on control and status registers (CSRs), `ecall`, `ebreak`, `mret`, `sret`, `fence` and
  `sfence.vma` (do nothing) and `wfi` (stops the processor).
* **Exceptions** go to the handler at `mtvec` in machine mode, with cause, value and address in `mcause`, `mtval` and `mepc`.
  There are no interrupts, as in the model.
* **Modes:** machine, supervisor and user mode, with physical memory protection (PMP) by eight entries.
* **Address translation:** Sv39 with pages of 4 KB, 2 MB and 1 GB. For every instruction, load and store the processor reads
  the page tables again; it keeps no translations (no TLB). An access that is not inside one page is an exception.
* **Counters:** `mcycle` and `minstret` count instructions, not clock cycles, as in the model.
* **Time:** 3 cycles per instruction, 4 for a load from memory or an exception, 2 for an instruction that cannot be fetched, 68
  for an instruction of the M extension. A translation takes 3, 5 or 7 cycles more, depending on the size of the page.
* **Multiplication and division** share one unit that does one bit per cycle on absolute values (`PhysProofSoC.MulDiv`).
  The registers `hi` and `a` hold the pair of numbers that the rounds work on, `b` the multiplicand or the divisor. The
  number of cycles does not depend on the operands.
* **Memory:** eight byte-wide banks. Eight consecutive bytes always lie in eight different banks, so an access that is
  not aligned takes no extra cycle.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Stage3Isa

/-! ### Names -/

/-- Control and status registers, named as in the specification. `cycle` and `instret` are `mcycle` and `minstret`. -/
inductive Csr where
  | mstatus | mtvec | mepc | mcause | mtval | pmpcfg0 | pmpaddr (i : Fin 8) | satp | mscratch | menvcfg | senvcfg
  | stvec | sscratch | sepc | scause | stval | cycle | instret

/-- Registers. -/
inductive R : Nat → Type where
  /-- See `Phase`. -/
  | phase : R 4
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
  /-- The access goes to the physical address in `pa`, not to the address that the program gave. -/
  | physical : R 1
  /-- Address of the entry of a page table that the walk reads next, and at the end the translated address. -/
  | pa    : R 56
  /-- Level of the page table: 2, 1 or 0. -/
  | level : R 2
  /-- The walk translates the address of a load or store, not of an instruction. -/
  | data  : R 1
  /-- Cause and value of an exception, for the phase `trap`. -/
  | cause : R 4
  | tval  : R 64
  /-- The privilege mode. -/
  | priv  : R 2
  | csr (c : Csr) : R 64

/-- Wires. -/
inductive W : Nat → Type where
  | inFetch : W 1
  | inExec : W 1
  | inMem : W 1
  | inMulDiv : W 1
  | inTrap : W 1
  | inWalk : W 1
  | inEntry : W 1
  /-- First cycle of an instruction. -/
  | begins : W 1
  /-- Last cycle of an instruction that takes longer than `exec`. -/
  | late : W 1
  -- address translation
  /-- The access is a load or store or belongs to the walk for one. -/
  | dataSide : W 1
  /-- The address that the program gave, for an instruction or for data. -/
  | vaddr : W 64
  /-- The address has to be translated first. -/
  | needWalk : W 1
  | startWalk : W 1
  /-- The entry of the page table that was read. -/
  | pte : W 64
  | pteLeaf : W 1
  /-- The page has the permissions for the access. -/
  | pteAllows : W 1
  | pteFault : W 1
  /-- A translated access would go on in the next page. -/
  | crosses : W 1
  -- memory
  | addr : W 64
  | last : W 64
  | size : W 3
  | inRam : W 1
  | isUart : W 1
  -- memory protection (PMP)
  /-- The mode that the access is checked for. -/
  | accPriv : W 2
  /-- The words that the access can touch, and the position of its last byte in them. -/
  | pmpAt (k : Fin 3) : W 64
  | pmpSpan : W 4
  /-- Upper end of the range, or address in the block, of an entry. -/
  | pmpTop (i : Fin 8) : W 64
  /-- Address bits that count for an entry that is a block. -/
  | pmpKeep (i : Fin 8) : W 64
  | pmpBelow (k : Fin 3) (i : Fin 8) : W 1
  | pmpMatch (k : Fin 3) (i : Fin 8) : W 1
  /-- Number of the entry that decides, 8 if there is none, and its configuration. -/
  | pmpFirst (k : Fin 3) : W 4
  | pmpCfg (k : Fin 3) : W 8
  | pmpOk (k : Fin 3) : W 1
  /-- The address is a multiple of the size. -/
  | aligned : W 1
  /-- The PMP entries allow the access. -/
  | permitted : W 1
  /-- Physical address of the first byte that is refused, and `mtval`, the same in the addresses of the program. -/
  | faultAddr : W 64
  | faultVa : W 64
  /-- Cause of the exception if an access is refused. -/
  | accCause : W 4
  | row (bank : Fin 8) : W 16
  | lane (bank : Fin 8) : W 3
  | rbyte (k : Fin 8) : W 8
  -- fields of the instruction
  | op : W 7
  | f3 : W 3
  | f7 : W 7
  | rd : W 5
  | rs1 : W 5
  | csrNo : W 12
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
  | isMulDiv : W 1
  /-- An access to a CSR, `mret` or `sret` that is allowed in this mode. -/
  | isCsr : W 1
  | isMret : W 1
  | isSret : W 1
  | illegal : W 1
  -- control registers
  | csrExists : W 1
  /-- The instruction writes the CSR, even if the value stays the same. -/
  | csrWrites : W 1
  | csrOk : W 1
  | csrRd : W 64
  | csrSrc : W 64
  | csrNew : W 64
  | csrWe : W 1
  | mstatusIn : W 64
  | mstatusNew : W 64
  | pmpLocked (i : Fin 8) : W 1
  | returns : W 1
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
abbrev Phase.fetch : BitVec 4 := 0#4
abbrev Phase.decode : BitVec 4 := 1#4
abbrev Phase.exec : BitVec 4 := 2#4
abbrev Phase.mem : BitVec 4 := 3#4
abbrev Phase.mulDiv : BitVec 4 := 4#4
/-- After `wfi`. -/
abbrev Phase.halted : BitVec 4 := 5#4
/-- An exception goes to its handler. -/
abbrev Phase.trap : BitVec 4 := 6#4
/-- Address translation reads an entry of a page table. -/
abbrev Phase.walk : BitVec 4 := 7#4
/-- Address translation checks the entry. -/
abbrev Phase.entry : BitVec 4 := 8#4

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
  | _, .inTrap  => .ref (re .phase) =. .lit Phase.trap
  | _, .late    => W.inMem |. W.mdDone
  | _, .inWalk  => .ref (re .phase) =. .lit Phase.walk
  | _, .inEntry => .ref (re .phase) =. .lit Phase.entry
  -- After the translation of its own address an instruction is in the phase `fetch` a second time.
  | _, .begins  => W.inFetch &. .not R.physical

  | _, .dataSide => W.inExec |. ((W.inWalk |. W.inEntry) &. R.data)
  | _, .vaddr => .mux W.dataSide (R.a +. .mux W.isStore W.immSx W.immIx) R.pc
  | _, .needWalk => (W.inFetch |. (W.inExec &. (W.isLoad |. W.isStore))) &. .not R.physical &.
      .bits (re (.csr .satp)) 63 1 &. .not (W.accPriv =. .lit PRIV_M)
  -- Bits 38 to 63 of an address of Sv39 are equal.
  | _, .startWalk => W.needWalk &. oneOf (.bits (wi .vaddr) 38 26) [0#26, ~~~0#26]

  -- An entry has the page number from bit 10 on and the bits V, R, W, X, U, G, A and D from bit 0 on.
  | _, .pte => dword fun k => W.rbyte k
  | _, .pteLeaf => pteBit 1 |. pteBit 3
  -- `mstatus` has `SUM` in bit 18 and `MXR` in bit 19.
  | _, .pteAllows => pteBit 6 &.
      .mux W.dataSide (.mux W.isStore (pteBit 2 &. pteBit 7) (pteBit 1 |. (.bits (re (.csr .mstatus)) 19 1 &. pteBit 3)))
        (pteBit 3) &.
      .mux (W.accPriv =. .lit PRIV_U) (pteBit 4) (.not (pteBit 4) |. (W.dataSide &. .bits (re (.csr .mstatus)) 18 1))
  | _, .pteFault => .not (pteBit 0) |. (.not (pteBit 1) &. pteBit 2) |. .not (.bits (wi .pte) 54 10 =. .lit 0#10) |.
      .mux W.pteLeaf
        (.not W.pteAllows |. (.not (R.level =. .lit 0#2) &. .not (.bits (wi .pte) 10 9 =. .lit 0#9)) |.
          (.bits (re .level) 1 1 &. .not (.bits (wi .pte) 19 9 =. .lit 0#9)))
        ((R.level =. .lit 0#2) |. pteBit 4 |. pteBit 6 |. pteBit 7)
  | _, .crosses => R.physical &. (.bits (wi .addr) 12 1 ^. .bits (wi .last) 12 1)

  -- The memory serves the next instruction in the phase `fetch`, loads and stores in `exec` and page tables in `walk`.
  | _, .addr => .mux R.physical (.zext (re .pa) 64) W.vaddr
  -- number of bytes, minus 1
  | _, .size => .mux W.inWalk (.lit 7#3) <| .mux W.inExec
      (.cat (.cat (.bits (wi .f3) 0 1 &. .bits (wi .f3) 1 1) (.bits (wi .f3) 1 1))
            (.bits (wi .f3) 0 1 |. .bits (wi .f3) 1 1))
      (.lit 3#3)
  | _, .last => W.addr +. .zext (wi .size) 64
  | _, .inRam => (.bits (wi .addr) 16 48 =. .lit 0x8000#48) &. (.bits (wi .last) 16 48 =. .lit 0x8000#48)
  | _, .isUart => .bits (wi .addr) 3 61 =. .lit 0x2000000#61

  -- The walk reads page tables with the rights of S-mode.
  | _, .accPriv => .mux W.inWalk (.lit PRIV_S) (.mux W.dataSide dataPriv R.priv)
  -- No entry can tell the bytes of an aligned word apart (`Core64Unit`), so three words are enough for any access.
  | _, .pmpAt k => .cat (.bits (wi .addr) 2 62 +. .lit (BitVec.ofNat 62 k.val)) (.lit 0#2)
  | _, .pmpSpan => .zext (wi .size) 4 +. .cat (.lit 0#2) (.bits (wi .addr) 0 2)
  | _, .pmpTop i => .shl (csr (.pmpaddr i)) (.lit 2#2)
  | _, .pmpKeep i => .not (.mux (.bits (re (.csr .pmpcfg0)) (8 * i.val + 3) 1)
      (.shl (csr (.pmpaddr i) ^. (csr (.pmpaddr i) +. .lit 1#64)) (.lit 2#2) |. .lit 3#64) (.lit 3#64))
  | _, .pmpBelow k i => .ult (w := 64) (W.pmpAt k) (W.pmpTop i)
  -- The two bits of the mode: off, range up to this address, block of 4 bytes, larger block.
  | _, .pmpMatch k i =>
      let large : E 1 := .bits (re (.csr .pmpcfg0)) (8 * i.val + 3) 1
      let everything : E 1 := (csr (.pmpaddr i) &. .lit 0x001FFFFFFFFFFFFF#64) =. .lit 0x001FFFFFFFFFFFFF#64
      .mux (.bits (re (.csr .pmpcfg0)) (8 * i.val + 4) 1)
        ((large &. everything) |. (((W.pmpAt k ^. W.pmpTop i) &. W.pmpKeep i) =. .lit 0#64))
        (large &. (if i.val = 0 then .lit 1#1 else .not (W.pmpBelow k (i - 1))) &. W.pmpBelow k i)
  | _, .pmpFirst k => first k (fun i => .lit (BitVec.ofNat 4 i.val)) (.lit 8#4)
  | _, .pmpCfg k => first k (fun i => .bits (re (.csr .pmpcfg0)) (8 * i.val) 8) (.lit 0#8)
  -- Machine mode is free unless an entry with the lock bit decides.
  | _, .pmpOk k => .mux (W.pmpFirst k =. .lit 8#4) (W.accPriv =. .lit PRIV_M)
      (((W.accPriv =. .lit PRIV_M) &. ((W.pmpCfg k &. .lit PMP_L) =. .lit 0#8)) |.
        .mux W.inFetch (.bits (wi (.pmpCfg k)) 2 1)
          (.mux (W.inExec &. W.isStore) (.bits (wi (.pmpCfg k)) 1 1) (.bits (wi (.pmpCfg k)) 0 1)))
  | _, .aligned => (.bits (wi .addr) 0 3 &. W.size) =. .lit 0#3
  -- One entry must decide about all of an aligned doubleword.
  | _, .permitted => W.pmpOk 0 &. (.not second |. W.pmpOk 1) &. (.not third |. W.pmpOk 2) &.
      .not (W.aligned &. (W.size =. .lit 7#3) &. .not (.eq (w := 4) (W.pmpFirst 0) (W.pmpFirst 1))) &.
      .not (W.crosses |. W.needWalk)
  | _, .faultAddr => .mux (W.crosses |. W.needWalk |. .not W.inRam |. W.aligned |. .not (W.pmpOk 0)) W.addr <|
      .mux (second &. .not (W.pmpOk 1)) (W.pmpAt 1) <| .mux (third &. .not (W.pmpOk 2)) (W.pmpAt 2) W.addr
  | _, .faultVa => .cat (.mux R.physical (.bits (wi .vaddr) 12 52) (.bits (wi .faultAddr) 12 52)) (.bits (wi .faultAddr) 0 12)
  -- Causes 12, 13 and 15 are page faults, 4 and 6 refuse an access that is not inside one page, 1, 5 and 7 are access faults.
  | _, .accCause => .mux (W.needWalk |. W.inEntry) (code 3#2 (W.dataSide &. W.isStore) W.dataSide) <|
      .mux (W.crosses &. W.pmpOk 0) (code 1#2 W.isStore (.lit 0#1)) <|
      .mux W.dataSide (code 1#2 W.isStore (.lit 1#1)) (.lit 1#4)

  -- The bytes of the access start at `addr`. Bank `i` holds one of them, in the row of `addr + (7 - i)`.
  | _, .row i => .bits (wi .addr) 0 16 +. .lit (BitVec.ofNat 16 (7 - i.val))

  -- Which byte of the access bank `i` holds; it is part of the access if the number is at most `size`.
  | _, .lane i => .lit (BitVec.ofFin i) -. .bits (wi .addr) 0 3

  -- What was read, in the order of the addresses.
  | _, .rbyte k => sel8 (re .loadOff) fun o => R.q (o + k)

  | _, .op => .bits (re .ir) 0 7
  | _, .f3 => .bits (re .ir) 12 3
  | _, .f7 => .bits (re .ir) 25 7
  | _, .rd => .bits (re .ir) 7 5
  | _, .rs1 => .bits (re .ir) 15 5
  | _, .csrNo => .bits (re .ir) 20 12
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
  -- `sfence.vma` has nothing to do: every translation reads the page tables.
  | _, .isFence  => ((W.op =. .lit 0b0001111#7) &. oneOf W.f3 [0#3, 1#3]) |.
      ((W.op =. .lit 0b1110011#7) &. (W.f3 =. .lit 0#3) &. (W.f7 =. .lit 0b0001001#7) &. (W.rd =. .lit 0#5) &.
        allowedWith 20)
  | _, .isEcall  => R.ir =. .lit encEcall
  | _, .isEbreak => R.ir =. .lit encEbreak
  | _, .isWfi    => (R.ir =. .lit encWfi) &. allowedWith 21
  | _, .isMret   => (R.ir =. .lit encMret) &. (R.priv =. .lit PRIV_M)
  | _, .isSret   => (R.ir =. .lit encSret) &. allowedWith 22
  | _, .isCsr    => (W.op =. .lit 0b1110011#7) &. oneOf W.f3 [1#3, 2#3, 3#3, 5#3, 6#3, 7#3] &. W.csrOk
  | _, .isMulDiv => (W.f7 =. .lit 1#7) &.
      ((W.op =. .lit 0b0110011#7) |. ((W.op =. .lit 0b0111011#7) &. oneOf W.f3 [0#3, 4#3, 5#3, 6#3, 7#3]))
  | _, .illegal  => .not (W.isLui |. W.isAuipc |. W.isJal |. W.isJalr |. W.isBranch |. W.isLoad |. W.isStore |.
      W.isImm |. W.isReg |. W.isImmW |. W.isRegW |. W.isFence |. W.isEcall |. W.isEbreak |. W.isWfi |.
      W.isMulDiv |. W.isCsr |. W.isMret |. W.isSret)

  | _, .csrExists => between 0x300#12 0x306#12 |. between 0x340#12 0x344#12 |. between 0x3B0#12 0x3BF#12 |.
      (W.csrNo =. .lit 0x3A0#12) |. (W.csrNo =. .lit 0x3A2#12) |. (W.csrNo =. .lit 0x180#12) |.
      (W.csrNo =. .lit 0x100#12) |. between 0x104#12 0x106#12 |. (W.csrNo =. .lit 0x10A#12) |.
      between 0x140#12 0x144#12 |. (W.csrNo =. .lit 0x30A#12) |. (W.csrNo =. .lit 0xB00#12) |.
      between 0xB02#12 0xB1F#12 |. (W.csrNo =. .lit 0x320#12) |. between 0x323#12 0x33F#12 |. between 0xF11#12 0xF15#12
  | _, .csrWrites => (.bits (wi .f3) 0 2 =. .lit 1#2) |. .not (W.rs1 =. .lit 0#5)
  -- The number of a CSR has the least mode in bits 8 and 9, and ones in bits 10 and 11 if it is read-only.
  | _, .csrOk => .not (.ult (w := 2) R.priv
        (.mux ((W.csrNo =. .lit CSR_SATP) &. .bits (re (.csr .mstatus)) 20 1) (.lit PRIV_M) (.bits (wi .csrNo) 8 2))) &.
      .not (W.csrWrites &. (.bits (wi .csrNo) 10 2 =. .lit 3#2)) &. W.csrExists
  | _, .csrRd =>
      .mux (W.csrNo =. .lit CSR_MSTATUS) (csr .mstatus) <|
      .mux (W.csrNo =. .lit CSR_MISA) (.lit MISA_VALUE) <|
      .mux (W.csrNo =. .lit CSR_MTVEC) (csr .mtvec) <|
      .mux (W.csrNo =. .lit CSR_MEPC) (csr .mepc) <|
      .mux (W.csrNo =. .lit CSR_MCAUSE) (csr .mcause) <|
      .mux (W.csrNo =. .lit CSR_MTVAL) (csr .mtval) <|
      .mux (W.csrNo =. .lit CSR_PMPCFG0) (csr .pmpcfg0) <|
      .mux (W.csrNo =. .lit CSR_PMPADDR0) (csr (.pmpaddr 0)) <|
      .mux (W.csrNo =. .lit CSR_PMPADDR1) (csr (.pmpaddr 1)) <|
      .mux (W.csrNo =. .lit CSR_PMPADDR2) (csr (.pmpaddr 2)) <|
      .mux (W.csrNo =. .lit CSR_PMPADDR3) (csr (.pmpaddr 3)) <|
      .mux (W.csrNo =. .lit CSR_PMPADDR4) (csr (.pmpaddr 4)) <|
      .mux (W.csrNo =. .lit CSR_PMPADDR5) (csr (.pmpaddr 5)) <|
      .mux (W.csrNo =. .lit CSR_PMPADDR6) (csr (.pmpaddr 6)) <|
      .mux (W.csrNo =. .lit CSR_PMPADDR7) (csr (.pmpaddr 7)) <|
      .mux (W.csrNo =. .lit CSR_SATP) (csr .satp) <|
      .mux (W.csrNo =. .lit CSR_MCYCLE) (csr .cycle) <|
      .mux (W.csrNo =. .lit CSR_MINSTRET) (csr .instret) <|
      .mux (W.csrNo =. .lit CSR_SSTATUS) (csr .mstatus &. .lit SSTATUS_MASK) <|
      .mux (W.csrNo =. .lit CSR_MSCRATCH) (csr .mscratch) <|
      .mux (W.csrNo =. .lit CSR_MENVCFG) (csr .menvcfg) <|
      .mux (W.csrNo =. .lit CSR_SENVCFG) (csr .senvcfg) <|
      .mux (W.csrNo =. .lit CSR_STVEC) (csr .stvec) <|
      .mux (W.csrNo =. .lit CSR_SSCRATCH) (csr .sscratch) <|
      .mux (W.csrNo =. .lit CSR_SEPC) (csr .sepc) <|
      .mux (W.csrNo =. .lit CSR_SCAUSE) (csr .scause) <|
      .mux (W.csrNo =. .lit CSR_STVAL) (csr .stval) (.lit 0#64)
  | _, .csrSrc => .mux (.bits (wi .f3) 2 1) (.zext (wi .rs1) 64) R.a
  | _, .csrNew => .mux (.bits (wi .f3) 1 1)
      (.mux (.bits (wi .f3) 0 1) (W.csrRd &. .not W.csrSrc) (W.csrRd |. W.csrSrc)) W.csrSrc
  | _, .csrWe => W.inExec &. W.isCsr &. W.csrWrites
  | _, .mstatusIn => .mux (W.csrNo =. .lit CSR_MSTATUS) W.csrNew
      ((csr .mstatus &. .lit (~~~SSTATUS_MASK)) |. (W.csrNew &. .lit SSTATUS_MASK))
  | _, .mstatusNew => (csr .mstatus &. .lit (~~~MSTATUS_FIELDS)) |. (W.mstatusIn &. .lit MSTATUS_FIELDS)
  -- `pmpaddr` is locked with its own entry, and by a locked top-of-range entry above it.
  | _, .pmpLocked i =>
      let own : E 1 := .not ((.bits (re (.csr .pmpcfg0)) (8 * i.val) 8 &. .lit PMP_L) =. .lit 0#8)
      if i.val < 7 then
        own |. ((.bits (re (.csr .pmpcfg0)) (8 * (i.val + 1)) 8 &. .lit 0x98#8) =. .lit 0x88#8)
      else own
  | _, .returns => W.isMret |. W.isSret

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
  | _, .npc    => .mux W.returns (.mux W.isMret (csr .mepc) (csr .sepc) &. .lit (~~~3#64)) (.mux W.jump W.target W.pc4)

  | _, .isByte    => .bits (wi .f3) 0 2 =. .lit 0#2
  | _, .loadUart  => W.isLoad &. W.isByte &. W.isUart
  | _, .storeUart => W.isStore &. W.isByte &. (W.permitted &. W.isUart)
  | _, .memFault  => (W.isLoad |. W.isStore) &. .not (W.permitted &. (W.inRam |. (W.isByte &. W.isUart)))
  | _, .startLoad => W.inExec &. W.isLoad &. (W.permitted &. W.inRam)
  | _, .store     => W.inExec &. W.isStore &. (W.permitted &. W.inRam)
  | _, .half => .cat (.ref (wi (.rbyte 1))) (.ref (wi (.rbyte 0)))
  | _, .word => word fun k => W.rbyte (k.castLE (by decide))
  | _, .loaded => sel8 (wi .f3) fun
      | 0 => .sext (wi (.rbyte 0)) 64
      | 1 => .sext (wi .half) 64
      | 2 => .sext (wi .word) 64
      | 4 => .zext (wi (.rbyte 0)) 64
      | 5 => .zext (wi .half) 64
      | 6 => .zext (wi .word) 64
      | _ => W.pte

  | _, .trap   => W.illegal |. W.isEcall |. W.isEbreak |. W.misaligned |. W.memFault
  | _, .result => .mux W.inMem W.loaded <|
      .mux W.inMulDiv W.mdVal <|
      .mux W.isCsr W.csrRd <|
      .mux W.isLui W.immUx <|
      .mux W.isAuipc (R.pc +. W.immUx) <|
      .mux (W.isJal |. W.isJalr) W.pc4 <|
      .mux (W.isImmW |. W.isRegW) W.aluwx <|
      .mux W.isLoad (.mux (.bits (wi .addr) 0 3 =. .lit 5#3) (.lit 0x60#64) (.lit 0#64)) W.alu
  | _, .writeRd => .not (W.rd =. .lit 0#5) &. (W.late |. (W.inExec &. .not W.trap &.
      (W.isLui |. W.isAuipc |. W.isJal |. W.isJalr |. W.isImm |. W.isReg |. W.isImmW |. W.isRegW |. W.loadUart |. W.isCsr)))
  | _, .uartValid => W.inExec &. W.storeUart &. (.bits (wi .addr) 0 3 =. .lit 0#3)
  | _, .uartByte => .bits (re .b) 0 8
where
  csr (c : Csr) : E 64 := .ref (re (.csr c))
  /-- The mode of loads and stores. With `MPRV` machine mode uses the one in `MPP`. -/
  dataPriv : E 2 := .mux ((R.priv =. .lit PRIV_M) &. .bits (re (.csr .mstatus)) 17 1) (.bits (re (.csr .mstatus)) 11 2) R.priv
  /-- The number of a cause from its bits. -/
  code (high : BitVec 2) (bit1 bit0 : E 1) : E 4 := ((Expr.lit high).cat bit1).cat bit0
  /-- A bit of the entry of the page table. -/
  pteBit (i : Nat) : E 1 := .bits (wi .pte) i 1
  /-- The access reaches the second or the third word. -/
  second : E 1 := .bits (wi .pmpSpan) 2 1 |. .bits (wi .pmpSpan) 3 1
  third : E 1 := .bits (wi .pmpSpan) 3 1
  /-- The value of `f` for the first entry that matches the word `k`. -/
  first {w : Nat} (k : Fin 3) (f : Fin 8 → E w) (none : E w) : E w :=
    .mux (W.pmpMatch k 0) (f 0) <| .mux (W.pmpMatch k 1) (f 1) <| .mux (W.pmpMatch k 2) (f 2) <|
    .mux (W.pmpMatch k 3) (f 3) <| .mux (W.pmpMatch k 4) (f 4) <| .mux (W.pmpMatch k 5) (f 5) <|
    .mux (W.pmpMatch k 6) (f 6) <| .mux (W.pmpMatch k 7) (f 7) none
  /-- M-mode, or S-mode if the given bit of `mstatus` is 0. -/
  allowedWith (bit : Nat) : E 1 :=
    .not ((R.priv =. .lit PRIV_U) |. ((R.priv =. .lit PRIV_S) &. .bits (re (.csr .mstatus)) bit 1))
  /-- The number of the CSR is between `lo` and `hi`. -/
  between (lo hi : BitVec 12) : E 1 := .not (.ult (w := 12) W.csrNo (.lit lo)) &. .not (.ult (w := 12) (.lit hi) W.csrNo)

/-- Order in which the wires can be computed. -/
def depth : {w : Nat} → W w → Nat
  | _, .inFetch | _, .inExec | _, .inMem | _, .inMulDiv | _, .inTrap | _, .inWalk | _, .inEntry
  | _, .bw | _, .mdSum | _, .mdRest
  | _, .op | _, .f3 | _, .f7 | _, .rd | _, .rs1 | _, .csrNo | _, .immI | _, .immS | _, .immB
  | _, .immJ | _, .immU | _, .isEcall | _, .isEbreak | _, .isWfi | _, .isMret | _, .isSret | _, .pmpLocked _
  | _, .pmpTop _ | _, .pmpKeep _ | _, .aw | _, .pc4 | _, .rbyte _ | _, .uartByte => 0
  | _, .immIx | _, .immSx | _, .immBx | _, .immJx | _, .immUx | _, .immIw | _, .size | _, .isByte | _, .dataSide
  | _, .isLui | _, .isAuipc | _, .isJal | _, .isJalr | _, .isBranch | _, .isLoad | _, .isStore | _, .isImm | _, .isReg
  | _, .isImmW | _, .isRegW | _, .isFence | _, .isMulDiv | _, .taken | _, .begins | _, .returns
  | _, .csrExists | _, .csrWrites | _, .csrRd | _, .csrSrc | _, .half | _, .word | _, .pte
  | _, .mdA | _, .mdB | _, .mdDone | _, .mdDiff | _, .mdFits | _, .mdSel | _, .mdCarry => 1
  | _, .vaddr | _, .accPriv | _, .pteLeaf | _, .opB | _, .shamt | _, .opBw | _, .shamtw | _, .target | _, .jump
  | _, .csrOk | _, .csrNew
  | _, .mdNegA | _, .mdNegB | _, .mdStart | _, .late | _, .mdSigned => 2
  | _, .addr | _, .needWalk | _, .pteAllows | _, .alu | _, .aluw | _, .misaligned | _, .npc | _, .isCsr
  | _, .mstatusIn | _, .loaded | _, .mdNeg | _, .mdLow => 3
  | _, .startWalk | _, .pteFault | _, .last | _, .isUart | _, .row _ | _, .lane _ | _, .pmpAt _ | _, .pmpSpan | _, .aligned
  | _, .aluwx | _, .mdVal | _, .illegal | _, .csrWe | _, .mstatusNew => 4
  | _, .inRam | _, .crosses | _, .loadUart | _, .pmpBelow _ _ | _, .result => 5
  | _, .pmpMatch _ _ => 6
  | _, .pmpFirst _ | _, .pmpCfg _ => 7
  | _, .pmpOk _ => 8
  | _, .permitted | _, .faultAddr | _, .accCause => 9
  | _, .faultVa | _, .memFault | _, .startLoad | _, .store | _, .storeUart => 10
  | _, .trap | _, .uartValid => 11
  | _, .writeRd => 12

/-- Next value of each register. -/
def next : {w : Nat} → R w → E w
  | _, .phase =>
    .mux W.startWalk (.lit Phase.walk) <|
    .mux W.inFetch (.mux (W.permitted &. W.inRam) (.lit Phase.decode) (.lit Phase.trap)) <|
    .mux W.inWalk (.mux (W.permitted &. W.inRam) (.lit Phase.entry) (.lit Phase.trap)) <|
    .mux W.inEntry
      (.mux W.pteFault (.lit Phase.trap) <|
        .mux W.pteLeaf (.mux R.data (.lit Phase.exec) (.lit Phase.fetch)) (.lit Phase.walk)) <|
    .mux (R.phase =. .lit Phase.decode) (.lit Phase.exec) <|
    .mux W.inExec
      (.mux W.trap (.lit Phase.trap) <|
        .mux W.isWfi (.lit Phase.halted) <| .mux W.startLoad (.lit Phase.mem) <|
        .mux W.mdStart (.lit Phase.mulDiv) (.lit Phase.fetch)) <|
    .mux (W.late |. W.inTrap) (.lit Phase.fetch) R.phase
  | _, .pc => .mux W.late W.pc4 <|
      .mux W.inTrap (csr .mtvec &. .lit (~~~3#64)) <|
      .mux (W.inExec &. .not (W.trap |. W.startLoad |. W.mdStart)) W.npc R.pc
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
  | _, .physical => W.startWalk |. W.inWalk |. W.inEntry
  | _, .pa =>
    -- The page number, for a large page with the lower parts of the address, and then the place in the page or in the table.
    .mux W.inEntry
      (.cat (.cat (.cat (.bits (wi .pte) 28 26)
          (.mux (W.pteLeaf &. .bits (re .level) 1 1) (.bits (wi .vaddr) 21 9) (.bits (wi .pte) 19 9)))
          (.mux (W.pteLeaf &. .not (R.level =. .lit 0#2)) (.bits (wi .vaddr) 12 9) (.bits (wi .pte) 10 9)))
        (.mux W.pteLeaf (.bits (wi .vaddr) 0 12)
          (.cat (.mux (.bits (re .level) 1 1) (.bits (wi .vaddr) 21 9) (.bits (wi .vaddr) 12 9)) (.lit 0#3))))
      (.cat (.cat (.bits (re (.csr .satp)) 0 44) (.bits (wi .vaddr) 30 9)) (.lit 0#3))
  | _, .level => .mux W.inEntry (R.level -. .lit 1#2) (.mux W.inWalk R.level (.lit 2#2))
  | _, .data => W.dataSide
  | _, .cause =>
    .mux W.inExec
      (.mux W.isEcall (.mux (R.priv =. .lit PRIV_U) (.lit 8#4) <| .mux (R.priv =. .lit PRIV_S) (.lit 9#4) (.lit 11#4)) <|
        .mux W.isEbreak (.lit 3#4) <| .mux W.illegal (.lit 2#4) <|
        .mux W.jump (.lit 0#4) W.accCause) W.accCause
  | _, .tval =>
    .mux W.inExec
      (.mux (W.isEcall |. W.isEbreak) (.lit 0#64) <| .mux W.illegal (.zext (re .ir) 64) <|
        .mux W.jump W.target W.faultVa) W.vaddr
  | _, .priv =>
    .mux W.inTrap (.lit PRIV_M) <|
    .mux (W.inExec &. W.isMret) (.bits (re (.csr .mstatus)) 11 2) <|
    .mux (W.inExec &. W.isSret) (.mux (.bits (re (.csr .mstatus)) 8 1) (.lit PRIV_S) (.lit PRIV_U)) R.priv
  | _, .csr c =>
    .mux W.begins (counted c) <|
    .mux W.inTrap (trapped c) <|
    .mux W.csrWe (written c) <|
    .mux (W.inExec &. W.returns) (returned c) (csr c)
where
  csr (c : Csr) : E 64 := .ref (re (.csr c))
  /-- At the start of an instruction. Both counters count instructions, `instret` without those that trap. -/
  counted : Csr → E 64
    | .cycle   => csr .cycle +. .lit 1#64
    | .instret => csr .instret +. .lit 1#64
    | c        => csr c
  /-- At an exception. -/
  trapped : Csr → E 64
    | .mepc    => R.pc
    | .mcause  => .zext (re .cause) 64
    | .mtval   => R.tval
    | .mstatus => (csr .mstatus &. .lit (~~~0x1888#64)) |. .shl (.zext (re .priv) 64) (.lit 11#4) |.
        .shl (csr .mstatus &. .lit 8#64) (.lit 4#3)
    | .instret => csr .instret -. .lit 1#64
    | c        => csr c
  /-- At `mret` or `sret`. -/
  returned : Csr → E 64
    | .mstatus =>
      let mret : E 64 := (csr .mstatus &. .lit (~~~0x1888#64)) |. .lit 0x80#64 |.
        .lshr (csr .mstatus &. .lit 0x80#64) (.lit 4#3)
      .mux W.isMret (.mux (.bits (re (.csr .mstatus)) 11 2 =. .lit 3#2) mret (mret &. .lit (~~~0x20000#64)))
        ((csr .mstatus &. .lit (~~~0x20122#64)) |. .lit 0x20#64 |. .lshr (csr .mstatus &. .lit 0x20#64) (.lit 4#3))
    | c => csr c
  /-- `v` if the instruction names the CSR `n`. -/
  sel (n : BitVec 12) (v old : E 64) : E 64 := .mux (W.csrNo =. .lit n) v old
  tvec (old : E 64) : E 64 :=
    .mux (.bits (wi .csrNew) 1 1) ((W.csrNew &. .lit (~~~3#64)) |. (old &. .lit 3#64)) W.csrNew
  /-- Byte `i` of `pmpcfg0`. A locked byte stays, and reserved combinations become legal ones. -/
  cfgByte (i : Fin 8) : E 8 :=
    let old : E 8 := .bits (re (.csr .pmpcfg0)) (8 * i.val) 8
    let new : E 8 := .bits (wi .csrNew) (8 * i.val) 8
    .mux (.not ((old &. .lit PMP_L) =. .lit 0#8)) old
      (.mux ((new &. .lit 3#8) =. .lit 2#8) (new &. .lit 0x98#8) (new &. .lit 0x9F#8))
  /-- At an instruction that writes a CSR. -/
  written : Csr → E 64
    | .mstatus   => .mux ((W.csrNo =. .lit CSR_MSTATUS) |. (W.csrNo =. .lit CSR_SSTATUS))
        (.mux (.bits (wi .mstatusNew) 11 2 =. .lit 2#2) (W.mstatusNew &. .lit (~~~0x1800#64)) W.mstatusNew) (csr .mstatus)
    | .mtvec     => sel CSR_MTVEC (tvec (csr .mtvec)) (csr .mtvec)
    | .mepc      => sel CSR_MEPC (W.csrNew &. .lit (~~~3#64)) (csr .mepc)
    | .mcause    => sel CSR_MCAUSE W.csrNew (csr .mcause)
    | .mtval     => sel CSR_MTVAL W.csrNew (csr .mtval)
    | .pmpcfg0   => sel CSR_PMPCFG0 (dword cfgByte) (csr .pmpcfg0)
    | .pmpaddr i => .mux ((W.csrNo =. .lit (CSR_PMPADDR0 + BitVec.ofNat 12 i.val)) &. .not (W.pmpLocked i))
        (W.csrNew &. .lit 0x003FFFFFFFFFFFFF#64) (csr (.pmpaddr i))
    | .satp      => .mux ((W.csrNo =. .lit CSR_SATP) &. oneOf (.bits (wi .csrNew) 60 4) [0#4, 8#4]) W.csrNew (csr .satp)
    | .mscratch  => sel CSR_MSCRATCH W.csrNew (csr .mscratch)
    | .menvcfg   => sel CSR_MENVCFG (W.csrNew &. .lit ENVCFG_MASK) (csr .menvcfg)
    | .senvcfg   => sel CSR_SENVCFG (W.csrNew &. .lit ENVCFG_MASK) (csr .senvcfg)
    | .stvec     => sel CSR_STVEC (tvec (csr .stvec)) (csr .stvec)
    | .sscratch  => sel CSR_SSCRATCH W.csrNew (csr .sscratch)
    | .sepc      => sel CSR_SEPC (W.csrNew &. .lit (~~~3#64)) (csr .sepc)
    | .scause    => sel CSR_SCAUSE W.csrNew (csr .scause)
    | .stval     => sel CSR_STVAL W.csrNew (csr .stval)
    | .cycle     => sel CSR_MCYCLE W.csrNew (csr .cycle)
    -- The count of this instruction is already in the register.
    | .instret   => sel CSR_MINSTRET (W.csrNew -. .lit 1#64) (csr .instret)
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
  | _, .priv => PRIV_M
  | _, .csr .mstatus => 0x0000000A00001800#64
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
  case pmpLocked k => revert k; decide
  case pmpAt k => revert k; decide
  case pmpTop i => revert i; decide
  case pmpKeep i => revert i; decide
  case pmpBelow k i => revert k i; decide
  case pmpMatch k i => revert k i; decide
  case pmpFirst k => revert k; decide
  case pmpCfg k => revert k; decide
  case pmpOk k => revert k; decide
  all_goals rfl

/-! ### Printing -/

/-- The numbers of the banks. -/
def banks : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

def words : List (Fin 3) := [0, 1, 2]

def csrs : List Csr :=
  [.mstatus, .mtvec, .mepc, .mcause, .mtval, .pmpcfg0] ++ banks.map .pmpaddr ++
  [.satp, .mscratch, .menvcfg, .senvcfg, .stvec, .sscratch, .sepc, .scause, .stval, .cycle, .instret]

def bankName (s : String) (i : Fin 8) : String := s!"{s}{i.val}"

def wordName (s : String) (k : Fin 3) : String := s!"{s}{k.val}"

def csrName : Csr → String
  | .mstatus => "mstatus" | .mtvec => "mtvec" | .mepc => "mepc" | .mcause => "mcause" | .mtval => "mtval"
  | .pmpcfg0 => "pmpcfg0" | .pmpaddr i => bankName "pmpaddr" i | .satp => "satp" | .mscratch => "mscratch"
  | .menvcfg => "menvcfg" | .senvcfg => "senvcfg" | .stvec => "stvec" | .sscratch => "sscratch" | .sepc => "sepc"
  | .scause => "scause" | .stval => "stval" | .cycle => "mcycle" | .instret => "minstret"

def names : Names R W M where
  module := "pp_rv64im_core"
  header :=
    [ "RV64IM processor with three modes, address translation, memory protection, exceptions, 64 KB of memory and a transmit-only UART."
    , "Printed from PhysProofSoC.Core64.core (Lean). Do not edit." ]
  reg := fun
    | .phase => "phase" | .pc => "pc" | .ir => "ir" | .a => "a" | .b => "b" | .hi => "hi" | .cnt => "cnt"
    | .neg => "neg" | .q i => bankName "q" i
    | .loadOff => "load_off" | .physical => "physical" | .pa => "pa" | .level => "level" | .data => "data"
    | .cause => "cause" | .tval => "tval" | .priv => "priv" | .csr c => csrName c
  wire := fun
    | .inFetch => "in_fetch" | .inExec => "in_exec" | .inMem => "in_mem" | .inMulDiv => "in_mul_div"
    | .inTrap => "in_trap" | .inWalk => "in_walk" | .inEntry => "in_entry" | .begins => "begins"
    | .late => "late" | .dataSide => "data_side" | .vaddr => "vaddr" | .needWalk => "need_walk" | .startWalk => "start_walk"
    | .pte => "pte" | .pteLeaf => "pte_leaf" | .pteAllows => "pte_allows" | .pteFault => "pte_fault" | .crosses => "crosses"
    | .addr => "addr" | .last => "last"
    | .size => "size" | .inRam => "in_ram" | .isUart => "is_uart" | .row i => bankName "row" i
    | .accPriv => "acc_priv" | .pmpAt k => wordName "pmp_at" k | .pmpSpan => "pmp_span" | .pmpTop i => bankName "pmp_top" i
    | .pmpKeep i => bankName "pmp_keep" i | .pmpBelow k i => bankName (wordName "pmp_below" k ++ "_") i
    | .pmpMatch k i => bankName (wordName "pmp_match" k ++ "_") i | .pmpFirst k => wordName "pmp_first" k
    | .pmpCfg k => wordName "pmp_cfg" k | .pmpOk k => wordName "pmp_ok" k | .aligned => "aligned"
    | .permitted => "permitted" | .faultAddr => "fault_addr" | .faultVa => "fault_va" | .accCause => "acc_cause"
    | .lane i => bankName "lane" i | .rbyte k => bankName "rbyte" k | .op => "op" | .f3 => "f3" | .f7 => "f7"
    | .rd => "rd" | .rs1 => "rs1" | .csrNo => "csr_no" | .immI => "imm_i" | .immS => "imm_s" | .immB => "imm_b" | .immJ => "imm_j" | .immU => "imm_u"
    | .immIx => "imm_ix" | .immSx => "imm_sx" | .immBx => "imm_bx" | .immJx => "imm_jx" | .immUx => "imm_ux"
    | .immIw => "imm_iw" | .isLui => "is_lui" | .isAuipc => "is_auipc" | .isJal => "is_jal" | .isJalr => "is_jalr"
    | .isBranch => "is_branch" | .isLoad => "is_load" | .isStore => "is_store" | .isImm => "is_imm"
    | .isReg => "is_reg" | .isImmW => "is_imm_w" | .isRegW => "is_reg_w" | .isFence => "is_fence"
    | .isEcall => "is_ecall" | .isEbreak => "is_ebreak" | .isWfi => "is_wfi" | .isMulDiv => "is_mul_div"
    | .isCsr => "is_csr" | .isMret => "is_mret" | .isSret => "is_sret" | .illegal => "illegal"
    | .csrExists => "csr_exists" | .csrWrites => "csr_writes" | .csrOk => "csr_ok" | .csrRd => "csr_rd"
    | .csrSrc => "csr_src" | .csrNew => "csr_new" | .csrWe => "csr_we" | .mstatusIn => "mstatus_in"
    | .mstatusNew => "mstatus_new" | .pmpLocked i => bankName "pmp_locked" i | .returns => "returns"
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
    [⟨_, .loadOff⟩, ⟨_, .physical⟩, ⟨_, .pa⟩, ⟨_, .level⟩, ⟨_, .data⟩, ⟨_, .cause⟩, ⟨_, .tval⟩, ⟨_, .priv⟩] ++ csrs.map (fun c => ⟨_, .csr c⟩)
  wires :=
    [⟨_, .inFetch⟩, ⟨_, .inExec⟩, ⟨_, .inMem⟩, ⟨_, .inMulDiv⟩, ⟨_, .inTrap⟩, ⟨_, .inWalk⟩, ⟨_, .inEntry⟩,
     ⟨_, .begins⟩, ⟨_, .late⟩, ⟨_, .dataSide⟩, ⟨_, .vaddr⟩, ⟨_, .needWalk⟩, ⟨_, .startWalk⟩, ⟨_, .pte⟩, ⟨_, .pteLeaf⟩,
     ⟨_, .pteAllows⟩, ⟨_, .pteFault⟩, ⟨_, .crosses⟩, ⟨_, .addr⟩, ⟨_, .last⟩,
     ⟨_, .size⟩, ⟨_, .inRam⟩, ⟨_, .isUart⟩, ⟨_, .accPriv⟩, ⟨_, .pmpSpan⟩] ++
    words.map (fun k => ⟨_, .pmpAt k⟩) ++ banks.map (fun i => ⟨_, .pmpTop i⟩) ++ banks.map (fun i => ⟨_, .pmpKeep i⟩) ++
    words.flatMap (fun k => banks.map fun i => ⟨_, .pmpBelow k i⟩) ++
    words.flatMap (fun k => banks.map fun i => ⟨_, .pmpMatch k i⟩) ++
    words.map (fun k => ⟨_, .pmpFirst k⟩) ++ words.map (fun k => ⟨_, .pmpCfg k⟩) ++ words.map (fun k => ⟨_, .pmpOk k⟩) ++
    [⟨_, .aligned⟩, ⟨_, .permitted⟩, ⟨_, .faultAddr⟩, ⟨_, .faultVa⟩, ⟨_, .accCause⟩] ++
    banks.map (fun i => ⟨_, .row i⟩) ++ banks.map (fun i => ⟨_, .lane i⟩) ++
    banks.map (fun i => ⟨_, .rbyte i⟩) ++
    [⟨_, .op⟩, ⟨_, .f3⟩, ⟨_, .f7⟩, ⟨_, .rd⟩, ⟨_, .rs1⟩, ⟨_, .csrNo⟩, ⟨_, .immI⟩, ⟨_, .immS⟩, ⟨_, .immB⟩, ⟨_, .immJ⟩, ⟨_, .immU⟩, ⟨_, .immIx⟩,
     ⟨_, .immSx⟩, ⟨_, .immBx⟩, ⟨_, .immJx⟩, ⟨_, .immUx⟩, ⟨_, .immIw⟩, ⟨_, .isLui⟩, ⟨_, .isAuipc⟩, ⟨_, .isJal⟩,
     ⟨_, .isJalr⟩, ⟨_, .isBranch⟩, ⟨_, .isLoad⟩, ⟨_, .isStore⟩, ⟨_, .isImm⟩, ⟨_, .isReg⟩, ⟨_, .isImmW⟩, ⟨_, .isRegW⟩,
     ⟨_, .isFence⟩, ⟨_, .isEcall⟩, ⟨_, .isEbreak⟩, ⟨_, .isWfi⟩, ⟨_, .isMulDiv⟩, ⟨_, .isCsr⟩,
     ⟨_, .isMret⟩, ⟨_, .isSret⟩, ⟨_, .illegal⟩, ⟨_, .csrExists⟩, ⟨_, .csrWrites⟩, ⟨_, .csrOk⟩, ⟨_, .csrRd⟩,
     ⟨_, .csrSrc⟩, ⟨_, .csrNew⟩, ⟨_, .csrWe⟩, ⟨_, .mstatusIn⟩, ⟨_, .mstatusNew⟩, ⟨_, .returns⟩] ++
    banks.map (fun i => ⟨_, .pmpLocked i⟩) ++
    [⟨_, .opB⟩, ⟨_, .shamt⟩, ⟨_, .alu⟩, ⟨_, .aw⟩, ⟨_, .opBw⟩, ⟨_, .shamtw⟩,
     ⟨_, .aluw⟩, ⟨_, .aluwx⟩, ⟨_, .bw⟩, ⟨_, .mdA⟩, ⟨_, .mdB⟩, ⟨_, .mdNegA⟩, ⟨_, .mdNegB⟩, ⟨_, .mdNeg⟩, ⟨_, .mdStart⟩,
     ⟨_, .mdDone⟩, ⟨_, .mdSum⟩, ⟨_, .mdRest⟩, ⟨_, .mdDiff⟩, ⟨_, .mdFits⟩, ⟨_, .mdSel⟩, ⟨_, .mdCarry⟩, ⟨_, .mdSigned⟩,
     ⟨_, .mdLow⟩, ⟨_, .mdVal⟩, ⟨_, .pc4⟩, ⟨_, .target⟩, ⟨_, .taken⟩, ⟨_, .jump⟩, ⟨_, .misaligned⟩, ⟨_, .npc⟩,
     ⟨_, .isByte⟩, ⟨_, .loadUart⟩, ⟨_, .storeUart⟩, ⟨_, .memFault⟩, ⟨_, .startLoad⟩, ⟨_, .store⟩, ⟨_, .half⟩,
     ⟨_, .word⟩, ⟨_, .loaded⟩, ⟨_, .trap⟩, ⟨_, .result⟩, ⟨_, .writeRd⟩, ⟨_, .uartValid⟩, ⟨_, .uartByte⟩]
  mems := ⟨_, _, .regs⟩ :: banks.map fun i => ⟨_, _, .bank i⟩
  outputs :=
    [ ("phase_o", ⟨_, re .phase⟩), ("begins_o", ⟨_, .wire .begins⟩), ("pc_o", ⟨_, re .pc⟩), ("cause_o", ⟨_, re .cause⟩), ("tval_o", ⟨_, re .tval⟩)
    , ("uart_valid", ⟨_, wi .uartValid⟩), ("uart_byte", ⟨_, .wire .uartByte⟩) ]

theorem fin8 {p : Fin 8 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7)
    (i : Fin 8) : p i := by
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7

theorem fin3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (k : Fin 3) : p k := by
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2

/-- The lists above are complete, so the printer leaves no signal out. -/
theorem names_complete :
    (∀ {w} (r : R w), (⟨w, r⟩ : Σ w, R w) ∈ names.regs) ∧ (∀ {w} (x : W w), (⟨w, x⟩ : Σ w, W w) ∈ names.wires) ∧
    (∀ {a d} (m : M a d), (⟨a, d, m⟩ : Σ a, Σ d, M a d) ∈ names.mems) := by
  refine ⟨fun r => ?_, fun x => ?_, fun m => ?_⟩
  · cases r
    case q k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case csr c =>
      cases c
      case pmpaddr k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
      all_goals repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    all_goals repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
  · cases x
    case row k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case lane k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case rbyte k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpLocked k => revert k; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpAt k => revert k; apply fin3 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpTop i => revert i; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpKeep i => revert i; apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpBelow k i => revert k; apply fin3 <;> revert i <;> apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpMatch k i => revert k; apply fin3 <;> revert i <;> apply fin8 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpFirst k => revert k; apply fin3 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpCfg k => revert k; apply fin3 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
    case pmpOk k => revert k; apply fin3 <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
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
  · cases r
    case csr c => cases c <;> rfl
    all_goals rfl
  · cases x
    case rbyte k => revert k; decide
    case pmpLocked k => revert k; decide
    case pmpKeep i => revert i; decide
    case pmpMatch k i => revert k i; decide
    all_goals rfl
  · cases m
    case bank k => revert k; decide
    all_goals rfl

def verilog : String := core.verilog names

end PhysProofSoC.Core64
