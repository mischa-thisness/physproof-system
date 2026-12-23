import PhysProofISA.Bits
/-!
# PhysProofISA.Rv64Isa — Formal RISC-V RV64I (without `fence` and the `*w` instructions) + Zicsr + 4-Entry Locked PMP + NS16550A UART

Bit-precise operational semantics over `BitVec 64` registers, CSRs (`pmpcfg0`, `pmpaddr0..3`,
`mstatus`, `misa`, `mtvec`, `mepc`, `mcause`, `mtval`, `mcycle`, `minstret`, `satp`, `sstatus` and those of
`Stage3Aux`), M/S/U privilege modes, hardware-locked W^X 4-entry PMP (RISC-V Privileged Spec v1.12 §3.7.1),
unified 64 KB physical DRAM, and QEMU `virt` NS16550A UART MMIO (`0x10000000`).

Preserves the Phase-1 `MachineState` / `step` / `run` model for full backward compatibility with
Phase-1 boot proofs while adding the full Stage-1 `SecureState` / `stepSecure` / `runSecure`
hardware-isolation model. Designed for `bv_decide` / kernel verification with zero `sorry` and
zero custom axioms.
-/

namespace PhysProofISA.Rv64

/-- QEMU `virt` physical base address for reset vector ROM / DRAM. -/
def RESET_PC : BitVec 64 := 0x80000000#64

/-- Physical DRAM base address and size (64 KB: `0x8000_0000..0x8000_FFFF`). -/
def DRAM_BASE : BitVec 64 := RESET_PC
def DRAM_SIZE : BitVec 64 := 0x10000#64

/-- Stage-1 4 KB physical memory region bases. -/
def MROM_BASE  : BitVec 64 := 0x80000000#64
def VAULT_BASE : BitVec 64 := 0x80001000#64
def UCODE_BASE : BitVec 64 := 0x80002000#64
def UDATA_BASE : BitVec 64 := 0x80003000#64

/-- QEMU `virt` NS16550A UART0 MMIO base address (THR at offset +0, LSR at offset +5). -/
def UART0_BASE : BitVec 64 := 0x10000000#64

/-- Standard RISC-V CSR addresses (Privileged Spec v1.12). -/
def CSR_SATP     : BitVec 12 := 0x180#12
def CSR_MSTATUS  : BitVec 12 := 0x300#12
def CSR_MISA     : BitVec 12 := 0x301#12
def CSR_MTVEC    : BitVec 12 := 0x305#12
def CSR_MEPC     : BitVec 12 := 0x341#12
def CSR_MCAUSE   : BitVec 12 := 0x342#12
def CSR_MTVAL    : BitVec 12 := 0x343#12
def CSR_PMPCFG0  : BitVec 12 := 0x3A0#12
def CSR_PMPADDR0 : BitVec 12 := 0x3B0#12
def CSR_PMPADDR1 : BitVec 12 := 0x3B1#12
def CSR_PMPADDR2 : BitVec 12 := 0x3B2#12
def CSR_PMPADDR3 : BitVec 12 := 0x3B3#12
def CSR_MCYCLE   : BitVec 12 := 0xB00#12
def CSR_MINSTRET : BitVec 12 := 0xB02#12

/-- `misa`, read-only here: `MXL = 2` (RV64) and the letters I (bit 8), M (12), S (18) and U (20). A, C, D
    and F are absent. All models share this constant. `Stage3Isa` and `SocCore` have the whole M extension;
    `stepSecure` reports M too, but every instruction of M is illegal there. `SocCore` also has non-standard
    instructions (`custom-0`) and does not report them: X (bit 23) is 0. -/
def MISA_VALUE : BitVec 64 := 0x8000000000141100#64

/-- RISC-V Privilege Modes (`mstatus.MPP` encoding). -/
def PRIV_U : BitVec 2 := 0#2
def PRIV_S : BitVec 2 := 1#2
def PRIV_M : BitVec 2 := 3#2

/-- RISC-V Synchronous Exception Cause Codes (`mcause`). -/
def CAUSE_FETCH_MISALIGNED : BitVec 64 := 0#64
def CAUSE_FETCH_FAULT  : BitVec 64 := 1#64
def CAUSE_ILLEGAL_INSN : BitVec 64 := 2#64
def CAUSE_BREAKPOINT   : BitVec 64 := 3#64
def CAUSE_LOAD_FAULT   : BitVec 64 := 5#64
def CAUSE_STORE_FAULT  : BitVec 64 := 7#64
def CAUSE_ECALL_U      : BitVec 64 := 8#64
def CAUSE_ECALL_S      : BitVec 64 := 9#64
def CAUSE_ECALL_M      : BitVec 64 := 11#64

/-- RISC-V PMP configuration bitfield constants (Privileged Spec v1.12 §3.7.1). -/
def PMP_R       : BitVec 8 := 0x01#8
def PMP_W       : BitVec 8 := 0x02#8
def PMP_X       : BitVec 8 := 0x04#8
def PMP_A_OFF   : BitVec 8 := 0x00#8
def PMP_A_TOR   : BitVec 8 := 0x08#8
def PMP_A_NA4   : BitVec 8 := 0x10#8
def PMP_A_NAPOT : BitVec 8 := 0x18#8
def PMP_L       : BitVec 8 := 0x80#8

/-- Stage-1 Hardware-Enforced 4-Entry PMP Configuration Contract:
    - PMP0 (`0x8000_0000..0x8000_0FFF`, 4 KB): M-mode Firmware ROM + Trap Handler (`cfg0 = 0x18`)
    - PMP1 (`0x8000_1000..0x8000_1FFF`, 4 KB): M-mode Secret/Key Vault RAM (`cfg1 = 0x18`)
    - PMP2 (`0x8000_2000..0x8000_2FFF`, 4 KB): Locked W^X U-mode Code Sandbox (`cfg2 = 0x9D`)
    - PMP3 (`0x8000_3000..0x8000_3FFF`, 4 KB): Locked W^X U-mode Data Sandbox (`cfg3 = 0x9B`) -/
def STAGE1_PMPADDR0 : BitVec 64 := 0x200001FF#64
def STAGE1_PMPADDR1 : BitVec 64 := 0x200005FF#64
def STAGE1_PMPADDR2 : BitVec 64 := 0x200009FF#64
def STAGE1_PMPADDR3 : BitVec 64 := 0x20000DFF#64
def STAGE1_PMPCFG0  : BitVec 64 := 0x000000009B9D1818#64

/-- Physical address range predicates for Stage-1 regions and 64 KB DRAM. -/
def inDram (a : BitVec 64) : Bool :=
  DRAM_BASE <= a && a < DRAM_BASE + DRAM_SIZE

def inMModeRom (a : BitVec 64) : Bool :=
  0x80000000#64 <= a && a <= 0x80000FFF#64

def inVault (a : BitVec 64) : Bool :=
  0x80001000#64 <= a && a <= 0x80001FFF#64

def inUCode (a : BitVec 64) : Bool :=
  0x80002000#64 <= a && a <= 0x80002FFF#64

def inUData (a : BitVec 64) : Bool :=
  0x80003000#64 <= a && a <= 0x80003FFF#64

/-! ### Bit-Exact RV64I + Zicsr Instruction Encoders (Little-Endian 32-bit Words) -/

def encLui (rd : BitVec 5) (imm20 : BitVec 20) : BitVec 32 :=
  imm20 ++ rd ++ 0b0110111#7

def encAuipc (rd : BitVec 5) (imm20 : BitVec 20) : BitVec 32 :=
  imm20 ++ rd ++ 0b0010111#7

def encJal (rd : BitVec 5) (offset : BitVec 21) : BitVec 32 :=
  let b20    := offset.extractLsb' 20 1
  let b10_1  := offset.extractLsb' 1 10
  let b11    := offset.extractLsb' 11 1
  let b19_12 := offset.extractLsb' 12 8
  b20 ++ b10_1 ++ b11 ++ b19_12 ++ rd ++ 0b1101111#7

/-- `JAL x0, -4` (tight 1-instruction loop back to previous word). -/
def encJalBack4 : BitVec 32 := 0xFFDFF06F#32

def encJalr (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0b000#3 ++ rd ++ 0b1100111#7

private def encBranch (funct3 : BitVec 3) (rs1 rs2 : BitVec 5) (offset : BitVec 13) : BitVec 32 :=
  let b12   := offset.extractLsb' 12 1
  let b10_5 := offset.extractLsb' 5 6
  let b4_1  := offset.extractLsb' 1 4
  let b11   := offset.extractLsb' 11 1
  b12 ++ b10_5 ++ rs2 ++ rs1 ++ funct3 ++ b4_1 ++ b11 ++ 0b1100011#7

def encBeq  (rs1 rs2 : BitVec 5) (offset : BitVec 13) : BitVec 32 := encBranch 0b000#3 rs1 rs2 offset
def encBne  (rs1 rs2 : BitVec 5) (offset : BitVec 13) : BitVec 32 := encBranch 0b001#3 rs1 rs2 offset
def encBlt  (rs1 rs2 : BitVec 5) (offset : BitVec 13) : BitVec 32 := encBranch 0b100#3 rs1 rs2 offset
def encBge  (rs1 rs2 : BitVec 5) (offset : BitVec 13) : BitVec 32 := encBranch 0b101#3 rs1 rs2 offset
def encBltu (rs1 rs2 : BitVec 5) (offset : BitVec 13) : BitVec 32 := encBranch 0b110#3 rs1 rs2 offset
def encBgeu (rs1 rs2 : BitVec 5) (offset : BitVec 13) : BitVec 32 := encBranch 0b111#3 rs1 rs2 offset

private def encLoad (funct3 : BitVec 3) (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ funct3 ++ rd ++ 0b0000011#7

def encLb  (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encLoad 0b000#3 rd rs1 imm12
def encLh  (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encLoad 0b001#3 rd rs1 imm12
def encLw  (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encLoad 0b010#3 rd rs1 imm12
def encLd  (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encLoad 0b011#3 rd rs1 imm12
def encLbu (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encLoad 0b100#3 rd rs1 imm12
def encLhu (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encLoad 0b101#3 rd rs1 imm12
def encLwu (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encLoad 0b110#3 rd rs1 imm12

private def encStore (funct3 : BitVec 3) (rs1 rs2 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  let hi : BitVec 7 := imm12.extractLsb' 5 7
  let lo : BitVec 5 := imm12.extractLsb' 0 5
  hi ++ rs2 ++ rs1 ++ funct3 ++ lo ++ 0b0100011#7

def encSb (rs1 rs2 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encStore 0b000#3 rs1 rs2 imm12
def encSh (rs1 rs2 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encStore 0b001#3 rs1 rs2 imm12
def encSw (rs1 rs2 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encStore 0b010#3 rs1 rs2 imm12
def encSd (rs1 rs2 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 := encStore 0b011#3 rs1 rs2 imm12

def encAddi (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0010011#7

def encSlti (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0b010#3 ++ rd ++ 0b0010011#7

def encSltiu (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0b011#3 ++ rd ++ 0b0010011#7

def encXori (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0b100#3 ++ rd ++ 0b0010011#7

def encOri (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0b110#3 ++ rd ++ 0b0010011#7

def encAndi (rd rs1 : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  imm12 ++ rs1 ++ 0b111#3 ++ rd ++ 0b0010011#7

def encSlli (rd rs1 : BitVec 5) (shamt : BitVec 6) : BitVec 32 :=
  0b000000#6 ++ shamt ++ rs1 ++ 0b001#3 ++ rd ++ 0b0010011#7

def encSrli (rd rs1 : BitVec 5) (shamt : BitVec 6) : BitVec 32 :=
  0b000000#6 ++ shamt ++ rs1 ++ 0b101#3 ++ rd ++ 0b0010011#7

def encSrai (rd rs1 : BitVec 5) (shamt : BitVec 6) : BitVec 32 :=
  0b010000#6 ++ shamt ++ rs1 ++ 0b101#3 ++ rd ++ 0b0010011#7

private def encOp (funct7 : BitVec 7) (funct3 : BitVec 3) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  funct7 ++ rs2 ++ rs1 ++ funct3 ++ rd ++ 0b0110011#7

def encAdd  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0000000#7 0b000#3 rd rs1 rs2
def encSub  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0100000#7 0b000#3 rd rs1 rs2
def encSll  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0000000#7 0b001#3 rd rs1 rs2
def encSlt  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0000000#7 0b010#3 rd rs1 rs2
def encSltu (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0000000#7 0b011#3 rd rs1 rs2
def encXor  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0000000#7 0b100#3 rd rs1 rs2
def encSrl  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0000000#7 0b101#3 rd rs1 rs2
def encSra  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0100000#7 0b101#3 rd rs1 rs2
def encOr   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0000000#7 0b110#3 rd rs1 rs2
def encAnd  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOp 0b0000000#7 0b111#3 rd rs1 rs2

def encCsrrw (rd rs1 : BitVec 5) (csr : BitVec 12) : BitVec 32 :=
  csr ++ rs1 ++ 0b001#3 ++ rd ++ 0b1110011#7

def encCsrrs (rd rs1 : BitVec 5) (csr : BitVec 12) : BitVec 32 :=
  csr ++ rs1 ++ 0b010#3 ++ rd ++ 0b1110011#7

def encCsrrc (rd rs1 : BitVec 5) (csr : BitVec 12) : BitVec 32 :=
  csr ++ rs1 ++ 0b011#3 ++ rd ++ 0b1110011#7

def encCsrrwi (rd : BitVec 5) (zimm : BitVec 5) (csr : BitVec 12) : BitVec 32 :=
  csr ++ zimm ++ 0b101#3 ++ rd ++ 0b1110011#7

def encCsrrsi (rd : BitVec 5) (zimm : BitVec 5) (csr : BitVec 12) : BitVec 32 :=
  csr ++ zimm ++ 0b110#3 ++ rd ++ 0b1110011#7

def encCsrrci (rd : BitVec 5) (zimm : BitVec 5) (csr : BitVec 12) : BitVec 32 :=
  csr ++ zimm ++ 0b111#3 ++ rd ++ 0b1110011#7

/-- `ECALL` (Environment Call, RISC-V System Instruction). -/
def encEcall : BitVec 32 := 0x00000073#32

/-- `ebreak` -/
def encEbreak : BitVec 32 := 0x00100073#32

/-- `WFI` (Wait For Interrupt, RISC-V Privileged System Instruction). -/
def encWfi : BitVec 32 := 0x10500073#32

/-- `MRET` (Machine-Mode Exception Return, RISC-V Privileged System Instruction). -/
def encMret : BitVec 32 := 0x30200073#32

/-! ### Decoded RV64I + Zicsr Instruction AST & Exact 32-Bit Decoder -/

inductive Instr where
  | lui    (rd : BitVec 5) (imm20 : BitVec 20)
  | auipc  (rd : BitVec 5) (imm20 : BitVec 20)
  | jal    (rd : BitVec 5) (offset : BitVec 21)
  | jalr   (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | beq    (rs1 rs2 : BitVec 5) (offset : BitVec 13)
  | bne    (rs1 rs2 : BitVec 5) (offset : BitVec 13)
  | blt    (rs1 rs2 : BitVec 5) (offset : BitVec 13)
  | bge    (rs1 rs2 : BitVec 5) (offset : BitVec 13)
  | bltu   (rs1 rs2 : BitVec 5) (offset : BitVec 13)
  | bgeu   (rs1 rs2 : BitVec 5) (offset : BitVec 13)
  | lb     (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | lh     (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | lw     (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | ld     (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | lbu    (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | lhu    (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | lwu    (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | sb     (rs1 rs2 : BitVec 5) (imm12 : BitVec 12)
  | sh     (rs1 rs2 : BitVec 5) (imm12 : BitVec 12)
  | sw     (rs1 rs2 : BitVec 5) (imm12 : BitVec 12)
  | sd     (rs1 rs2 : BitVec 5) (imm12 : BitVec 12)
  | addi   (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | slti   (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | sltiu  (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | xori   (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | ori    (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | andi   (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | slli   (rd rs1 : BitVec 5) (shamt : BitVec 6)
  | srli   (rd rs1 : BitVec 5) (shamt : BitVec 6)
  | srai   (rd rs1 : BitVec 5) (shamt : BitVec 6)
  | add    (rd rs1 rs2 : BitVec 5)
  | sub    (rd rs1 rs2 : BitVec 5)
  | sll    (rd rs1 rs2 : BitVec 5)
  | slt    (rd rs1 rs2 : BitVec 5)
  | sltu   (rd rs1 rs2 : BitVec 5)
  | xor    (rd rs1 rs2 : BitVec 5)
  | srl    (rd rs1 rs2 : BitVec 5)
  | sra    (rd rs1 rs2 : BitVec 5)
  | or     (rd rs1 rs2 : BitVec 5)
  | and    (rd rs1 rs2 : BitVec 5)
  | csrrw  (rd rs1 : BitVec 5) (csr : BitVec 12)
  | csrrs  (rd rs1 : BitVec 5) (csr : BitVec 12)
  | csrrc  (rd rs1 : BitVec 5) (csr : BitVec 12)
  | csrrwi (rd zimm : BitVec 5) (csr : BitVec 12)
  | csrrsi (rd zimm : BitVec 5) (csr : BitVec 12)
  | csrrci (rd zimm : BitVec 5) (csr : BitVec 12)
  | ecall
  | ebreak
  | wfi
  | mret
  | illegal (word : BitVec 32)
  deriving DecidableEq, Repr

/-- Exact 32-bit RV64I (without `fence` and the `*w` instructions) + Zicsr + Privileged System instruction decoder. -/
def decode (w : BitVec 32) : Instr :=
  let opcode := w.extractLsb' 0 7
  let rd     := w.extractLsb' 7 5
  let funct3 := w.extractLsb' 12 3
  let rs1    := w.extractLsb' 15 5
  let rs2    := w.extractLsb' 20 5
  let funct7 := w.extractLsb' 25 7
  if w == encWfi then
    .wfi
  else if w == encMret then
    .mret
  else if w == encEcall then
    .ecall
  else if opcode == 0b0110111#7 then
    .lui rd (w.extractLsb' 12 20)
  else if opcode == 0b0010111#7 then
    .auipc rd (w.extractLsb' 12 20)
  else if opcode == 0b1101111#7 then
    let b20    := w.extractLsb' 31 1
    let b10_1  := w.extractLsb' 21 10
    let b11    := w.extractLsb' 20 1
    let b19_12 := w.extractLsb' 12 8
    let off : BitVec 21 := b20 ++ b19_12 ++ b11 ++ b10_1 ++ 0#1
    .jal rd off
  else if opcode == 0b1100111#7 && funct3 == 0b000#3 then
    .jalr rd rs1 (w.extractLsb' 20 12)
  else if opcode == 0b1100011#7 then
    let b12   := w.extractLsb' 31 1
    let b11   := w.extractLsb' 7 1
    let b10_5 := w.extractLsb' 25 6
    let b4_1  := w.extractLsb' 8 4
    let off : BitVec 13 := b12 ++ b11 ++ b10_5 ++ b4_1 ++ 0#1
    if funct3 == 0b000#3 then .beq rs1 rs2 off
    else if funct3 == 0b001#3 then .bne rs1 rs2 off
    else if funct3 == 0b100#3 then .blt rs1 rs2 off
    else if funct3 == 0b101#3 then .bge rs1 rs2 off
    else if funct3 == 0b110#3 then .bltu rs1 rs2 off
    else if funct3 == 0b111#3 then .bgeu rs1 rs2 off
    else .illegal w
  else if opcode == 0b0000011#7 then
    let imm12 := w.extractLsb' 20 12
    if funct3 == 0b000#3 then .lb rd rs1 imm12
    else if funct3 == 0b001#3 then .lh rd rs1 imm12
    else if funct3 == 0b010#3 then .lw rd rs1 imm12
    else if funct3 == 0b011#3 then .ld rd rs1 imm12
    else if funct3 == 0b100#3 then .lbu rd rs1 imm12
    else if funct3 == 0b101#3 then .lhu rd rs1 imm12
    else if funct3 == 0b110#3 then .lwu rd rs1 imm12
    else .illegal w
  else if opcode == 0b0100011#7 then
    let imm12 : BitVec 12 := w.extractLsb' 25 7 ++ w.extractLsb' 7 5
    if funct3 == 0b000#3 then .sb rs1 rs2 imm12
    else if funct3 == 0b001#3 then .sh rs1 rs2 imm12
    else if funct3 == 0b010#3 then .sw rs1 rs2 imm12
    else if funct3 == 0b011#3 then .sd rs1 rs2 imm12
    else .illegal w
  else if opcode == 0b0010011#7 then
    let imm12 := w.extractLsb' 20 12
    let shHi  := w.extractLsb' 26 6
    let shamt := w.extractLsb' 20 6
    if funct3 == 0b000#3 then .addi rd rs1 imm12
    else if funct3 == 0b010#3 then .slti rd rs1 imm12
    else if funct3 == 0b011#3 then .sltiu rd rs1 imm12
    else if funct3 == 0b100#3 then .xori rd rs1 imm12
    else if funct3 == 0b110#3 then .ori rd rs1 imm12
    else if funct3 == 0b111#3 then .andi rd rs1 imm12
    else if funct3 == 0b001#3 && shHi == 0#6 then .slli rd rs1 shamt
    else if funct3 == 0b101#3 && shHi == 0#6 then .srli rd rs1 shamt
    else if funct3 == 0b101#3 && shHi == 0b010000#6 then .srai rd rs1 shamt
    else .illegal w
  else if opcode == 0b0110011#7 then
    if funct7 == 0b0000000#7 then
      if funct3 == 0b000#3 then .add rd rs1 rs2
      else if funct3 == 0b001#3 then .sll rd rs1 rs2
      else if funct3 == 0b010#3 then .slt rd rs1 rs2
      else if funct3 == 0b011#3 then .sltu rd rs1 rs2
      else if funct3 == 0b100#3 then .xor rd rs1 rs2
      else if funct3 == 0b101#3 then .srl rd rs1 rs2
      else if funct3 == 0b110#3 then .or rd rs1 rs2
      else if funct3 == 0b111#3 then .and rd rs1 rs2
      else .illegal w
    else if funct7 == 0b0100000#7 then
      if funct3 == 0b000#3 then .sub rd rs1 rs2
      else if funct3 == 0b101#3 then .sra rd rs1 rs2
      else .illegal w
    else .illegal w
  else if opcode == 0b1110011#7 then
    let csr := w.extractLsb' 20 12
    if funct3 == 0b001#3 then .csrrw rd rs1 csr
    else if funct3 == 0b010#3 then .csrrs rd rs1 csr
    else if funct3 == 0b011#3 then .csrrc rd rs1 csr
    else if funct3 == 0b101#3 then .csrrwi rd rs1 csr
    else if funct3 == 0b110#3 then .csrrsi rd rs1 csr
    else if funct3 == 0b111#3 then .csrrci rd rs1 csr
    else if w == encEbreak then .ebreak
    else .illegal w
  else
    .illegal w

/-! ### Phase-1 M-Mode Boot Verification Model (Preserved Unchanged for Backward Compatibility) -/

/-- Architectural machine state for Phase-1 RV64I M-mode boot verification. -/
structure MachineState where
  pc       : BitVec 64 := RESET_PC
  regs     : BitVec 5 → BitVec 64 := fun _ => 0#64
  pmpcfg0  : BitVec 64 := 0#64
  pmpaddr0 : BitVec 64 := 0#64
  mstatus  : BitVec 64 := 0x0000000A00001800#64 -- MPP=M (11), UXL/SXL=64
  satp     : BitVec 64 := 0#64                   -- Bare mode at reset
  mcycle   : Nat := 0
  uartTx   : List (BitVec 8) := []
  halted   : Bool := false
  trapped  : Bool := false

def readReg (st : MachineState) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else st.regs r

def writeReg (st : MachineState) (r : BitVec 5) (v : BitVec 64) : MachineState :=
  if r == 0#5 then st
  else { st with regs := fun k => if k == r then v else st.regs k }

def readCsr (st : MachineState) (csr : BitVec 12) : BitVec 64 :=
  if csr == CSR_PMPCFG0 then st.pmpcfg0
  else if csr == CSR_PMPADDR0 then st.pmpaddr0
  else if csr == CSR_MSTATUS then st.mstatus
  else if csr == CSR_SATP then st.satp
  else if csr == CSR_MCYCLE then BitVec.ofNat 64 st.mcycle
  else 0#64

def writeCsr (st : MachineState) (csr : BitVec 12) (v : BitVec 64) : MachineState :=
  if csr == CSR_PMPCFG0 then { st with pmpcfg0 := v }
  else if csr == CSR_PMPADDR0 then { st with pmpaddr0 := v &&& 0x003FFFFFFFFFFFFF#64 }
  else if csr == CSR_MSTATUS then { st with mstatus := v }
  else if csr == CSR_SATP then { st with satp := v }
  else st

/-- Fetch a 32-bit instruction word from a ROM anchored at `RESET_PC`. -/
def fetchWord (rom : List (BitVec 32)) (pc : BitVec 64) : Option (BitVec 32) :=
  if pc < RESET_PC then none
  else
    let delta := (pc - RESET_PC).toNat
    if delta % 4 != 0 then none
    else rom[delta / 4]?

/-- Single-step small-step operational semantics of Phase-1 RV64I boot execution. -/
def step (rom : List (BitVec 32)) (st : MachineState) : MachineState :=
  if st.halted || st.trapped then st
  else
    match fetchWord rom st.pc with
    | none => { st with trapped := true }
    | some word =>
      let st1 := { st with mcycle := st.mcycle + 1 }
      match decode word with
      | .lui rd imm20 =>
        let val : BitVec 64 := (imm20 ++ 0#12).signExtend 64
        { writeReg st1 rd val with pc := st.pc + 4#64 }
      | .addi rd rs1 imm12 =>
        let val := readReg st1 rs1 + imm12.signExtend 64
        { writeReg st1 rd val with pc := st.pc + 4#64 }
      | .ori rd rs1 imm12 =>
        let val := readReg st1 rs1 ||| imm12.signExtend 64
        { writeReg st1 rd val with pc := st.pc + 4#64 }
      | .srli rd rs1 shamt =>
        let val := readReg st1 rs1 >>> shamt.toNat
        { writeReg st1 rd val with pc := st.pc + 4#64 }
      | .sb rs1 rs2 imm12 =>
        let addr := readReg st1 rs1 + imm12.signExtend 64
        let byte : BitVec 8 := (readReg st1 rs2).extractLsb' 0 8
        let tx := if addr == UART0_BASE then st1.uartTx ++ [byte] else st1.uartTx
        { st1 with uartTx := tx, pc := st.pc + 4#64 }
      | .csrrw rd rs1 csr =>
        let old := readCsr st1 csr
        let nw  := readReg st1 rs1
        let st2 := writeCsr (writeReg st1 rd old) csr nw
        { st2 with pc := st.pc + 4#64 }
      | .csrrwi rd zimm csr =>
        let old := readCsr st1 csr
        let nw  := zimm.zeroExtend 64
        let st2 := writeCsr (writeReg st1 rd old) csr nw
        { st2 with pc := st.pc + 4#64 }
      | .wfi =>
        { st1 with halted := true, pc := st.pc + 4#64 }
      | .jal rd off =>
        let st2 := writeReg st1 rd (st.pc + 4#64)
        { st2 with pc := st.pc + off.signExtend 64 }
      | _ =>
        { st1 with trapped := true }

/-- Bounded deterministic execution of `n` clock cycles (Phase-1 model). -/
def run (rom : List (BitVec 32)) : Nat → MachineState → MachineState
  | 0, st => st
  | n + 1, st => run rom n (step rom st)

/-! ### Stage-1 Hardware-Enforced 4-Entry Locked PMP & M/U Isolation Machine Model -/

/-- CSRs that only CSR instructions use, except `sepc`, to which `sret` returns, and the offsets of the two counters. -/
structure Stage3Aux where
  mscratch   : BitVec 64 := 0#64
  menvcfg    : BitVec 64 := 0#64
  senvcfg    : BitVec 64 := 0#64
  stvec      : BitVec 64 := 0#64
  sscratch   : BitVec 64 := 0#64
  sepc       : BitVec 64 := 0#64
  scause     : BitVec 64 := 0#64
  stval      : BitVec 64 := 0#64
  cycleOff   : BitVec 64 := 0#64
  instretOff : BitVec 64 := 0#64
  deriving DecidableEq, Repr

/-- Full Stage-1 RV64I architectural state with unified byte-addressable DRAM,
    4-entry hardware-locked PMP (`pmpcfg0`, `pmpaddr0..3`), privilege modes (`M`/`S`/`U`),
    and real `mtvec`/`mepc`/`mcause`/`mtval` trap vectoring. -/
structure SecureState where
  pc       : BitVec 64 := RESET_PC
  regs     : BitVec 5 → BitVec 64 := fun _ => 0#64
  mem      : BitVec 64 → BitVec 8 := fun _ => 0#8
  pmpcfg0  : BitVec 64 := 0#64
  pmpaddr0 : BitVec 64 := 0#64
  pmpaddr1 : BitVec 64 := 0#64
  pmpaddr2 : BitVec 64 := 0#64
  pmpaddr3 : BitVec 64 := 0#64
  mstatus  : BitVec 64 := 0x0000000A00001800#64 -- MPP=M (11), UXL/SXL=64
  mtvec    : BitVec 64 := 0#64
  mepc     : BitVec 64 := 0#64
  mcause   : BitVec 64 := 0#64
  mtval    : BitVec 64 := 0#64
  satp     : BitVec 64 := 0#64
  mcycle   : Nat := 0
  privMode : BitVec 2 := PRIV_M
  uartTx   : List (BitVec 8) := []
  halted   : Bool := false
  trapped  : Bool := false
  aux      : Stage3Aux := {}

/-- No further step changes the machine. Only `wfi` stops it; `trapped` is a record, not a stop. -/
def SecureState.stopped (st : SecureState) : Bool := st.halted

/-- Stage-1 hardware PMP policy active predicate. -/
def stage1PmpActive (st : SecureState) : Prop :=
  st.pmpcfg0  = STAGE1_PMPCFG0 ∧
  st.pmpaddr0 = STAGE1_PMPADDR0 ∧
  st.pmpaddr1 = STAGE1_PMPADDR1 ∧
  st.pmpaddr2 = STAGE1_PMPADDR2 ∧
  st.pmpaddr3 = STAGE1_PMPADDR3

def readRegSecure (st : SecureState) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else st.regs r

def writeRegSecure (st : SecureState) (r : BitVec 5) (v : BitVec 64) : SecureState :=
  if r == 0#5 then st
  else { st with regs := fun k => if k == r then v else st.regs k }

/-- Returns true iff all 32 architectural GPRs are scrubbed to zero. -/
def allRegsZero (st : SecureState) : Bool :=
  (List.range 32).all fun i => readRegSecure st (BitVec.ofNat 5 i) == 0#64

/-- Extract PMP configuration byte `idx` (`0..3`) from `pmpcfg0`. -/
def pmpCfgByte (pmpcfg0 : BitVec 64) (idx : Fin 4) : BitVec 8 :=
  match idx with
  | ⟨0, _⟩ => pmpcfg0.extractLsb' 0 8
  | ⟨1, _⟩ => pmpcfg0.extractLsb' 8 8
  | ⟨2, _⟩ => pmpcfg0.extractLsb' 16 8
  | ⟨3, _⟩ => pmpcfg0.extractLsb' 24 8

/-- Returns true iff PMP entry `idx` has its hardware Lock bit (`L`, bit 7) set. -/
def pmpEntryLocked (pmpcfg0 : BitVec 64) (idx : Fin 4) : Bool :=
  (pmpCfgByte pmpcfg0 idx &&& PMP_L) != 0#8

/-- The configuration byte is a locked top-of-range entry (`L = 1`, `A = TOR`). -/
def pmpTorLocked (cfg : BitVec 8) : Bool :=
  (cfg &&& 0x98#8) == 0x88#8

/-- Writes to `pmpaddr_idx` are ignored: entry `idx` is locked, or entry `idx + 1` is a locked TOR
    entry, which uses `pmpaddr_idx` as its lower bound (Privileged Spec §3.7.1). -/
def pmpAddrLocked (pmpcfg0 : BitVec 64) (idx : Fin 4) : Bool :=
  pmpEntryLocked pmpcfg0 idx || pmpTorLocked (pmpcfg0.extractLsb' (8 * (idx.val + 1)) 8)

theorem pmpAddrLocked_of_locked {pmpcfg0 : BitVec 64} {idx : Fin 4}
    (h : pmpEntryLocked pmpcfg0 idx = true) : pmpAddrLocked pmpcfg0 idx = true := by
  rw [pmpAddrLocked, h, Bool.true_or]

/-- Read `pmpaddr_idx` (`idx ∈ 0..3`) from `SecureState`. -/
def pmpAddrAt (st : SecureState) (idx : Fin 4) : BitVec 64 :=
  match idx with
  | ⟨0, _⟩ => st.pmpaddr0
  | ⟨1, _⟩ => st.pmpaddr1
  | ⟨2, _⟩ => st.pmpaddr2
  | ⟨3, _⟩ => st.pmpaddr3

/-- The value that a `pmpcfg` byte takes when `b` is written to it: bits 5 and 6 read as zero, and the
    reserved combination `R = 0, W = 1` becomes an entry without permissions. -/
def legalPmpCfg (b : BitVec 8) : BitVec 8 :=
  if (b &&& 3#8) == 2#8 then b &&& 0x98#8 else b &&& 0x9F#8

/-- Per-byte hardware lock enforcement for `pmpcfg0`: if bit 7 (`L`) is already set,
    ignore the write and preserve `oldByte` until hardware reset. -/
def mergePmpCfgByte (oldByte newByte : BitVec 8) : BitVec 8 :=
  if (oldByte &&& PMP_L) != 0#8 then oldByte else legalPmpCfg newByte

/-- Hardware-locked write to `pmpcfg0` (enforces `L=1` immutability byte-by-byte). -/
def writePmpCfg0Locked (oldCfg newCfg : BitVec 64) : BitVec 64 :=
  let b0 := mergePmpCfgByte (oldCfg.extractLsb' 0 8)  (newCfg.extractLsb' 0 8)
  let b1 := mergePmpCfgByte (oldCfg.extractLsb' 8 8)  (newCfg.extractLsb' 8 8)
  let b2 := mergePmpCfgByte (oldCfg.extractLsb' 16 8) (newCfg.extractLsb' 16 8)
  let b3 := mergePmpCfgByte (oldCfg.extractLsb' 24 8) (newCfg.extractLsb' 24 8)
  let b4 := mergePmpCfgByte (oldCfg.extractLsb' 32 8) (newCfg.extractLsb' 32 8)
  let b5 := mergePmpCfgByte (oldCfg.extractLsb' 40 8) (newCfg.extractLsb' 40 8)
  let b6 := mergePmpCfgByte (oldCfg.extractLsb' 48 8) (newCfg.extractLsb' 48 8)
  let b7 := mergePmpCfgByte (oldCfg.extractLsb' 56 8) (newCfg.extractLsb' 56 8)
  b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

/-- Minimum privilege level encoded in RISC-V CSR address bits `[9:8]`. -/
def csrMinPriv (csr : BitVec 12) : BitVec 2 :=
  csr.extractLsb' 8 2

/-- Returns true iff RISC-V CSR address bits `[11:10] == 11` (read-only CSR). -/
def csrReadOnly (csr : BitVec 12) : Bool :=
  csr.extractLsb' 10 2 == 3#2

/-- The CSRs of the machine: M-mode, S-mode with Sv39, 16 PMP entries of which the upper ones read 0, and
    the `mhpm` registers. There are no user-level CSRs (no F, no V, and no Zicntr and Zihpm, which would
    give U-mode a clock). An access to any other CSR is an illegal instruction. The simulator of the
    official Sail model has the same 108 CSRs in the configuration of `scripts/lockstep/sail.py`. -/
def csrExists (csr : BitVec 12) : Bool :=
  (0x300#12 <= csr && csr <= 0x306#12) || (0x340#12 <= csr && csr <= 0x344#12) ||
  (0x3B0#12 <= csr && csr <= 0x3BF#12) || csr == 0x3A0#12 || csr == 0x3A2#12 || csr == 0x180#12 ||
  csr == 0x100#12 || (0x104#12 <= csr && csr <= 0x106#12) || csr == 0x10A#12 ||
  (0x140#12 <= csr && csr <= 0x144#12) || csr == 0x30A#12 ||
  csr == 0xB00#12 || (0xB02#12 <= csr && csr <= 0xB1F#12) ||
  csr == 0x320#12 || (0x323#12 <= csr && csr <= 0x33F#12) || (0xF11#12 <= csr && csr <= 0xF15#12)

/-! ### Legal values of CSRs, and `mstatus` in traps and returns

A write to a WARL field stores a legal value. The specification lets the implementation choose which one;
the choices here are those of the official Sail model. -/

/-- The bits of `mstatus` that can be written: SIE, MIE, SPIE, MPIE, SPP, MPP, MPRV, SUM, MXR, TVM, TW and
    TSR. The others belong to F, V and big-endian modes or are constant. -/
def MSTATUS_FIELDS : BitVec 64 := 0x7E19AA#64

/-- `mstatus` after a write of `v`. `MPP = 2` is not a mode and becomes U-mode. -/
def legalMstatus (old v : BitVec 64) : BitVec 64 :=
  let m := (old &&& ~~~MSTATUS_FIELDS) ||| (v &&& MSTATUS_FIELDS)
  if m.extractLsb' 11 2 == 2#2 then m &&& ~~~0x1800#64 else m

/-- `mtvec` or `stvec` after a write of `v`. The modes 2 and 3 are reserved and leave the mode as it is. -/
def legalTvec (old v : BitVec 64) : BitVec 64 :=
  if v.getLsbD 1 then (v &&& ~~~3#64) ||| (old &&& 3#64) else v

/-- `mepc` or `sepc` after a write of `v`: without the C extension instructions start at multiples of 4. -/
def legalEpc (v : BitVec 64) : BitVec 64 := v &&& ~~~3#64

/-- `satp` after a write of `v`. A write with a mode other than Bare (0) and Sv39 (8) has no effect. -/
def legalSatp (old v : BitVec 64) : BitVec 64 :=
  if v.extractLsb' 60 4 == 0#4 || v.extractLsb' 60 4 == 8#4 then v else old

/-- `mstatus` after a trap from `priv` to M-mode: `MPP = priv`, `MPIE = MIE`, `MIE = 0`. -/
def mstatusTrap (m : BitVec 64) (priv : BitVec 2) : BitVec 64 :=
  (m &&& ~~~0x1888#64) ||| (priv.zeroExtend 64 <<< 11) ||| ((m &&& 8#64) <<< 4)

/-- `mstatus` after `mret`: `MIE = MPIE`, `MPIE = 1`, `MPP = U`, and `MPRV = 0` if the new mode is below M. -/
def mstatusMret (m : BitVec 64) : BitVec 64 :=
  let r := (m &&& ~~~0x1888#64) ||| 0x80#64 ||| ((m &&& 0x80#64) >>> 4)
  if m.extractLsb' 11 2 == 3#2 then r else r &&& ~~~0x20000#64

/-- The privilege that loads and stores are translated and checked with. In M-mode with `MPRV = 1` it is the
    mode in `MPP`. Below M-mode `MPRV` is always 0 in a machine that started at reset. -/
def effectivePriv (priv : BitVec 2) (mstatus : BitVec 64) : BitVec 2 :=
  if priv == PRIV_M && mstatus.getLsbD 17 then mstatus.extractLsb' 11 2 else priv

/-- The least privilege that may access `csr`. With `TVM = 1` S-mode may not access `satp`. -/
def csrPriv (mstatus : BitVec 64) (csr : BitVec 12) : BitVec 2 :=
  if csr == CSR_SATP && mstatus.getLsbD 20 then PRIV_M else csrMinPriv csr

/-- `wfi` is an illegal instruction in U-mode, and in S-mode with `TW = 1`. -/
def wfiIllegal (priv : BitVec 2) (mstatus : BitVec 64) : Bool :=
  priv == PRIV_U || (priv == PRIV_S && mstatus.getLsbD 21)

/-- `sfence.vma` is an illegal instruction in U-mode, and in S-mode with `TVM = 1`. -/
def sfenceIllegal (priv : BitVec 2) (mstatus : BitVec 64) : Bool :=
  priv == PRIV_U || (priv == PRIV_S && mstatus.getLsbD 20)

/-- `sret` is an illegal instruction in U-mode, and in S-mode with `TSR = 1`. -/
def sretIllegal (priv : BitVec 2) (mstatus : BitVec 64) : Bool :=
  priv == PRIV_U || (priv == PRIV_S && mstatus.getLsbD 22)

theorem effectivePriv_of_ne_m {priv : BitVec 2} (h : priv ≠ PRIV_M) (ms : BitVec 64) :
    effectivePriv priv ms = priv := by
  rw [effectivePriv, beq_false_of_ne h]; rfl

theorem effectivePriv_of_mprv {ms : BitVec 64} (h : ms.getLsbD 17 = false) (priv : BitVec 2) :
    effectivePriv priv ms = priv := by
  rw [effectivePriv, h, Bool.and_false]; rfl

/-- Without the C extension a jump or a taken branch to an address that is not a multiple of 4 raises
    instruction-address-misaligned, and `mepc` holds the address of the jump. -/
def jumpMisaligned (target : BitVec 64) : Bool := (target &&& 3#64) != 0#64

def CSR_SSTATUS  : BitVec 12 := 0x100#12
def CSR_STVEC    : BitVec 12 := 0x105#12
def CSR_SENVCFG  : BitVec 12 := 0x10A#12
def CSR_SSCRATCH : BitVec 12 := 0x140#12
def CSR_SEPC     : BitVec 12 := 0x141#12
def CSR_SCAUSE   : BitVec 12 := 0x142#12
def CSR_STVAL    : BitVec 12 := 0x143#12
def CSR_MENVCFG  : BitVec 12 := 0x30A#12
def CSR_MSCRATCH : BitVec 12 := 0x340#12

/-- The bits of `mstatus` that `sstatus` shows: SIE, SPIE, SPP, FS, XS, SUM, MXR and UXL = 2. FS and XS are 0
    in a machine without F and V. -/
def SSTATUS_MASK : BitVec 64 := 0x00000002000DE122#64
/-- The bit of `menvcfg` and `senvcfg` that can be written: `FIOM`. The others belong to absent extensions. -/
def ENVCFG_MASK : BitVec 64 := 1#64

/-- `mstatus` after `sret`: `SIE = SPIE`, `SPIE = 1`, `SPP = U` and `MPRV = 0`. -/
def mstatusSret (m : BitVec 64) : BitVec 64 :=
  (m &&& ~~~0x20122#64) ||| 0x20#64 ||| ((m &&& 0x20#64) >>> 4)

/-- The CSRs of `Stage3Aux`. Every other CSR that has no register of its own reads 0. -/
def readAux (a : Stage3Aux) (csr : BitVec 12) : BitVec 64 :=
  if csr == CSR_MSCRATCH then a.mscratch
  else if csr == CSR_MENVCFG then a.menvcfg
  else if csr == CSR_SENVCFG then a.senvcfg
  else if csr == CSR_STVEC then a.stvec
  else if csr == CSR_SSCRATCH then a.sscratch
  else if csr == CSR_SEPC then a.sepc
  else if csr == CSR_SCAUSE then a.scause
  else if csr == CSR_STVAL then a.stval
  else 0#64

/-- A write to a CSR of `Stage3Aux` or to a counter. A write to any other CSR has no effect.
    `cnt` is the number of steps including this one. The next instruction reads `v` from `minstret`, since the write
    replaces the count of the writing instruction, and `v + 1` from `mcycle`. -/
def writeAux (a : Stage3Aux) (cnt : BitVec 64) (csr : BitVec 12) (v : BitVec 64) : Stage3Aux :=
  if csr == CSR_MSCRATCH then { a with mscratch := v }
  else if csr == CSR_MENVCFG then { a with menvcfg := v &&& ENVCFG_MASK }
  else if csr == CSR_SENVCFG then { a with senvcfg := v &&& ENVCFG_MASK }
  else if csr == CSR_STVEC then { a with stvec := legalTvec a.stvec v }
  else if csr == CSR_SSCRATCH then { a with sscratch := v }
  else if csr == CSR_SEPC then { a with sepc := legalEpc v }
  else if csr == CSR_SCAUSE then { a with scause := v }
  else if csr == CSR_STVAL then { a with stval := v }
  else if csr == CSR_MCYCLE then { a with cycleOff := v - cnt }
  else if csr == CSR_MINSTRET then { a with instretOff := v - cnt - 1#64 }
  else a

def readCsrSecure (st : SecureState) (csr : BitVec 12) : BitVec 64 :=
  if csr == CSR_MSTATUS then st.mstatus
  else if csr == CSR_MISA then MISA_VALUE
  else if csr == CSR_MTVEC then st.mtvec
  else if csr == CSR_MEPC then st.mepc
  else if csr == CSR_MCAUSE then st.mcause
  else if csr == CSR_MTVAL then st.mtval
  else if csr == CSR_PMPCFG0 then st.pmpcfg0
  else if csr == CSR_PMPADDR0 then st.pmpaddr0
  else if csr == CSR_PMPADDR1 then st.pmpaddr1
  else if csr == CSR_PMPADDR2 then st.pmpaddr2
  else if csr == CSR_PMPADDR3 then st.pmpaddr3
  else if csr == CSR_SATP then st.satp
  else if csr == CSR_MCYCLE then BitVec.ofNat 64 st.mcycle + st.aux.cycleOff
  else if csr == CSR_MINSTRET then BitVec.ofNat 64 st.mcycle + st.aux.instretOff
  else if csr == CSR_SSTATUS then st.mstatus &&& SSTATUS_MASK
  else readAux st.aux csr

/-- Write a CSR in `SecureState`, enforcing `L=1` hardware PMP immutability on `pmpcfg0` and `pmpaddr0..3`
    (even when executed in M-mode) and 54-bit WARL masking on `pmpaddr0..3`. -/
def writeCsrSecure (st : SecureState) (csr : BitVec 12) (v : BitVec 64) : SecureState :=
  let mask54 : BitVec 64 := 0x003FFFFFFFFFFFFF#64
  if csr == CSR_MSTATUS then { st with mstatus := legalMstatus st.mstatus v }
  else if csr == CSR_MTVEC then { st with mtvec := legalTvec st.mtvec v }
  else if csr == CSR_MEPC then { st with mepc := legalEpc v }
  else if csr == CSR_MCAUSE then { st with mcause := v }
  else if csr == CSR_MTVAL then { st with mtval := v }
  else if csr == CSR_PMPCFG0 then
    { st with pmpcfg0 := writePmpCfg0Locked st.pmpcfg0 v }
  else if csr == CSR_PMPADDR0 then
    if pmpAddrLocked st.pmpcfg0 ⟨0, by decide⟩ then st
    else { st with pmpaddr0 := v &&& mask54 }
  else if csr == CSR_PMPADDR1 then
    if pmpAddrLocked st.pmpcfg0 ⟨1, by decide⟩ then st
    else { st with pmpaddr1 := v &&& mask54 }
  else if csr == CSR_PMPADDR2 then
    if pmpAddrLocked st.pmpcfg0 ⟨2, by decide⟩ then st
    else { st with pmpaddr2 := v &&& mask54 }
  else if csr == CSR_PMPADDR3 then
    if pmpAddrLocked st.pmpcfg0 ⟨3, by decide⟩ then st
    else { st with pmpaddr3 := v &&& mask54 }
  else if csr == CSR_SATP then { st with satp := legalSatp st.satp v }
  else if csr == CSR_SSTATUS then
    { st with mstatus := legalMstatus st.mstatus ((st.mstatus &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK)) }
  else { st with aux := writeAux st.aux (BitVec.ofNat 64 st.mcycle) csr v }

/-- Exact branchless NAPOT address matching (RISC-V Priv Spec v1.12 §3.7.1).
    When `pmpaddr` has >= 53 trailing 1-bits, it covers the entire 56-bit physical space;
    otherwise `mask = ((pmpaddr ^^^ (pmpaddr + 1)) <<< 2) ||| 3` masks the `2^(ones+3)` region. -/
def napotMatch (pmpaddr paddr : BitVec 64) : Bool :=
  if (pmpaddr &&& 0x001FFFFFFFFFFFFF#64) == 0x001FFFFFFFFFFFFF#64 then
    true
  else
    let mask : BitVec 64 := ((pmpaddr ^^^ (pmpaddr + 1#64)) <<< 2) ||| 3#64
    ((paddr ^^^ (pmpaddr <<< 2)) &&& ~~~mask) == 0#64

/-- Single PMP entry address match (`OFF=0`, `TOR=1`, `NA4=2`, `NAPOT=3`). -/
def pmpEntryMatch (cfg : BitVec 8) (prevAddr pmpaddr paddr : BitVec 64) : Bool :=
  let aMode := (cfg >>> 3) &&& 3#8
  if aMode == 0#8 then false
  else if aMode == 1#8 then
    (prevAddr <<< 2) <= paddr && paddr < (pmpaddr <<< 2)
  else if aMode == 2#8 then
    ((paddr ^^^ (pmpaddr <<< 2)) &&& ~~~3#64) == 0#64
  else
    napotMatch pmpaddr paddr

/-- Permission check for a matched PMP entry:
    M-mode bypasses unlocked entries (`L=0`); locked entries (`L=1`) and S/U-mode require `accessMask`. -/
def pmpCheckCfg (priv : BitVec 2) (cfg accessMask : BitVec 8) : Bool :=
  if priv == PRIV_M && (cfg &&& PMP_L) == 0#8 then true
  else (cfg &&& accessMask) == accessMask

/-- Pure bit-vector 4-entry priority PMP check (lowest-numbered matching entry wins;
    unmatched addresses are allowed in M-mode and denied in S/U-mode). -/
def pmpAllowRaw (priv : BitVec 2) (pmpcfg0 pmpaddr0 pmpaddr1 pmpaddr2 pmpaddr3 paddr : BitVec 64)
    (accessMask : BitVec 8) : Bool :=
  let cfg0 := pmpcfg0.extractLsb' 0 8
  let cfg1 := pmpcfg0.extractLsb' 8 8
  let cfg2 := pmpcfg0.extractLsb' 16 8
  let cfg3 := pmpcfg0.extractLsb' 24 8
  if pmpEntryMatch cfg0 0#64 pmpaddr0 paddr then
    pmpCheckCfg priv cfg0 accessMask
  else if pmpEntryMatch cfg1 pmpaddr0 pmpaddr1 paddr then
    pmpCheckCfg priv cfg1 accessMask
  else if pmpEntryMatch cfg2 pmpaddr1 pmpaddr2 paddr then
    pmpCheckCfg priv cfg2 accessMask
  else if pmpEntryMatch cfg3 pmpaddr2 pmpaddr3 paddr then
    pmpCheckCfg priv cfg3 accessMask
  else
    priv == PRIV_M

def pmpAllow (st : SecureState) (paddr : BitVec 64) (accessMask : BitVec 8) : Bool :=
  pmpAllowRaw st.privMode st.pmpcfg0 st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3 paddr accessMask

/-- Index of the lowest-numbered entry that matches `paddr`, `none` if no entry does. -/
def pmpFirstMatch (pmpcfg0 a0 a1 a2 a3 paddr : BitVec 64) : Option Nat :=
  if pmpEntryMatch (pmpcfg0.extractLsb' 0 8) 0#64 a0 paddr then some 0
  else if pmpEntryMatch (pmpcfg0.extractLsb' 8 8) a0 a1 paddr then some 1
  else if pmpEntryMatch (pmpcfg0.extractLsb' 16 8) a1 a2 paddr then some 2
  else if pmpEntryMatch (pmpcfg0.extractLsb' 24 8) a2 a3 paddr then some 3
  else none

/-- `base` is 8-byte aligned and the two halves of the doubleword there are decided by different
    entries. Then the lowest-numbered entry that matches any byte does not match all of them, and
    the access has to fail whatever the permissions are (Privileged Spec §3.7.1, "Priority and
    Matching Logic"). Entries match whole 4-byte units, so an aligned access of 1, 2 or 4 bytes
    cannot be split. A misaligned access is checked byte by byte, as if it was carried out as
    several smaller accesses, which the specification permits. -/
def pmpSplitsDword (st : SecureState) (base : BitVec 64) : Bool :=
  (base &&& 7#64) == 0#64 &&
  pmpFirstMatch st.pmpcfg0 st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3 base !=
    pmpFirstMatch st.pmpcfg0 st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3 (base + 4#64)

/-- A NAPOT entry covers at least 8 aligned bytes, so it never splits an aligned doubleword; an
    entry that is off matches nothing. -/
theorem pmpEntryMatch_dword (cfg : BitVec 8) (prev cur pa : BitVec 64)
    (hA : (cfg >>> 3) &&& 3#8 = 0#8 ∨ (cfg >>> 3) &&& 3#8 = 3#8) (hAl : pa &&& 7#64 = 0#64) :
    pmpEntryMatch cfg prev cur (pa + 4#64) = pmpEntryMatch cfg prev cur pa := by
  have hNapot : napotMatch cur (pa + 4#64) = napotMatch cur pa := by
    unfold napotMatch; dsimp only
    rw [Bits.napot_dword cur pa hAl]
  unfold pmpEntryMatch; dsimp only
  rcases hA with h | h
  · rw [h]; rfl
  · rw [h]; exact hNapot

/-- Multi-byte PMP check: every byte of a `1/2/4/8`-byte access must satisfy PMP, and an aligned
    8-byte access must not be split between entries. -/
def pmpAllowRange (st : SecureState) (base : BitVec 64) (width : Nat) (accessMask : BitVec 8) : Bool :=
  match width with
  | 0 => true
  | 1 => pmpAllow st base accessMask
  | 2 => pmpAllow st base accessMask && pmpAllow st (base + 1#64) accessMask
  | 4 => pmpAllow st base accessMask && pmpAllow st (base + 1#64) accessMask &&
         pmpAllow st (base + 2#64) accessMask && pmpAllow st (base + 3#64) accessMask
  | 8 => pmpAllow st base accessMask && pmpAllow st (base + 1#64) accessMask &&
         pmpAllow st (base + 2#64) accessMask && pmpAllow st (base + 3#64) accessMask &&
         pmpAllow st (base + 4#64) accessMask && pmpAllow st (base + 5#64) accessMask &&
         pmpAllow st (base + 6#64) accessMask && pmpAllow st (base + 7#64) accessMask &&
         !pmpSplitsDword st base
  | _ => false

/-- Multi-byte DRAM bounds check: EVERY byte of a `1/2/4/8`-byte access lies in 64 KB DRAM. -/
def inDramRange (base : BitVec 64) (width : Nat) : Bool :=
  match width with
  | 0 => true
  | 1 => inDram base
  | 2 => inDram base && inDram (base + 1#64)
  | 4 => inDram base && inDram (base + 1#64) && inDram (base + 2#64) && inDram (base + 3#64)
  | 8 => inDram base && inDram (base + 1#64) && inDram (base + 2#64) && inDram (base + 3#64) &&
         inDram (base + 4#64) && inDram (base + 5#64) && inDram (base + 6#64) && inDram (base + 7#64)
  | _ => false

/-! ### Unified Byte-Addressable Physical Memory Helpers -/

def readU16 (mem : BitVec 64 → BitVec 8) (a : BitVec 64) : BitVec 16 :=
  mem (a + 1#64) ++ mem a

def readU32 (mem : BitVec 64 → BitVec 8) (a : BitVec 64) : BitVec 32 :=
  mem (a + 3#64) ++ mem (a + 2#64) ++ mem (a + 1#64) ++ mem a

def readU64 (mem : BitVec 64 → BitVec 8) (a : BitVec 64) : BitVec 64 :=
  mem (a + 7#64) ++ mem (a + 6#64) ++ mem (a + 5#64) ++ mem (a + 4#64) ++
  mem (a + 3#64) ++ mem (a + 2#64) ++ mem (a + 1#64) ++ mem a

def writeByte (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (v : BitVec 8) : BitVec 64 → BitVec 8 :=
  fun k => if k == a then v else mem k

def writeU16 (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (v : BitVec 16) : BitVec 64 → BitVec 8 :=
  writeByte (writeByte mem a (v.extractLsb' 0 8)) (a + 1#64) (v.extractLsb' 8 8)

def writeU32 (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (v : BitVec 32) : BitVec 64 → BitVec 8 :=
  let m0 := writeByte mem a (v.extractLsb' 0 8)
  let m1 := writeByte m0 (a + 1#64) (v.extractLsb' 8 8)
  let m2 := writeByte m1 (a + 2#64) (v.extractLsb' 16 8)
  writeByte m2 (a + 3#64) (v.extractLsb' 24 8)

def writeU64 (mem : BitVec 64 → BitVec 8) (a : BitVec 64) (v : BitVec 64) : BitVec 64 → BitVec 8 :=
  let m0 := writeByte mem a (v.extractLsb' 0 8)
  let m1 := writeByte m0 (a + 1#64) (v.extractLsb' 8 8)
  let m2 := writeByte m1 (a + 2#64) (v.extractLsb' 16 8)
  let m3 := writeByte m2 (a + 3#64) (v.extractLsb' 24 8)
  let m4 := writeByte m3 (a + 4#64) (v.extractLsb' 32 8)
  let m5 := writeByte m4 (a + 5#64) (v.extractLsb' 40 8)
  let m6 := writeByte m5 (a + 6#64) (v.extractLsb' 48 8)
  writeByte m6 (a + 7#64) (v.extractLsb' 56 8)

/-- Little-endian byte lookup in a 32-bit word list placed at `base`. -/
def loadWordListByte (base : BitVec 64) (words : List (BitVec 32)) (addr : BitVec 64) : Option (BitVec 8) :=
  if addr < base then none
  else
    let delta := (addr - base).toNat
    match words[delta / 4]? with
    | none => none
    | some w => some (w.extractLsb' ((delta % 4) * 8) 8)

/-- Build initial physical DRAM image with M-mode firmware ROM at `0x8000_0000`
    and untrusted U-mode payload at `0x8000_2000`. -/
def initSecureMem (mRom uRom : List (BitVec 32)) : BitVec 64 → BitVec 8 :=
  fun addr =>
    match loadWordListByte MROM_BASE mRom addr with
    | some b => b
    | none =>
      match loadWordListByte UCODE_BASE uRom addr with
      | some b => b
      | none => 0#8

/-- Construct reset-vector `SecureState` loaded with M-mode ROM (`0x8000_0000`) and U-mode ROM (`0x8000_2000`). -/
def mkSecureState (mRom uRom : List (BitVec 32)) : SecureState :=
  { mem := initSecureMem mRom uRom }

/-! ### Stage-1 Trap Vectoring & Small-Step Operational Semantics -/

/-- Synchronous trap: records `mepc = pc`, `mcause = cause` and `mtval = tval`, saves the privilege mode in
    `mstatus.MPP` and `MIE` in `MPIE`, enters M-mode and jumps to `mtvec &&& ~~~3`. A trap with `mtvec = 0`
    also sets `trapped`: the program has not set up a handler. The machine goes on at address 0. -/
def trapSecure (st : SecureState) (cause tval : BitVec 64) : SecureState :=
  let st' :=
    { st with
        mepc     := st.pc
        mcause   := cause
        mtval    := tval
        privMode := PRIV_M
        mstatus  := mstatusTrap st.mstatus st.privMode
        pc       := st.mtvec &&& ~~~3#64 }
  if st.mtvec != 0#64 then st' else { st' with trapped := true }

/-- The machine as loads and stores see it: the privilege is the effective one. -/
def SecureState.dataView (st : SecureState) : SecureState :=
  { st with privMode := effectivePriv st.privMode st.mstatus }

/-- PMP-guarded 1-byte physical load (supports NS16550A UART0 + 64 KB DRAM). -/
def loadByteSecure (st : SecureState) (pa : BitVec 64) : Option (BitVec 8) :=
  if !pmpAllowRange st.dataView pa 1 PMP_R then none
  else if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
    some (if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8)
  else if inDram pa then
    some (st.mem pa)
  else
    none

/-- PMP-guarded 1-byte physical store (supports NS16550A UART0 + 64 KB DRAM). -/
def storeByteSecure (st : SecureState) (pa : BitVec 64) (v : BitVec 8) : Option SecureState :=
  if !pmpAllowRange st.dataView pa 1 PMP_W then none
  else if pa == UART0_BASE then
    some { st with uartTx := st.uartTx ++ [v] }
  else if UART0_BASE < pa && pa < UART0_BASE + 8#64 then
    some st
  else if inDram pa then
    some { st with mem := writeByte st.mem pa v }
  else
    none

/-- `mtval` after an access fault of a load or store of `width` bytes at `va`, whose first byte is at the physical
    address `pa`. `allow` is the decision of PMP for one byte. The value is the address of the first byte that PMP
    refuses. It is `va` for an aligned access, which has one part, and for an access that is not inside DRAM. -/
def accessFaultAddr (allow : BitVec 64 → Bool) (va pa : BitVec 64) (width : Nat) : BitVec 64 :=
  if va &&& BitVec.ofNat 64 (width - 1) == 0#64 || !inDramRange pa width then va
  else va + BitVec.ofNat 64 (((List.range width).find? fun i => !allow (pa + BitVec.ofNat 64 i)).getD 0)

theorem accessFaultAddr_aligned (allow : BitVec 64 → Bool) (va pa : BitVec 64) (width : Nat)
    (h : va &&& BitVec.ofNat 64 (width - 1) = 0#64) : accessFaultAddr allow va pa width = va := by
  simp only [accessFaultAddr, h, beq_self_eq_true, Bool.true_or, ↓reduceIte]

theorem accessFaultAddr_first (allow : BitVec 64 → Bool) (va pa : BitVec 64) (width : Nat)
    (h : allow pa = false) : accessFaultAddr allow va pa width = va := by
  unfold accessFaultAddr
  split
  · rfl
  · cases width with
    | zero => simp
    | succ n => simp [List.range_succ_eq_map, h]

/-- A step that ends in a trap does not count in `minstret`. -/
def noRetire (st : SecureState) : SecureState :=
  { st with aux := { st.aux with instretOff := st.aux.instretOff - 1#64 } }

/-- Execute one hardware cycle of the full Stage-1 RV64I machine (`SecureState`). A step that ends in a
    fetch access fault does not advance `mcycle`; every other step of a running machine does. -/
def stepSecure (st : SecureState) : SecureState :=
  if st.stopped then st
  else if !(pmpAllowRange st st.pc 4 PMP_X && inDramRange st.pc 4) then
    trapSecure st CAUSE_FETCH_FAULT st.pc
  else
    let word := readU32 st.mem st.pc
    let st1  := { st with mcycle := st.mcycle + 1 }
    let nextPc := st.pc + 4#64
    match decode word with
    | .lui rd imm20 =>
      let val : BitVec 64 := (imm20 ++ 0#12).signExtend 64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .auipc rd imm20 =>
      let val : BitVec 64 := st.pc + (imm20 ++ 0#12).signExtend 64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .jal rd off =>
      let target := st.pc + off.signExtend 64
      if jumpMisaligned target then trapSecure (noRetire st1) CAUSE_FETCH_MISALIGNED target
      else { writeRegSecure st1 rd nextPc with pc := target }
    | .jalr rd rs1 imm12 =>
      let target := (readRegSecure st1 rs1 + imm12.signExtend 64) &&& ~~~1#64
      if jumpMisaligned target then trapSecure (noRetire st1) CAUSE_FETCH_MISALIGNED target
      else { writeRegSecure st1 rd nextPc with pc := target }
    | .beq rs1 rs2 off =>
      let take := readRegSecure st1 rs1 == readRegSecure st1 rs2
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trapSecure (noRetire st1) CAUSE_FETCH_MISALIGNED target
      else { st1 with pc := if take then target else nextPc }
    | .bne rs1 rs2 off =>
      let take := readRegSecure st1 rs1 != readRegSecure st1 rs2
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trapSecure (noRetire st1) CAUSE_FETCH_MISALIGNED target
      else { st1 with pc := if take then target else nextPc }
    | .blt rs1 rs2 off =>
      let take := BitVec.slt (readRegSecure st1 rs1) (readRegSecure st1 rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trapSecure (noRetire st1) CAUSE_FETCH_MISALIGNED target
      else { st1 with pc := if take then target else nextPc }
    | .bge rs1 rs2 off =>
      let take := !BitVec.slt (readRegSecure st1 rs1) (readRegSecure st1 rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trapSecure (noRetire st1) CAUSE_FETCH_MISALIGNED target
      else { st1 with pc := if take then target else nextPc }
    | .bltu rs1 rs2 off =>
      let take := BitVec.ult (readRegSecure st1 rs1) (readRegSecure st1 rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trapSecure (noRetire st1) CAUSE_FETCH_MISALIGNED target
      else { st1 with pc := if take then target else nextPc }
    | .bgeu rs1 rs2 off =>
      let take := !BitVec.ult (readRegSecure st1 rs1) (readRegSecure st1 rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trapSecure (noRetire st1) CAUSE_FETCH_MISALIGNED target
      else { st1 with pc := if take then target else nextPc }
    | .lb rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      match loadByteSecure st1 addr with
      | some b => { writeRegSecure st1 rd (b.signExtend 64) with pc := nextPc }
      | none   => trapSecure (noRetire st1) CAUSE_LOAD_FAULT addr
    | .lbu rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      match loadByteSecure st1 addr with
      | some b => { writeRegSecure st1 rd (b.zeroExtend 64) with pc := nextPc }
      | none   => trapSecure (noRetire st1) CAUSE_LOAD_FAULT addr
    | .lh rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1.dataView addr 2 PMP_R && inDramRange addr 2 then
        { writeRegSecure st1 rd ((readU16 st1.mem addr).signExtend 64) with pc := nextPc }
      else trapSecure (noRetire st1) CAUSE_LOAD_FAULT (accessFaultAddr (pmpAllow st1.dataView · PMP_R) addr addr 2)
    | .lhu rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1.dataView addr 2 PMP_R && inDramRange addr 2 then
        { writeRegSecure st1 rd ((readU16 st1.mem addr).zeroExtend 64) with pc := nextPc }
      else trapSecure (noRetire st1) CAUSE_LOAD_FAULT (accessFaultAddr (pmpAllow st1.dataView · PMP_R) addr addr 2)
    | .lw rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1.dataView addr 4 PMP_R && inDramRange addr 4 then
        { writeRegSecure st1 rd ((readU32 st1.mem addr).signExtend 64) with pc := nextPc }
      else trapSecure (noRetire st1) CAUSE_LOAD_FAULT (accessFaultAddr (pmpAllow st1.dataView · PMP_R) addr addr 4)
    | .lwu rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1.dataView addr 4 PMP_R && inDramRange addr 4 then
        { writeRegSecure st1 rd ((readU32 st1.mem addr).zeroExtend 64) with pc := nextPc }
      else trapSecure (noRetire st1) CAUSE_LOAD_FAULT (accessFaultAddr (pmpAllow st1.dataView · PMP_R) addr addr 4)
    | .ld rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1.dataView addr 8 PMP_R && inDramRange addr 8 then
        { writeRegSecure st1 rd (readU64 st1.mem addr) with pc := nextPc }
      else trapSecure (noRetire st1) CAUSE_LOAD_FAULT (accessFaultAddr (pmpAllow st1.dataView · PMP_R) addr addr 8)
    | .sb rs1 rs2 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let b : BitVec 8 := (readRegSecure st1 rs2).extractLsb' 0 8
      match storeByteSecure st1 addr b with
      | some st2 => { st2 with pc := nextPc }
      | none     => trapSecure (noRetire st1) CAUSE_STORE_FAULT addr
    | .sh rs1 rs2 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let v : BitVec 16 := (readRegSecure st1 rs2).extractLsb' 0 16
      if pmpAllowRange st1.dataView addr 2 PMP_W && inDramRange addr 2 then
        { st1 with mem := writeU16 st1.mem addr v, pc := nextPc }
      else trapSecure (noRetire st1) CAUSE_STORE_FAULT (accessFaultAddr (pmpAllow st1.dataView · PMP_W) addr addr 2)
    | .sw rs1 rs2 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let v : BitVec 32 := (readRegSecure st1 rs2).extractLsb' 0 32
      if pmpAllowRange st1.dataView addr 4 PMP_W && inDramRange addr 4 then
        { st1 with mem := writeU32 st1.mem addr v, pc := nextPc }
      else trapSecure (noRetire st1) CAUSE_STORE_FAULT (accessFaultAddr (pmpAllow st1.dataView · PMP_W) addr addr 4)
    | .sd rs1 rs2 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let v := readRegSecure st1 rs2
      if pmpAllowRange st1.dataView addr 8 PMP_W && inDramRange addr 8 then
        { st1 with mem := writeU64 st1.mem addr v, pc := nextPc }
      else trapSecure (noRetire st1) CAUSE_STORE_FAULT (accessFaultAddr (pmpAllow st1.dataView · PMP_W) addr addr 8)
    | .addi rd rs1 imm12 =>
      let val := readRegSecure st1 rs1 + imm12.signExtend 64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .slti rd rs1 imm12 =>
      let val : BitVec 64 := if BitVec.slt (readRegSecure st1 rs1) (imm12.signExtend 64) then 1#64 else 0#64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .sltiu rd rs1 imm12 =>
      let val : BitVec 64 := if BitVec.ult (readRegSecure st1 rs1) (imm12.signExtend 64) then 1#64 else 0#64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .xori rd rs1 imm12 =>
      let val := readRegSecure st1 rs1 ^^^ imm12.signExtend 64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .ori rd rs1 imm12 =>
      let val := readRegSecure st1 rs1 ||| imm12.signExtend 64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .andi rd rs1 imm12 =>
      let val := readRegSecure st1 rs1 &&& imm12.signExtend 64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .slli rd rs1 shamt =>
      let val := readRegSecure st1 rs1 <<< shamt.toNat
      { writeRegSecure st1 rd val with pc := nextPc }
    | .srli rd rs1 shamt =>
      let val := readRegSecure st1 rs1 >>> shamt.toNat
      { writeRegSecure st1 rd val with pc := nextPc }
    | .srai rd rs1 shamt =>
      let val := BitVec.sshiftRight (readRegSecure st1 rs1) shamt.toNat
      { writeRegSecure st1 rd val with pc := nextPc }
    | .add rd rs1 rs2 =>
      let val := readRegSecure st1 rs1 + readRegSecure st1 rs2
      { writeRegSecure st1 rd val with pc := nextPc }
    | .sub rd rs1 rs2 =>
      let val := readRegSecure st1 rs1 - readRegSecure st1 rs2
      { writeRegSecure st1 rd val with pc := nextPc }
    | .sll rd rs1 rs2 =>
      let sh := ((readRegSecure st1 rs2).extractLsb' 0 6).toNat
      let val := readRegSecure st1 rs1 <<< sh
      { writeRegSecure st1 rd val with pc := nextPc }
    | .slt rd rs1 rs2 =>
      let val : BitVec 64 := if BitVec.slt (readRegSecure st1 rs1) (readRegSecure st1 rs2) then 1#64 else 0#64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .sltu rd rs1 rs2 =>
      let val : BitVec 64 := if BitVec.ult (readRegSecure st1 rs1) (readRegSecure st1 rs2) then 1#64 else 0#64
      { writeRegSecure st1 rd val with pc := nextPc }
    | .xor rd rs1 rs2 =>
      let val := readRegSecure st1 rs1 ^^^ readRegSecure st1 rs2
      { writeRegSecure st1 rd val with pc := nextPc }
    | .srl rd rs1 rs2 =>
      let sh := ((readRegSecure st1 rs2).extractLsb' 0 6).toNat
      let val := readRegSecure st1 rs1 >>> sh
      { writeRegSecure st1 rd val with pc := nextPc }
    | .sra rd rs1 rs2 =>
      let sh := ((readRegSecure st1 rs2).extractLsb' 0 6).toNat
      let val := BitVec.sshiftRight (readRegSecure st1 rs1) sh
      { writeRegSecure st1 rd val with pc := nextPc }
    | .or rd rs1 rs2 =>
      let val := readRegSecure st1 rs1 ||| readRegSecure st1 rs2
      { writeRegSecure st1 rd val with pc := nextPc }
    | .and rd rs1 rs2 =>
      let val := readRegSecure st1 rs1 &&& readRegSecure st1 rs2
      { writeRegSecure st1 rd val with pc := nextPc }
    | .csrrw rd rs1 csr =>
      if st1.privMode < csrPriv st1.mstatus csr || csrReadOnly csr || !csrExists csr then
        trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsrSecure st1 csr
        let nw  := readRegSecure st1 rs1
        let st2 := writeCsrSecure (writeRegSecure st1 rd old) csr nw
        { st2 with pc := nextPc }
    | .csrrs rd rs1 csr =>
      if st1.privMode < csrPriv st1.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
        trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old  := readCsrSecure st1 csr
        let mask := readRegSecure st1 rs1
        let st2  := writeRegSecure st1 rd old
        let st3  := if rs1 != 0#5 then writeCsrSecure st2 csr (old ||| mask) else st2
        { st3 with pc := nextPc }
    | .csrrc rd rs1 csr =>
      if st1.privMode < csrPriv st1.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
        trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old  := readCsrSecure st1 csr
        let mask := readRegSecure st1 rs1
        let st2  := writeRegSecure st1 rd old
        let st3  := if rs1 != 0#5 then writeCsrSecure st2 csr (old &&& ~~~mask) else st2
        { st3 with pc := nextPc }
    | .csrrwi rd zimm csr =>
      if st1.privMode < csrPriv st1.mstatus csr || csrReadOnly csr || !csrExists csr then
        trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsrSecure st1 csr
        let nw  := zimm.zeroExtend 64
        let st2 := writeCsrSecure (writeRegSecure st1 rd old) csr nw
        { st2 with pc := nextPc }
    | .csrrsi rd zimm csr =>
      if st1.privMode < csrPriv st1.mstatus csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr then
        trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old  := readCsrSecure st1 csr
        let mask := zimm.zeroExtend 64
        let st2  := writeRegSecure st1 rd old
        let st3  := if zimm != 0#5 then writeCsrSecure st2 csr (old ||| mask) else st2
        { st3 with pc := nextPc }
    | .csrrci rd zimm csr =>
      if st1.privMode < csrPriv st1.mstatus csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr then
        trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old  := readCsrSecure st1 csr
        let mask := zimm.zeroExtend 64
        let st2  := writeRegSecure st1 rd old
        let st3  := if zimm != 0#5 then writeCsrSecure st2 csr (old &&& ~~~mask) else st2
        { st3 with pc := nextPc }
    | .ecall =>
      let cause :=
        if st1.privMode == PRIV_U then CAUSE_ECALL_U
        else if st1.privMode == PRIV_S then CAUSE_ECALL_S
        else CAUSE_ECALL_M
      trapSecure (noRetire st1) cause 0#64
    | .ebreak =>
      trapSecure (noRetire st1) CAUSE_BREAKPOINT 0#64
    | .wfi =>
      if wfiIllegal st1.privMode st1.mstatus then
        trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        { st1 with halted := true, pc := nextPc }
    | .mret =>
      if st1.privMode != PRIV_M then
        trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let mpp : BitVec 2 := st1.mstatus.extractLsb' 11 2
        { st1 with privMode := mpp, mstatus := mstatusMret st1.mstatus, pc := legalEpc st1.mepc }
    | .illegal _ =>
      trapSecure (noRetire st1) CAUSE_ILLEGAL_INSN (word.zeroExtend 64)

/-- Bounded deterministic execution of `n` clock cycles (Stage-1 `SecureState`). -/
def runSecure : Nat → SecureState → SecureState
  | 0, st => st
  | n + 1, st => runSecure n (stepSecure st)

/-- Single step executing ONLY while in U-mode; once a synchronous trap transfers control
    to M-mode (`privMode != PRIV_U`), execution pauses at the M-mode trap handler entry. -/
def stepWhileUmode (st : SecureState) : SecureState :=
  if st.privMode == PRIV_U then stepSecure st else st

/-- Bounded U-mode execution up to `n` steps (stopping cleanly upon trap into M-mode or halt). -/
def runUmode : Nat → SecureState → SecureState
  | 0, st => st
  | n + 1, st => runUmode n (stepWhileUmode st)

/-! ### The program counter stays a multiple of 4 -/

theorem jumpMisaligned_eq_false_iff (a : BitVec 64) :
    jumpMisaligned a = false ↔ a.toNat % 4 = 0 := by
  have h3 : (a &&& 3#64).toNat = a.toNat % 4 := by
    exact Bits.and_three a.toNat
  rw [jumpMisaligned, bne_eq_false_iff_eq, ← h3]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

theorem jumpMisaligned_next {pc : BitVec 64} (h : jumpMisaligned pc = false) :
    jumpMisaligned (pc + 4#64) = false := by
  rw [jumpMisaligned_eq_false_iff] at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem jumpMisaligned_mask (v : BitVec 64) : jumpMisaligned (v &&& ~~~3#64) = false := by
  rw [jumpMisaligned, bne_eq_false_iff_eq, BitVec.and_assoc]
  rw [show (~~~3#64 &&& 3#64 : BitVec 64) = 0#64 from rfl, BitVec.and_zero]

theorem trapSecure_pc_aligned (st : SecureState) (cause tval : BitVec 64) :
    jumpMisaligned (trapSecure st cause tval).pc = false := by
  unfold trapSecure
  split <;> exact jumpMisaligned_mask _

/-- If the program counter is a multiple of 4, it still is after one step: jumps and taken branches to
    other addresses trap, and traps and `mret` mask their target. -/
theorem stepSecure_pc_aligned (st : SecureState) (h : jumpMisaligned st.pc = false) :
    jumpMisaligned (stepSecure st).pc = false := by
  have hn := jumpMisaligned_next h
  unfold stepSecure
  split
  · exact h
  · split
    · exact trapSecure_pc_aligned _ _ _
    · dsimp only
      generalize decode _ = insn
      cases insn with
      | jal _ _ | jalr _ _ _ =>
        dsimp only
        split
        · exact trapSecure_pc_aligned _ _ _
        · next hj => exact Bool.eq_false_iff.mpr hj
      | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
        dsimp only
        split
        · exact trapSecure_pc_aligned _ _ _
        · next hj =>
          dsimp only
          split
          · next ht => rw [ht, Bool.true_and] at hj; exact Bool.eq_false_iff.mpr hj
          · exact hn
      | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _
      | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
        dsimp only
        repeat' split
        all_goals first | exact hn | exact trapSecure_pc_aligned _ _ _
      | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ | wfi =>
        dsimp only
        split
        · exact trapSecure_pc_aligned _ _ _
        · exact hn
      | ecall | ebreak | illegal _ => exact trapSecure_pc_aligned _ _ _
      | mret =>
        dsimp only
        split
        · exact trapSecure_pc_aligned _ _ _
        · exact jumpMisaligned_mask st.mepc
      | _ => exact hn

/-! ### Architectural Invariants & Pure-Kernel Bit-Vector Verification Lemmas (0 `bv_decide`) -/

/-- Architectural invariant: `x0` is hardwired to zero after every write (Phase-1). -/
theorem readReg_x0_zero (st : MachineState) : readReg st 0#5 = 0#64 := by
  rfl

/-- Architectural invariant: `x0` is hardwired to zero in Stage-1 `SecureState`. -/
theorem readRegSecure_x0_zero (st : SecureState) : readRegSecure st 0#5 = 0#64 := by
  rfl

/-- Pure-kernel bit-vector proof (0 `bv_decide`, 0 `ofReduceBool`): `LUI` shifts 20-bit upper immediate cleanly to bits `[31:12]`. -/
theorem lui_uart_base_bv :
    ((0x10000#20 ++ 0#12).signExtend 64) = UART0_BASE := by
  unfold UART0_BASE
  decide

/-- Pure-kernel bit-vector proof (0 `bv_decide`, 0 `ofReduceBool`): `(-1 : BitVec 64) >>> 10` equals full 54-bit NAPOT `pmpaddr0`. -/
theorem pmp_napot_shift_bv :
    (((-1#12).signExtend 64) >>> 10) = 0x003FFFFFFFFFFFFF#64 := by
  decide

/-- Pure-kernel bit-vector proof (0 `bv_decide`, 0 `ofReduceBool`): bit-by-bit PMP flag OR assembly equals single constant `0x1F`. -/
theorem pmp_cfg_fusion_bv :
    ((((0x01#64 ||| 0x02#64) ||| 0x04#64) ||| 0x18#64)) = (0x1F#5).zeroExtend 64 := by
  decide

/-- Bit-vector proof: general `encJal 0#5 (-4#21)` matches legacy `encJalBack4`. -/
theorem encJal_back4_eq : encJal 0#5 (-4#21) = encJalBack4 := by
  decide

/-- Pure kernel-checked proofs (zero `ofReduceBool`): Stage-1 4 KB NAPOT entries match exact intervals. -/
theorem stage1_napot0_iff (a : BitVec 64) :
    napotMatch STAGE1_PMPADDR0 a = inMModeRom a := by
  exact Bits.masked_page_iff 12 52 0x80000000 0x80000FFF a 0x800007FC#64 0xFFFFFFFFFFFFF000#64 rfl rfl rfl rfl

theorem stage1_napot1_iff (a : BitVec 64) :
    napotMatch STAGE1_PMPADDR1 a = inVault a := by
  exact Bits.masked_page_iff 12 52 0x80001000 0x80001FFF a 0x800017FC#64 0xFFFFFFFFFFFFF000#64 rfl rfl rfl rfl

theorem stage1_napot2_iff (a : BitVec 64) :
    napotMatch STAGE1_PMPADDR2 a = inUCode a := by
  exact Bits.masked_page_iff 12 52 0x80002000 0x80002FFF a 0x800027FC#64 0xFFFFFFFFFFFFF000#64 rfl rfl rfl rfl

theorem stage1_napot3_iff (a : BitVec 64) :
    napotMatch STAGE1_PMPADDR3 a = inUData a := by
  exact Bits.masked_page_iff 12 52 0x80003000 0x80003FFF a 0x800037FC#64 0xFFFFFFFFFFFFF000#64 rfl rfl rfl rfl

theorem inUCode_not_inVault (a : BitVec 64) (h : inUCode a = true) : inVault a = false := by
  simp only [inUCode, inVault, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

theorem inUData_not_inVault (a : BitVec 64) (h : inUData a = true) : inVault a = false := by
  simp only [inUData, inVault, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

theorem inUData_not_inMModeRom (a : BitVec 64) (h : inUData a = true) : inMModeRom a = false := by
  simp only [inUData, inMModeRom, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

theorem inUData_not_inUCode (a : BitVec 64) (h : inUData a = true) : inUCode a = false := by
  simp only [inUData, inUCode, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

theorem inUCode_not_inMModeRom (a : BitVec 64) (h : inUCode a = true) : inMModeRom a = false := by
  simp only [inUCode, inMModeRom, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

theorem inUData_not_uart0 (a : BitVec 64) (h : inUData a = true) : (a == UART0_BASE) = false := by
  simp only [inUData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
  cases heq : (a == UART0_BASE)
  · rfl
  · exfalso
    have h1 := beq_iff_eq.mp heq
    subst h1
    simp [UART0_BASE, BitVec.toNat_ofNat] at h

theorem inUCode_or_inUData_not_inVault (a : BitVec 64) (h : (inUCode a || inUData a) = true) :
    inVault a = false := by
  cases (Bool.or_eq_true _ _).mp h with
  | inl hc => exact inUCode_not_inVault a hc
  | inr hd => exact inUData_not_inVault a hd

end PhysProofISA.Rv64
