import PhysProofOS.Stage3Sv39Ipc

/-!
# PhysProofOS.IsolationDefs — what is said about the two programs of the Stage-3 kernel

Vocabulary for `PhysProofOS.Isolation`. The kernel is `bootStage3SuperoptRom`. The two programs are arbitrary: a program is
whatever the four pages of its domain hold at reset (one page of code and one page of data for each of the two domains).
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

/-- The two user programs. `A` starts first, `B` when `A` has sent its message. -/
inductive Dom where
  | A | B
  deriving DecidableEq

/-- The code page of a program. -/
def Dom.code : Dom → BitVec 64 → Bool
  | .A => inDomACode
  | .B => inDomBCode

/-- The data page of a program. -/
def Dom.data : Dom → BitVec 64 → Bool
  | .A => inDomAData
  | .B => inDomBData

/-- The memory of a program: its code page and its data page. -/
def Dom.own (d : Dom) (a : BitVec 64) : Bool := d.code a || d.data a

/-- The address space of a program. -/
def Dom.satp : Dom → BitVec 64
  | .A => SATP_DOMA
  | .B => SATP_DOMB

def Dom.other : Dom → Dom
  | .A => .B
  | .B => .A

/-- The 16 bytes of kernel memory that hold the message and its tag. -/
def inMailbox (a : BitVec 64) : Bool := 0x80001040#64 <= a && a <= 0x8000104F#64

/-- The 4 KB page that holds the code of the kernel. -/
def inKernelCode (a : BitVec 64) : Bool := 0x80000000#64 <= a && a <= 0x80000FFF#64

/-- Memory at reset without the two programs: the kernel image, and zeros. -/
def resetMem : BitVec 64 → BitVec 8 := initStage3Mem bootStage3SuperoptRom [] []

/-- Memory after the kernel has set up the keys and the page tables, without the two programs. -/
def bootMem : BitVec 64 → BitVec 8 :=
  let m := writeByte resetMem STAGE3_VAULT_CANARY_ADDR 0xA5#8
  let m := writeU64 m STAGE3_VAULT_K1_ADDR STAGE3_WC_K1
  let m := writeU64 m STAGE3_VAULT_K2_ADDR STAGE3_WC_K2
  let m := writeU64 m 0x80008000#64 PTE_DOMA_L2
  let m := writeU64 m 0x80009000#64 PTE_DOMA_L1
  let m := writeU64 m 0x8000A010#64 PTE_DOMA_CODE
  let m := writeU64 m 0x8000A018#64 PTE_DOMA_DATA
  let m := writeU64 m DOMB_L2_ADDR PTE_DOMB_L2
  let m := writeU64 m DOMB_L1_ADDR PTE_DOMB_L1
  let m := writeU64 m (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT
  let m := writeU64 m (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE
  writeU64 m (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA

/-- `m` is a memory at reset with the kernel image, any two programs, and zeros in the rest of the 64 KB. -/
def Loaded (m : BitVec 64 → BitVec 8) : Prop :=
  ∀ a, inDram a = true → Dom.A.own a = false → Dom.B.own a = false → m a = resetMem a

/-- The machine at reset with memory `m`. -/
def start (m : BitVec 64 → BitVec 8) : Stage3State := { mem := m }

/-- The machine `k` instructions after reset with memory `m`. -/
def after (k : Nat) (m : BitVec 64 → BitVec 8) : Stage3State := runStage3 k (start m)

/-- Program `d` is running: the machine is in user mode in the address space of `d`. -/
def Running (d : Dom) (st : Stage3State) : Prop := st.privMode = PRIV_U ∧ st.satp = d.satp

/-- The steps from reset to the first instruction of program `A`. -/
def BOOT_STEPS : Nat := 82

/-- What the kernel keeps true from the end of the boot on, in both modes. -/
structure KernelOk (d : Dom) (st : Stage3State) : Prop where
  satp    : st.satp = d.satp
  pmp     : stage3PmpActive st
  mtvec   : st.mtvec = 0x80000148#64
  x0      : st.regs 0#5 = 0#64
  running : st.halted = false ∧ st.trapped = false
  /-- Every byte that belongs to neither program has the value that the boot gave it, except the mailbox. -/
  mem     : ∀ a, inDram a = true → Dom.A.own a = false → Dom.B.own a = false → inMailbox a = false → st.mem a = bootMem a

/-- The machine is about to execute an instruction of program `d`. -/
structure UserState (d : Dom) (st : Stage3State) : Prop extends KernelOk d st where
  priv    : st.privMode = PRIV_U
  mstatus : st.mstatus = 0x0000000A00000080#64

/-- The exceptions that the model can raise in user mode. -/
def userCauses : List (BitVec 64) :=
  [CAUSE_FETCH_MISALIGNED, CAUSE_FETCH_FAULT, CAUSE_ILLEGAL_INSN, CAUSE_BREAKPOINT, CAUSE_LOAD_MISALIGNED, CAUSE_LOAD_FAULT,
   CAUSE_STORE_MISALIGNED, CAUSE_STORE_FAULT, CAUSE_ECALL_U, CAUSE_FETCH_PAGE_FAULT, CAUSE_LOAD_PAGE_FAULT,
   CAUSE_STORE_PAGE_FAULT]

/-- The machine has just entered the kernel because of an exception in program `d`. -/
structure TrapState (d : Dom) (st : Stage3State) : Prop extends KernelOk d st where
  pc      : st.pc = 0x80000148#64
  priv    : st.privMode = PRIV_M
  mstatus : st.mstatus = 0x0000000A00000000#64
  cause   : st.mcause ∈ userCauses
  tval    : st.mcause = CAUSE_ECALL_U → st.mtval = 0#64

/-- The two machines agree in everything that the kernel or a program uses, apart from the memory `hid`, and have sent the same bytes
    since the UART histories `u` and `v`. Not compared: the counters, and the control registers in `Stage3State.aux`, such as
    `mscratch` and `sepc`. User mode cannot read any of them, and the kernel does not use them. -/
structure Same (hid : BitVec 64 → Bool) (u v : List (BitVec 8)) (s t : Stage3State) : Prop where
  pc       : s.pc = t.pc
  regs     : s.regs = t.regs
  mem      : ∀ a, inDram a = true → hid a = false → s.mem a = t.mem a
  pmpcfg0  : s.pmpcfg0 = t.pmpcfg0
  pmpaddr0 : s.pmpaddr0 = t.pmpaddr0
  pmpaddr1 : s.pmpaddr1 = t.pmpaddr1
  pmpaddr2 : s.pmpaddr2 = t.pmpaddr2
  pmpaddr3 : s.pmpaddr3 = t.pmpaddr3
  pmpaddr4 : s.pmpaddr4 = t.pmpaddr4
  pmpaddr5 : s.pmpaddr5 = t.pmpaddr5
  pmpaddr6 : s.pmpaddr6 = t.pmpaddr6
  pmpaddr7 : s.pmpaddr7 = t.pmpaddr7
  mstatus  : s.mstatus = t.mstatus
  mtvec    : s.mtvec = t.mtvec
  mepc     : s.mepc = t.mepc
  mcause   : s.mcause = t.mcause
  mtval    : s.mtval = t.mtval
  satp     : s.satp = t.satp
  priv     : s.privMode = t.privMode
  halted   : s.halted = t.halted
  trapped  : s.trapped = t.trapped
  uart     : ∃ x, s.uartTx = u ++ x ∧ t.uartTx = v ++ x

/-! ### The pieces of the proof, as statements

Each is proved in a file of its own. -/

/-- One instruction of program `d`: it changes no byte outside the data page of `d` and sends nothing, and after it either `d`
    goes on or the kernel has been entered. -/
def StepUser : Prop := ∀ (d : Dom) (st : Stage3State), UserState d st →
  (UserState d (stepStage3 st) ∨ TrapState d (stepStage3 st)) ∧
  (∀ a, d.data a = false → (stepStage3 st).mem a = st.mem a) ∧ (stepStage3 st).uartTx = st.uartTx

/-- One instruction of program `d` does not depend on the memory of the other program. -/
def StepUserSame : Prop := ∀ (d : Dom) (u v : List (BitVec 8)) (s t : Stage3State), UserState d s → UserState d t →
  Same d.other.own u v s t → Same d.other.own u v (stepStage3 s) (stepStage3 t)

/-- What the kernel does after an exception in program `d`, `n` instructions long: it stays in M-mode until the end, writes at
    most the mailbox, and then has stopped the machine, or goes back to `d`, or starts `B` because `A` has sent a message. -/
structure Handles (d : Dom) (st : Stage3State) (n : Nat) : Prop where
  mode : ∀ k, k < n → (runStage3 k st).privMode = PRIV_M
  live : ∀ k, k < n → (runStage3 k st).halted = false
  mem  : ∀ k, k ≤ n → ∀ a, inMailbox a = false → (runStage3 k st).mem a = st.mem a
  done : ((runStage3 n st).halted = true ∧ (runStage3 n st).mem = st.mem ∧ (runStage3 n st).satp = d.satp ∧
            ∀ k, k ≤ n → (runStage3 k st).satp = d.satp) ∨
         (UserState d (runStage3 n st) ∧ (runStage3 n st).mem = st.mem ∧ ∀ k, k ≤ n → (runStage3 k st).satp = d.satp) ∨
         (d = .A ∧ st.mcause = CAUSE_ECALL_U ∧ st.regs 17#5 = SYS_IPC_SEND_MAC ∧ UserState .B (runStage3 n st) ∧
            ∀ k, k ≤ n → (runStage3 k st).satp = SATP_DOMA ∨ (runStage3 k st).satp = SATP_DOMB)

def HandlerRuns : Prop := ∀ (d : Dom) (st : Stage3State), TrapState d st → ∃ n, n ≤ 200 ∧ Handles d st n

/-- The kernel does the same for two machines that differ in the memory of a program only: it never reads it. -/
def HandlerSame : Prop := ∀ (d : Dom) (hid : BitVec 64 → Bool) (u v : List (BitVec 8)) (s t : Stage3State) (n : Nat),
  (∀ a, hid a = true → Dom.A.own a = true ∨ Dom.B.own a = true) → TrapState d s → TrapState d t → Same hid u v s t →
  Handles d s n → ∀ k, k ≤ n → Same hid u v (runStage3 k s) (runStage3 k t)

/-- The machine in which `B` starts, after `A` has sent `st.regs 10#5`: apart from the memory of `A` it depends on that number
    only. -/
def SendResult : Prop := ∀ (st : Stage3State) (n : Nat), TrapState .A st → Handles .A st n → UserState .B (runStage3 n st) →
  (runStage3 n st).pc = DOMB_VA_CODE ∧ (runStage3 n st).regs = (fun _ => 0#64) ∧
  (runStage3 n st).mepc = DOMB_VA_CODE ∧ (runStage3 n st).mcause = CAUSE_ECALL_U ∧ (runStage3 n st).mtval = st.mtval ∧
  (runStage3 n st).mem = writeU64 (writeU64 st.mem STAGE3_IPC_MSG_ADDR (st.regs 10#5)) STAGE3_IPC_TAG_ADDR
    (rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 (st.regs 10#5))

/-- The boot, for any two programs. -/
def BootRuns : Prop := ∀ m, Loaded m →
  UserState .A (after BOOT_STEPS m) ∧ (after BOOT_STEPS m).pc = 0x2000#64 ∧ (after BOOT_STEPS m).regs = (fun _ => 0#64) ∧
  ∀ k, k ≤ BOOT_STEPS → (after k m).satp ≠ SATP_DOMB ∧ (k < BOOT_STEPS → (after k m).privMode = PRIV_M) ∧
    ∀ a, Dom.A.own a = true ∨ Dom.B.own a = true ∨ inKernelCode a = true → (after k m).mem a = m a

/-- The boot does not depend on the programs. -/
def BootSame : Prop := ∀ (m m' : BitVec 64 → BitVec 8) (hid : BitVec 64 → Bool), Loaded m → Loaded m' →
  (∀ a, hid a = true → Dom.A.own a = true ∨ Dom.B.own a = true) →
  (∀ a, inDram a = true → hid a = false → m a = m' a) →
  ∀ k, k ≤ BOOT_STEPS → Same hid [] [] (after k m) (after k m')

/-! ### Private names of `Stage3Sv39Ipc`

The published boot theorems are pinned to `Stage3Sv39Ipc` as it is, names included. `s3%f` is its private `f`. -/

macro:max "s3%" noWs f:ident : term =>
  return Lean.mkIdent (.num (`_private ++ `PhysProofOS.Stage3Sv39Ipc) 0 ++ `PhysProofOS.Stage3Sv39Ipc ++ f.getId)

end PhysProofOS.Isolation
