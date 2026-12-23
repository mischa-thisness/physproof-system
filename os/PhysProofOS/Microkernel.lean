import PhysProofISA.Rv64Isa
import PhysProofOS.SecurityProof
import PhysProofOS.BootProof

/-!
# PhysProofOS.Microkernel — Stage-2 `ECALL` capability microkernel

A small microkernel on top of the Stage-1 four-entry locked PMP (`PhysProofISA.Rv64.SecureState`,
`PhysProofOS.SecurityProof`). User mode can ask for two services: print a byte, and seal a byte with
a one-time pad byte that only machine mode can read. A capability mask in the vault says which of
them are allowed.

## Part 1: the syscall model and its security theorems

`handleEcallModel` is a Lean function that describes the handler. It reads the capability mask from
the vault, like the ROM does, and it implements both services. These theorems are about the model;
`PhysProofOS.MicrokernelHandler` proves that the words of the superoptimised ROM compute the model
and carries the noninterference theorem over to them.

1. `ecall_entry_preserves_pmp_and_vault`: an `ECALL` in user mode traps to machine mode with
   `mcause = 8`, `mepc = pc`, `mtval = 0`, and changes neither the PMP nor the vault.
2. `cap_uart_enforcement`: if the capability mask does not contain `CAP_UART_PUTC`, no number of steps
   of user code and syscalls (`runMicrokernel`) prints anything.
3. `otp_seal_zeroizes_and_preserves_other_vault`: `SYS_OTP_SEAL` returns `(a0 &&& 0xFF) ^^^ pad`,
   overwrites the pad byte with zero, removes the caller's seal capability, and changes no other
   vault byte. `otp_seal_only_once`, `second_otp_seal_denied`: every later call is refused.
4. `roundtrip_ecall_noninterference`: user mode learns nothing from the vault except the capability
   mask and, if it calls `SYS_OTP_SEAL`, the pad byte. `ecall_releases_only_the_pad` says what that
   call releases, and `pad_zero_after_release` that the byte is zero afterwards.
5. `two_domain_ipc_isolation`: a separate abstract model of two domains (`DomainState`). The context
   switch clears all 32 registers, and without `CAP_IPC_SEND` domain A cannot change the memory,
   registers or mailbox of domain B. This model is not connected to any ROM.

## Part 2: the two ROMs

- `umodeMicrokernelPayload` (12 instructions at `0x8000_2000`) calls `SYS_OTP_SEAL`
  (`0x09 ^ 0x5A = 'S'`), prints `"SYS"` with three `SYS_UART_PUTC` calls, and then reads the vault at
  `0x8000_1000`, which the PMP refuses (`mcause = 5`).
- `bootMicrokernelRom` (98 machine-mode instructions, 157 cycles to `WFI`) and
  `bootMicrokernelSuperoptRom` (75 instructions, 131 cycles) both pass `passesMicrokernelContract`:
  the run of this program, and a list of single syscalls that must be refused or served as the model
  says. These are finitely many test runs evaluated by the kernel, not an equivalence proof.
- `stripped_rom_rejected`, `backdoor_rom_rejected`, `wrong_slot_rom_rejected`,
  `putc_leak_rom_rejected`, `leaky_rom_rejected`: the contract rejects a ROM without capability checks,
  a ROM that returns a vault byte from a refused call, a ROM that tests the pad byte instead of the
  capability mask, a ROM that returns the pad byte from a print call, and a ROM that copies a vault
  byte to user memory.
-/

namespace PhysProofOS.Microkernel

open PhysProofISA.Rv64
open PhysProofOS.SecurityProof

/-! ### Part 1.1: Stage-2 Microkernel Capability & ABI Constants -/

/-- Capability bitmask granting `SYS_UART_PUTC` access to NS16550A UART0. -/
def CAP_UART_PUTC : BitVec 8 := 0x01#8

/-- Capability bitmask granting one-shot `SYS_OTP_SEAL` access to vault OTP byte. -/
def CAP_OTP_SEAL : BitVec 8 := 0x02#8

/-- Capability bitmask granting cross-domain `SYS_IPC_SEND`. -/
def CAP_IPC_SEND : BitVec 8 := 0x04#8

/-- Syscall ABI numbers passed in `a7` (`x17`). -/
def SYS_UART_PUTC : BitVec 64 := 1#64
def SYS_OTP_SEAL  : BitVec 64 := 2#64
def SYS_IPC_SEND  : BitVec 64 := 3#64

/-- Stage-2 M-mode Secret Vault (`0x8000_1000..0x8000_1FFF`, PMP1) slot addresses. -/
def VAULT_CANARY_ADDR : BitVec 64 := 0x80001000#64
def VAULT_OTP_ADDR    : BitVec 64 := 0x80001008#64
def VAULT_CAP_ADDR    : BitVec 64 := 0x80001010#64

-- RISC-V ABI register indices
private def x0 : BitVec 5 := 0#5
private def t0 : BitVec 5 := 5#5
private def t1 : BitVec 5 := 6#5
private def t2 : BitVec 5 := 7#5
private def a0 : BitVec 5 := 10#5
private def a1 : BitVec 5 := 11#5
private def a7 : BitVec 5 := 17#5

/-! ### Part 1.2: M-Mode `ECALL` Handler Model & Round-Trip Step Semantics

`handleEcallModel` is a Lean function, not ROM code. It is written to be exactly what the shipped
superoptimised ROM (`bootMicrokernelSuperoptRom`) does with an `ECALL`, including the number of
clock cycles. `PhysProofOS.MicrokernelHandler.superopt_handler_refines_model` proves that equality
for the ROM words. The baseline ROM is not covered by that theorem: it uses more cycles and also
clears `t2`. -/

/-- The five things that can happen to a syscall. -/
inductive EcallOutcome where
  /-- `SYS_UART_PUTC` with `CAP_UART_PUTC` -/
  | putc
  /-- `SYS_UART_PUTC` without `CAP_UART_PUTC` -/
  | putcDenied
  /-- `SYS_OTP_SEAL` with `CAP_OTP_SEAL`: the only outcome that reads the pad byte -/
  | seal
  /-- `SYS_OTP_SEAL` without `CAP_OTP_SEAL` -/
  | sealDenied
  /-- any other value of `a7` -/
  | unknown
  deriving DecidableEq, Repr

/-- The outcome depends only on `a7` and on the capability mask the kernel keeps in the vault. -/
def ecallOutcome (st : SecureState) : EcallOutcome :=
  let caps := st.mem VAULT_CAP_ADDR
  if readRegSecure st 17#5 == SYS_UART_PUTC then
    if (caps &&& CAP_UART_PUTC) != 0#8 then .putc else .putcDenied
  else if readRegSecure st 17#5 == SYS_OTP_SEAL then
    if (caps &&& CAP_OTP_SEAL) != 0#8 then .seal else .sealDenied
  else .unknown

/-- Clock cycles from the handler entry to the first user-mode instruction, in the superopt ROM. -/
def EcallOutcome.cycles : EcallOutcome → Nat
  | .putc       => 17
  | .putcDenied => 18
  | .seal       => 25
  | .sealDenied => 20
  | .unknown    => 17

/-- Return to user mode behind the `ecall`: `a0 := result`, the handler's scratch registers `t0` and
    `t1` are zero, and every other register keeps the caller's value. `mepc` holds only multiples of 4
    (`legalEpc`), and `mret` restores the interrupt enable bit (`mstatusMret`). `cycles` is added to
    `mcycle`. -/
def returnToUser (st : SecureState) (result : BitVec 64) (cycles : Nat) : SecureState :=
  { writeRegSecure (writeRegSecure (writeRegSecure st 10#5 result) 5#5 0#64) 6#5 0#64 with
      pc       := legalEpc (st.mepc + 4#64)
      mepc     := legalEpc (st.mepc + 4#64)
      privMode := PRIV_U
      mstatus  := mstatusMret st.mstatus
      mcycle   := st.mcycle + cycles }

/-- What the `ECALL` handler does to the machine state.
    - `SYS_UART_PUTC` sends the low byte of `a0` to the UART and returns 0.
    - `SYS_OTP_SEAL` returns `(a0 &&& 0xFF) ^^^ pad`, overwrites the pad byte with zero, and removes
      `CAP_OTP_SEAL` from the capability mask. The pad byte can be used once, so a second call is
      refused (`second_otp_seal_denied`).
    - A missing capability or an unknown `a7` returns -1 and changes nothing else. -/
def handleEcallModel (st : SecureState) : SecureState :=
  if st.privMode == PRIV_M && st.mcause == CAUSE_ECALL_U then
    let cycles := (ecallOutcome st).cycles
    match ecallOutcome st with
    | .putc =>
      let byte : BitVec 8 := (readRegSecure st 10#5).extractLsb' 0 8
      returnToUser { st with uartTx := st.uartTx ++ [byte] } 0#64 cycles
    | .seal =>
      let pad : BitVec 8 := st.mem VAULT_OTP_ADDR
      let sealed : BitVec 64 := (readRegSecure st 10#5 &&& 0xFF#64) ^^^ pad.zeroExtend 64
      let caps : BitVec 8 := st.mem VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL
      returnToUser
        { st with mem := writeByte (writeByte st.mem VAULT_CAP_ADDR caps) VAULT_OTP_ADDR 0#8 }
        sealed cycles
    | .putcDenied | .sealDenied | .unknown => returnToUser st (-1#64) cycles
  else
    st

/-- The state is a live `ECALL` from user mode that waits for the handler. -/
def ecallPending (st : SecureState) : Bool :=
  st.privMode == PRIV_M && st.mcause == CAUSE_ECALL_U && !st.halted && !st.trapped

/-- Single round-trip microkernel transition:
    - In `PRIV_U`: executes one RV64I instruction via `stepSecure`.
    - On a pending `ECALL`: services the syscall via `handleEcallModel` in one step.
    - Otherwise (another trap, or halted): stays at the fault boundary. The handler's fault path is
      not modelled. -/
def stepMicrokernel (st : SecureState) : SecureState :=
  if st.privMode == PRIV_U then
    stepSecure st
  else if ecallPending st then
    handleEcallModel st
  else
    st

/-- Multi-step bounded round-trip microkernel execution across arbitrary `n : Nat` steps. -/
def runMicrokernel : Nat → SecureState → SecureState
  | 0, st => st
  | n + 1, st => runMicrokernel n (stepMicrokernel st)

/-- The next step answers a `SYS_OTP_SEAL` call and thereby hands `a0 ^^^ pad` to user mode. -/
def releasesPad (st : SecureState) : Bool :=
  ecallPending st && ecallOutcome st == .seal

/-- One of the first `n` steps from `st` releases the pad byte. -/
def releasesPadWithin : Nat → SecureState → Bool
  | 0, _ => false
  | n + 1, st => releasesPad st || releasesPadWithin n (stepMicrokernel st)

/-! ### Part 1.3: Helper Lemmas for `ECALL`, `returnToUser` & `handleEcallModel` -/

private theorem bv64_and3_eq_zero_mod4 (a : BitVec 64) (h : (a &&& 3#64) = 0#64) :
    a.toNat % 4 = 0 := by
  have h1 : (a &&& 3#64).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_and] at h1
  have h2 : a.toNat &&& (2 ^ 2 - 1) = a.toNat % 2 ^ 2 := Nat.and_two_pow_sub_one_eq_mod a.toNat 2
  simpa using h2.symm.trans h1

private theorem inUCode_aligned_range (a : BitVec 64)
    (hC : inUCode a = true) (hAlign : (a &&& 3#64) = 0#64) :
    inUCode (a + 1#64) = true ∧
    inUCode (a + 2#64) = true ∧
    inUCode (a + 3#64) = true ∧
    inDram a = true ∧
    inDram (a + 1#64) = true ∧
    inDram (a + 2#64) = true ∧
    inDram (a + 3#64) = true := by
  have hmod := bv64_and3_eq_zero_mod4 a hAlign
  simp only [inUCode, inDram, DRAM_BASE, DRAM_SIZE, RESET_PC, Bool.and_eq_true,
             decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add,
             BitVec.toNat_ofNat] at hC ⊢
  have hlt : a.toNat ≤ 0x80002FFC := by omega
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩⟩

/-- Theorem 1 (`ecall_entry_preserves_pmp_and_vault`): Executing `ECALL` in U-mode from any
    4-byte-aligned Code Sandbox PC under active Stage-1 PMP with `mtvec ≠ 0` cleanly traps to
    M-mode (`privMode = PRIV_M`, `mcause = CAUSE_ECALL_U`, `mepc = pc`, `mtval = 0`,
    `pc = mtvec &&& ~~~3`), preserving `stage1PmpActive` and every byte of the Secret Vault. -/
theorem ecall_entry_preserves_pmp_and_vault (st : SecureState)
    (hPmp : stage1PmpActive st)
    (hU : st.privMode = PRIV_U)
    (hH : st.halted = false)
    (hT : st.trapped = false)
    (hMtvec : st.mtvec ≠ 0#64)
    (hCode : inUCode st.pc = true)
    (hAlign : (st.pc &&& 3#64) = 0#64)
    (hEcall : readU32 st.mem st.pc = encEcall) :
    let st' := stepSecure st
    st'.privMode = PRIV_M ∧
    st'.mcause = CAUSE_ECALL_U ∧
    st'.mepc = st.pc ∧
    st'.mtval = 0#64 ∧
    st'.pc = (st.mtvec &&& ~~~3#64) ∧
    stage1PmpActive st' ∧
    (∀ a : BitVec 64, inVault a = true → st'.mem a = st.mem a) ∧
    st'.halted = false ∧
    st'.trapped = false := by
  dsimp only
  rcases inUCode_aligned_range st.pc hCode hAlign with ⟨hC1, hC2, hC3, hD0, hD1, hD2, hD3⟩
  have hPmpRange : pmpAllowRange st st.pc 4 PMP_X = true := by
    simp only [pmpAllowRange, Bool.and_eq_true,
               pmpAllow_stage1_umode_exec st _ hPmp hU]
    exact ⟨⟨⟨hCode, hC1⟩, hC2⟩, hC3⟩
  have hDramRange : inDramRange st.pc 4 = true := by
    simp only [inDramRange, Bool.and_eq_true]
    exact ⟨⟨⟨hD0, hD1⟩, hD2⟩, hD3⟩
  have hDec : decode encEcall = .ecall := by decide
  have hMtvecNe : (st.mtvec != 0#64) = true := by
    simp [bne_iff_ne, hMtvec]
  unfold stepSecure
  have hc : st.stopped = false := hH
  simp only [hc, hT, hH, Bool.false_eq_true, ↓reduceIte,
             hPmpRange, hDramRange, Bool.and_self, Bool.not_true,
             hEcall, hDec, hU, beq_self_eq_true, trapSecure, noRetire, hMtvecNe,
             true_and, and_true, implies_true]
  exact hPmp

private theorem returnToUser_preserves_stage1Pmp (st : SecureState) (v : BitVec 64) (c : Nat)
    (hPmp : stage1PmpActive st) : stage1PmpActive (returnToUser st v c) := by
  rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [returnToUser, writeRegSecure, h0, h1, h2, h3, h4]

private theorem returnToUser_uartTx (st : SecureState) (v : BitVec 64) (c : Nat) :
    (returnToUser st v c).uartTx = st.uartTx := by
  simp [returnToUser, writeRegSecure]

private theorem returnToUser_mem (st : SecureState) (v : BitVec 64) (c : Nat) :
    (returnToUser st v c).mem = st.mem := by
  simp [returnToUser, writeRegSecure]

private theorem lowEquiv_writeReg {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    (r : BitVec 5) {v1 v2 : BitVec 64} (hv : v1 = v2) :
    LowEquiv (writeRegSecure s1 r v1) (writeRegSecure s2 r v2) := by
  unfold writeRegSecure
  split
  · exact h
  · exact { h with regs := by rw [h.regs, hv] }

private theorem lowEquiv_returnToUser {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    {v1 v2 : BitVec 64} (hv : v1 = v2) {c1 c2 : Nat} (hc : c1 = c2) :
    LowEquiv (returnToUser s1 v1 c1) (returnToUser s2 v2 c2) := by
  have h3 := lowEquiv_writeReg (lowEquiv_writeReg (lowEquiv_writeReg h 10#5 hv) 5#5 (rfl : 0#64 = 0#64))
    6#5 (rfl : 0#64 = 0#64)
  unfold returnToUser
  exact { h3 with
            pc       := by rw [h.mepc]
            mepc     := by rw [h.mepc]
            privMode := rfl
            mstatus  := by rw [h.mstatus]
            mcycle   := by rw [h.mcycle, hc] }

/-- Zeroing the pad byte (or writing any other vault byte) on both sides keeps `LowEquiv`. -/
private theorem lowEquiv_writeVaultByte {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    (a : BitVec 64) (v : BitVec 8) :
    LowEquiv { s1 with mem := writeByte s1.mem a v } { s2 with mem := writeByte s2.mem a v } := by
  refine { h with memNonVault := fun k hk => ?_ }
  simp only [writeByte]
  split
  · rfl
  · exact h.memNonVault k hk

private theorem lowEquiv_appendUart {s1 s2 : SecureState} (h : LowEquiv s1 s2) (b : BitVec 8) :
    LowEquiv { s1 with uartTx := s1.uartTx ++ [b] } { s2 with uartTx := s2.uartTx ++ [b] } :=
  { h with uartTx := by rw [h.uartTx] }

theorem ecallOutcome_eq_of_lowEquiv {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR) :
    ecallOutcome s2 = ecallOutcome s1 := by
  have hSys : readRegSecure s2 17#5 = readRegSecure s1 17#5 := by unfold readRegSecure; rw [h.regs]
  unfold ecallOutcome
  rw [hSys, hCaps]

theorem ecallPending_eq_of_lowEquiv {s1 s2 : SecureState} (h : LowEquiv s1 s2) :
    ecallPending s2 = ecallPending s1 := by
  simp only [ecallPending, h.privMode, h.mcause, h.halted, h.trapped]

private theorem handleEcallModel_preserves_stage1Pmp (st : SecureState)
    (hPmp : stage1PmpActive st) : stage1PmpActive (handleEcallModel st) := by
  unfold handleEcallModel
  split
  · dsimp only
    split <;> exact returnToUser_preserves_stage1Pmp _ _ _ hPmp
  · exact hPmp

/-- The handler writes no memory except when it releases the pad. Then it zeroes the pad byte and
    removes `CAP_OTP_SEAL` from the capability mask. -/
private theorem handleEcallModel_mem (st : SecureState) :
    (handleEcallModel st).mem = st.mem ∨
      (handleEcallModel st).mem = writeByte (writeByte st.mem VAULT_CAP_ADDR
        (st.mem VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL)) VAULT_OTP_ADDR 0#8 := by
  unfold handleEcallModel
  split
  · dsimp only
    split
    · exact Or.inl (returnToUser_mem _ _ _)
    · exact Or.inr (returnToUser_mem _ _ _)
    all_goals exact Or.inl (returnToUser_mem _ _ _)
  · exact Or.inl rfl

private theorem handleEcallModel_no_uart_without_cap (st : SecureState)
    (hNoCap : (st.mem VAULT_CAP_ADDR &&& CAP_UART_PUTC) = 0#8) :
    (handleEcallModel st).uartTx = st.uartTx := by
  unfold handleEcallModel
  split
  · dsimp only
    split
    · rename_i hOut
      simp only [ecallOutcome, hNoCap] at hOut
      split at hOut
      · simp at hOut
      · split at hOut
        · split at hOut <;> cases hOut
        · cases hOut
    all_goals exact returnToUser_uartTx _ _ _
  · rfl

/-- One syscall keeps `LowEquiv` if the capability masks agree and, only when the pad byte is
    released, the pad bytes agree. -/
private theorem handleEcallModel_preserves_LowEquiv {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR)
    (hPad : ecallOutcome s1 = .seal → s1.mem VAULT_OTP_ADDR = s2.mem VAULT_OTP_ADDR) :
    LowEquiv (handleEcallModel s1) (handleEcallModel s2) := by
  have hReg : ∀ r, readRegSecure s2 r = readRegSecure s1 r := fun r => by
    unfold readRegSecure; rw [h.regs]
  unfold handleEcallModel
  rw [show (s2.privMode == PRIV_M && s2.mcause == CAUSE_ECALL_U) =
        (s1.privMode == PRIV_M && s1.mcause == CAUSE_ECALL_U) by rw [h.privMode, h.mcause],
      ecallOutcome_eq_of_lowEquiv h hCaps]
  split
  · dsimp only
    split
    · rw [hReg]
      exact lowEquiv_returnToUser (lowEquiv_appendUart h _) rfl rfl
    · rename_i hOut
      rw [← hCaps]
      exact lowEquiv_returnToUser (lowEquiv_writeVaultByte (lowEquiv_writeVaultByte h _ _) _ _)
        (by rw [hReg, hPad hOut]) rfl
    all_goals exact lowEquiv_returnToUser h rfl rfl
  · exact h

private theorem stepWhileUmode_of_user {st : SecureState} (hU : (st.privMode == PRIV_U) = true) :
    stepSecure st = stepWhileUmode st := by
  unfold stepWhileUmode; simp [hU]

theorem stepMicrokernel_preserves_stage1Pmp (st : SecureState)
    (hPmp : stage1PmpActive st) :
    stage1PmpActive (stepMicrokernel st) := by
  unfold stepMicrokernel
  split
  · rename_i hU
    rw [stepWhileUmode_of_user hU]
    exact stepWhileUmode_preserves_stage1Pmp st hPmp
  · split
    · exact handleEcallModel_preserves_stage1Pmp st hPmp
    · exact hPmp

/-- One step changes no vault byte except the pad, which can only become zero, and the capability
    mask, which can only lose `CAP_OTP_SEAL`. -/
theorem stepMicrokernel_vault (st : SecureState) (hPmp : stage1PmpActive st)
    (a : BitVec 64) (hA : inUData a = false) :
    (stepMicrokernel st).mem a = st.mem a ∨
      (a = VAULT_OTP_ADDR ∧ (stepMicrokernel st).mem a = 0#8) ∨
      (a = VAULT_CAP_ADDR ∧ (stepMicrokernel st).mem a = st.mem a &&& ~~~CAP_OTP_SEAL) := by
  unfold stepMicrokernel
  split
  · rename_i hU
    rw [stepWhileUmode_of_user hU]
    exact Or.inl (stepWhileUmode_mem_only_udata st a hPmp hA).1
  · split
    · rcases handleEcallModel_mem st with hM | hM
      · exact Or.inl (by rw [hM])
      · rw [hM]
        by_cases hEq : a = VAULT_OTP_ADDR
        · exact Or.inr (Or.inl ⟨hEq, by simp [writeByte, hEq]⟩)
        · by_cases hEq' : a = VAULT_CAP_ADDR
          · subst hEq'
            exact Or.inr (Or.inr ⟨rfl, by simp [writeByte, VAULT_CAP_ADDR, VAULT_OTP_ADDR]⟩)
          · exact Or.inl (by simp [writeByte, hEq, hEq'])
    · exact Or.inl rfl

/-- One step keeps the capability mask or removes `CAP_OTP_SEAL` from it. -/
theorem stepMicrokernel_caps (st : SecureState) (hPmp : stage1PmpActive st) :
    (stepMicrokernel st).mem VAULT_CAP_ADDR = st.mem VAULT_CAP_ADDR ∨
      (stepMicrokernel st).mem VAULT_CAP_ADDR = st.mem VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL := by
  rcases stepMicrokernel_vault st hPmp VAULT_CAP_ADDR (by decide) with h | ⟨h, _⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact absurd h (by decide)
  · exact Or.inr h

/-- A capability that the mask lacks is still missing after a step. -/
private theorem stepMicrokernel_no_new_cap (st : SecureState) (hPmp : stage1PmpActive st)
    (cap : BitVec 8) (h : (st.mem VAULT_CAP_ADDR &&& cap) = 0#8) :
    ((stepMicrokernel st).mem VAULT_CAP_ADDR &&& cap) = 0#8 := by
  rcases stepMicrokernel_caps st hPmp with h' | h'
  · rw [h', h]
  · rw [h', BitVec.and_assoc, BitVec.and_comm _ cap, ← BitVec.and_assoc, h, BitVec.zero_and]

theorem runMicrokernel_preserves_stage1Pmp (n : Nat) (st : SecureState)
    (hPmp : stage1PmpActive st) : stage1PmpActive (runMicrokernel n st) := by
  induction n generalizing st with
  | zero => exact hPmp
  | succ k ih => exact ih _ (stepMicrokernel_preserves_stage1Pmp st hPmp)

private theorem stepMicrokernel_no_uart_without_cap (st : SecureState)
    (hNoCap : (st.mem VAULT_CAP_ADDR &&& CAP_UART_PUTC) = 0#8) (hPmp : stage1PmpActive st) :
    (stepMicrokernel st).uartTx = st.uartTx := by
  unfold stepMicrokernel
  split
  · rename_i hU
    rw [stepWhileUmode_of_user hU]
    exact (stepWhileUmode_mem_only_udata st UART0_BASE hPmp (by decide)).2
  · split
    · exact handleEcallModel_no_uart_without_cap st hNoCap
    · rfl

private theorem runMicrokernel_no_uart_without_cap (n : Nat) (st : SecureState)
    (hNoCap : (st.mem VAULT_CAP_ADDR &&& CAP_UART_PUTC) = 0#8) (hPmp : stage1PmpActive st) :
    (runMicrokernel n st).uartTx = st.uartTx := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    have h1 := stepMicrokernel_no_uart_without_cap st hNoCap hPmp
    exact (ih _ (stepMicrokernel_no_new_cap st hPmp _ hNoCap)
      (stepMicrokernel_preserves_stage1Pmp st hPmp)).trans h1

/-- Theorem 2 (`cap_uart_enforcement`): if the capability mask in the vault lacks
    `CAP_UART_PUTC (0x01)`, no sequence of `n : Nat` user-mode and `ECALL` steps under active
    Stage-1 PMP appends a byte to the UART. The mask is read from memory at every syscall, so this
    includes that user code cannot give itself the capability. The run may start in user mode or at a
    trap. -/
theorem cap_uart_enforcement (n : Nat) (st : SecureState)
    (hNoCap : (st.mem VAULT_CAP_ADDR &&& CAP_UART_PUTC) = 0#8)
    (hPmp : stage1PmpActive st) :
    (runMicrokernel n st).uartTx = st.uartTx :=
  runMicrokernel_no_uart_without_cap n st hNoCap hPmp

private theorem handleEcallModel_seal_eq (st : SecureState)
    (hM : st.privMode = PRIV_M) (hCause : st.mcause = CAUSE_ECALL_U)
    (hOut : ecallOutcome st = .seal) :
    handleEcallModel st =
      returnToUser
        { st with
          mem := writeByte (writeByte st.mem VAULT_CAP_ADDR (st.mem VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL))
            VAULT_OTP_ADDR 0#8 }
        ((readRegSecure st 10#5 &&& 0xFF#64) ^^^ (st.mem VAULT_OTP_ADDR).zeroExtend 64)
        EcallOutcome.seal.cycles := by
  unfold handleEcallModel
  simp [hM, hCause, hOut]

/-- Theorem 3 (`otp_seal_zeroizes_and_preserves_other_vault`): `SYS_OTP_SEAL` with `CAP_OTP_SEAL`
    zeroes the pad byte (`0x8000_1008`), removes `CAP_OTP_SEAL` from the capability mask
    (`0x8000_1010`), changes no other memory byte, returns `(a0 &&& 0xFF) ^^^ pad` in `a0`, leaves
    `t0 = t1 = 0` and every other register as it was, keeps the Stage-1 PMP active, and returns to
    `legalEpc (mepc + 4)` in user mode (`mepc + 4` if `mepc` is a multiple of 4). -/
theorem otp_seal_zeroizes_and_preserves_other_vault (st : SecureState)
    (hM : st.privMode = PRIV_M)
    (hCause : st.mcause = CAUSE_ECALL_U)
    (hSys : readRegSecure st 17#5 = SYS_OTP_SEAL)
    (hCap : (st.mem VAULT_CAP_ADDR &&& CAP_OTP_SEAL) ≠ 0#8) :
    let st' := handleEcallModel st
    st'.mem VAULT_OTP_ADDR = 0#8 ∧
    st'.mem VAULT_CAP_ADDR = st.mem VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL ∧
    (∀ a : BitVec 64, a ≠ VAULT_OTP_ADDR → a ≠ VAULT_CAP_ADDR → st'.mem a = st.mem a) ∧
    readRegSecure st' 10#5 = ((readRegSecure st 10#5 &&& 0xFF#64) ^^^ (st.mem VAULT_OTP_ADDR).zeroExtend 64) ∧
    readRegSecure st' 5#5 = 0#64 ∧
    readRegSecure st' 6#5 = 0#64 ∧
    (∀ r : BitVec 5, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → readRegSecure st' r = readRegSecure st r) ∧
    st'.privMode = PRIV_U ∧
    st'.pc = legalEpc (st.mepc + 4#64) ∧
    (stage1PmpActive st → stage1PmpActive st') := by
  have hOut : ecallOutcome st = .seal := by
    simp [ecallOutcome, hSys, SYS_UART_PUTC, SYS_OTP_SEAL, bne_iff_ne, hCap]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, handleEcallModel_preserves_stage1Pmp st⟩ <;>
    rw [handleEcallModel_seal_eq st hM hCause hOut]
  · rw [returnToUser_mem]; simp [writeByte]
  · rw [returnToUser_mem]; simp [writeByte, VAULT_CAP_ADDR, VAULT_OTP_ADDR]
  · intro a hne hne'
    rw [returnToUser_mem]; simp [writeByte, hne, hne']
  · simp [returnToUser, readRegSecure, writeRegSecure]
  · simp [returnToUser, readRegSecure, writeRegSecure]
  · simp [returnToUser, readRegSecure, writeRegSecure]
  · intro r h5 h6 h10
    simp [returnToUser, readRegSecure, writeRegSecure, h5, h6, h10]
  · rfl
  · rfl

private theorem stepMicrokernel_preserves_LowEquiv (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (hLow : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR)
    (hPad : releasesPad s1 = true → s1.mem VAULT_OTP_ADDR = s2.mem VAULT_OTP_ADDR) :
    LowEquiv (stepMicrokernel s1) (stepMicrokernel s2) := by
  unfold stepMicrokernel
  have hUeq : (s2.privMode == PRIV_U) = (s1.privMode == PRIV_U) := by rw [hLow.privMode]
  rw [hUeq, ecallPending_eq_of_lowEquiv hLow]
  split
  · rename_i hU
    rw [stepWhileUmode_of_user hU, stepWhileUmode_of_user (hUeq.trans hU)]
    exact stepWhileUmode_preserves_LowEquiv s1 s2 hPmp1 hLow
  · split
    · rename_i hP
      exact handleEcallModel_preserves_LowEquiv hLow hCaps
        (fun hOut => hPad (by simp [releasesPad, hP, hOut]))
    · exact hLow

theorem stage1PmpActive_of_lowEquiv {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    (hPmp : stage1PmpActive s1) : stage1PmpActive s2 := by
  rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨h.pmpcfg0.symm.trans h0, h.pmpaddr0.symm.trans h1, h.pmpaddr1.symm.trans h2,
         h.pmpaddr2.symm.trans h3, h.pmpaddr3.symm.trans h4⟩

/-- After a step, capability masks that agreed still agree. -/
theorem stepMicrokernel_caps_eq (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (hLow : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR) :
    (stepMicrokernel s1).mem VAULT_CAP_ADDR = (stepMicrokernel s2).mem VAULT_CAP_ADDR := by
  have hPmp2 := stage1PmpActive_of_lowEquiv hLow hPmp1
  unfold stepMicrokernel
  rw [show (s2.privMode == PRIV_U) = (s1.privMode == PRIV_U) by rw [hLow.privMode],
      ecallPending_eq_of_lowEquiv hLow]
  split
  · rename_i hU
    rw [stepWhileUmode_of_user hU, stepWhileUmode_of_user (by rw [← hLow.privMode]; exact hU),
        (stepWhileUmode_mem_only_udata s1 VAULT_CAP_ADDR hPmp1 (by decide)).1,
        (stepWhileUmode_mem_only_udata s2 VAULT_CAP_ADDR hPmp2 (by decide)).1]
    exact hCaps
  · split
    · unfold handleEcallModel
      rw [show (s2.privMode == PRIV_M && s2.mcause == CAUSE_ECALL_U) =
            (s1.privMode == PRIV_M && s1.mcause == CAUSE_ECALL_U) by rw [hLow.privMode, hLow.mcause],
          ecallOutcome_eq_of_lowEquiv hLow hCaps, ← hCaps]
      split
      · dsimp only
        split <;> simp only [returnToUser_mem, writeByte, hCaps]
      · exact hCaps
    · exact hCaps

/-- After a step, pad bytes that agreed still agree. -/
theorem stepMicrokernel_pad_eq (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (hLow : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR)
    (hPad : s1.mem VAULT_OTP_ADDR = s2.mem VAULT_OTP_ADDR) :
    (stepMicrokernel s1).mem VAULT_OTP_ADDR = (stepMicrokernel s2).mem VAULT_OTP_ADDR := by
  have hPmp2 := stage1PmpActive_of_lowEquiv hLow hPmp1
  unfold stepMicrokernel
  rw [show (s2.privMode == PRIV_U) = (s1.privMode == PRIV_U) by rw [hLow.privMode],
      ecallPending_eq_of_lowEquiv hLow]
  split
  · rename_i hU
    rw [stepWhileUmode_of_user hU, stepWhileUmode_of_user (by rw [← hLow.privMode]; exact hU),
        (stepWhileUmode_mem_only_udata s1 VAULT_OTP_ADDR hPmp1 (by decide)).1,
        (stepWhileUmode_mem_only_udata s2 VAULT_OTP_ADDR hPmp2 (by decide)).1]
    exact hPad
  · split
    · unfold handleEcallModel
      rw [show (s2.privMode == PRIV_M && s2.mcause == CAUSE_ECALL_U) =
            (s1.privMode == PRIV_M && s1.mcause == CAUSE_ECALL_U) by rw [hLow.privMode, hLow.mcause],
          ecallOutcome_eq_of_lowEquiv hLow hCaps]
      split
      · dsimp only
        split <;> simp only [returnToUser_mem, writeByte, beq_self_eq_true, ↓reduceIte, hPad]
      · exact hPad
    · exact hPad

/-- Theorem 4 (`roundtrip_ecall_noninterference`): user mode learns nothing from the vault except the
    capability mask and, if it asks for it, the one pad byte.

    Take any two states `s1`, `s2` with the Stage-1 PMP active that agree on everything outside the
    4 KB vault (`LowEquiv`: registers, CSRs, non-vault memory, UART output, cycle counter). Run any
    user program for any number `n` of steps `U → ecall → M → mret → U`. The two runs still agree on
    all of that, whatever the other vault bytes are, provided that
    - `hCaps`: the capability masks are equal. The kernel shows the mask to user mode through the
      return values of the syscalls, so it is not a secret;
    - `hPad`: *if* one of these `n` steps answers a `SYS_OTP_SEAL` call, the pad bytes are equal.
      That call returns `a0 ^^^ pad`, so it releases the pad byte on purpose and the conclusion is
      false without this hypothesis (`otp_seal_releases_the_pad`). A run that does not make the call
      needs no such hypothesis.

    `ecall_releases_only_the_pad` says what exactly one call releases when the pads differ,
    `pad_zero_after_release` that the byte is zero from then on, and `otp_seal_only_once` that no
    later call releases it again.

    This is a theorem about `handleEcallModel`.
    `PhysProofOS.MicrokernelHandler.superopt_rom_noninterference` is the same statement about the
    words of the superoptimised ROM. -/
theorem roundtrip_ecall_noninterference (n : Nat) (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (_hPmp2 : stage1PmpActive s2) (hLow : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR)
    (hPad : releasesPadWithin n s1 = true → s1.mem VAULT_OTP_ADDR = s2.mem VAULT_OTP_ADDR) :
    LowEquiv (runMicrokernel n s1) (runMicrokernel n s2) := by
  induction n generalizing s1 s2 with
  | zero => exact hLow
  | succ k ih =>
    have hPad0 : releasesPad s1 = true → s1.mem VAULT_OTP_ADDR = s2.mem VAULT_OTP_ADDR :=
      fun h => hPad (by simp [releasesPadWithin, h])
    refine ih _ _ (stepMicrokernel_preserves_stage1Pmp s1 hPmp1)
      (stepMicrokernel_preserves_stage1Pmp s2 _hPmp2)
      (stepMicrokernel_preserves_LowEquiv s1 s2 hPmp1 hLow hCaps hPad0) ?_ ?_
    · exact stepMicrokernel_caps_eq s1 s2 hPmp1 hLow hCaps
    · intro h
      exact stepMicrokernel_pad_eq s1 s2 hPmp1 hLow hCaps (hPad (by simp [releasesPadWithin, h]))

/-- Unpacked observable-field corollary of `roundtrip_ecall_noninterference`. -/
theorem roundtrip_ecall_noninterference_obs (n : Nat) (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (hPmp2 : stage1PmpActive s2) (hLow : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR)
    (hPad : releasesPadWithin n s1 = true → s1.mem VAULT_OTP_ADDR = s2.mem VAULT_OTP_ADDR) :
    let r1 := runMicrokernel n s1
    let r2 := runMicrokernel n s2
    r1.pc = r2.pc ∧
    r1.regs = r2.regs ∧
    (∀ a, inUData a = true → r1.mem a = r2.mem a) ∧
    r1.uartTx = r2.uartTx ∧
    r1.mcause = r2.mcause ∧
    r1.mepc = r2.mepc ∧
    r1.mtval = r2.mtval ∧
    r1.privMode = r2.privMode ∧
    r1.halted = r2.halted ∧
    r1.trapped = r2.trapped := by
  have h := roundtrip_ecall_noninterference n s1 s2 hPmp1 hPmp2 hLow hCaps hPad
  exact ⟨h.pc, h.regs, fun a hD => h.memNonVault a (inUData_not_inVault a hD),
         h.uartTx, h.mcause, h.mepc, h.mtval, h.privMode, h.halted, h.trapped⟩

private theorem returnToUser_aux (st : SecureState) (a : Stage3Aux) (v : BitVec 64) (c : Nat) :
    returnToUser { st with aux := a } v c = { returnToUser st v c with aux := a } := by
  unfold returnToUser
  simp only [writeRegSecure]
  split <;> split <;> split <;> rfl

private theorem handleEcallModel_aux (st : SecureState) (a : Stage3Aux) :
    handleEcallModel { st with aux := a } = { handleEcallModel st with aux := a } := by
  have hOut : ecallOutcome { st with aux := a } = ecallOutcome st := rfl
  unfold handleEcallModel
  simp only [hOut]
  by_cases hc : (st.privMode == PRIV_M && st.mcause == CAUSE_ECALL_U) = true
  · simp only [hc, ↓reduceIte]
    cases ecallOutcome st
    · exact returnToUser_aux { st with uartTx := st.uartTx ++ [(readRegSecure st 10#5).extractLsb' 0 8] } a _ _
    · exact returnToUser_aux st a _ _
    · exact returnToUser_aux { st with mem := writeByte (writeByte st.mem VAULT_CAP_ADDR
        (st.mem VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL)) VAULT_OTP_ADDR 0#8 } a _ _
    · exact returnToUser_aux st a _ _
    · exact returnToUser_aux st a _ _
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem runMicrokernel_aux (n : Nat) (st : SecureState) (a : Stage3Aux) :
    ∃ a', runMicrokernel n { st with aux := a } = { runMicrokernel n st with aux := a' } := by
  induction n generalizing st a with
  | zero => exact ⟨a, rfl⟩
  | succ k ih =>
    have hStep : ∃ a', stepMicrokernel { st with aux := a } = { stepMicrokernel st with aux := a' } := by
      have hP : ecallPending { st with aux := a } = ecallPending st := rfl
      unfold stepMicrokernel
      rw [hP]
      by_cases hU : (st.privMode == PRIV_U) = true
      · rw [ite_eq_left hU, ite_eq_left hU]
        exact umode_step_ignores_aux st a (beq_iff_eq.mp hU)
      · rw [ite_eq_right hU, ite_eq_right hU]
        split
        · exact ⟨a, handleEcallModel_aux st a⟩
        · exact ⟨a, rfl⟩
    obtain ⟨a', h⟩ := hStep
    show ∃ a'', runMicrokernel k (stepMicrokernel { st with aux := a }) =
      { runMicrokernel k (stepMicrokernel st) with aux := a'' }
    rw [h]
    exact ih _ _

/-- `roundtrip_ecall_noninterference` without the clause `aux` of `LowEquiv` on both sides. The two
    states may have different values in `mscratch`, in the S-mode trap CSRs and in the counters, and
    user mode learns nothing about them, also not through a syscall. -/
theorem roundtrip_ecall_noninterference_any_aux (n : Nat) (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (hPmp2 : stage1PmpActive s2)
    (hLow : LowEquiv s1 { s2 with aux := s1.aux })
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR)
    (hPad : releasesPadWithin n s1 = true → s1.mem VAULT_OTP_ADDR = s2.mem VAULT_OTP_ADDR) :
    LowEquiv (runMicrokernel n s1) { runMicrokernel n s2 with aux := (runMicrokernel n s1).aux } := by
  have h := roundtrip_ecall_noninterference n s1 { s2 with aux := s1.aux } hPmp1 hPmp2 hLow hCaps hPad
  obtain ⟨a', hr⟩ := runMicrokernel_aux n s2 s1.aux
  rw [hr] at h
  exact { h with aux := rfl }

/-- What one syscall can release, for two states that agree outside the vault and have the same
    capability mask but possibly different pad bytes. Without a release the results agree outside the
    vault. With a release they agree outside the vault in everything but `a0`, the two values of `a0`
    differ by exactly `pad1 ^^^ pad2`, and both pad bytes are zero afterwards. -/
theorem ecall_releases_only_the_pad (s1 s2 : SecureState) (hLow : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR) (hPending : ecallPending s1 = true) :
    let t1 := handleEcallModel s1
    let t2 := handleEcallModel s2
    (releasesPad s1 = false → LowEquiv t1 t2) ∧
    (releasesPad s1 = true →
      LowEquiv (writeRegSecure t1 10#5 0#64) (writeRegSecure t2 10#5 0#64) ∧
      readRegSecure t1 10#5 ^^^ readRegSecure t2 10#5 =
        (s1.mem VAULT_OTP_ADDR ^^^ s2.mem VAULT_OTP_ADDR).zeroExtend 64 ∧
      t1.mem VAULT_OTP_ADDR = 0#8 ∧ t2.mem VAULT_OTP_ADDR = 0#8) := by
  dsimp only
  constructor
  · intro hNo
    refine handleEcallModel_preserves_LowEquiv hLow hCaps (fun hOut => ?_)
    simp [releasesPad, hPending, hOut] at hNo
  · intro hRel
    have hP := hPending
    simp only [releasesPad, ecallPending, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hRel hP
    have hOut1 : ecallOutcome s1 = .seal := hRel.2
    have hOut2 : ecallOutcome s2 = .seal := (ecallOutcome_eq_of_lowEquiv hLow hCaps).trans hOut1
    have hA0 : readRegSecure s2 10#5 = readRegSecure s1 10#5 := by
      unfold readRegSecure; rw [hLow.regs]
    rw [handleEcallModel_seal_eq s1 hP.1.1.1 hP.1.1.2 hOut1,
        handleEcallModel_seal_eq s2 (hLow.privMode.symm.trans hP.1.1.1)
          (hLow.mcause.symm.trans hP.1.1.2) hOut2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := lowEquiv_returnToUser (lowEquiv_writeVaultByte
          (lowEquiv_writeVaultByte hLow VAULT_CAP_ADDR (s1.mem VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL))
          VAULT_OTP_ADDR 0#8)
        (rfl : 0#64 = 0#64) (rfl : EcallOutcome.seal.cycles = EcallOutcome.seal.cycles)
      have hW : ∀ (s : SecureState) (v : BitVec 64) (c : Nat),
          writeRegSecure (returnToUser s v c) 10#5 0#64 = returnToUser s 0#64 c := by
        intro s v c
        simp only [returnToUser, writeRegSecure, show ((10#5 : BitVec 5) == 0#5) = false from rfl,
          show ((5#5 : BitVec 5) == 0#5) = false from rfl,
          show ((6#5 : BitVec 5) == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        congr 1
        funext k
        by_cases h10 : k = 10#5 <;> simp [h10]
      rw [hW, hW, ← hCaps]
      exact h0
    · have hRead : ∀ (s : SecureState) (v : BitVec 64) (c : Nat),
          readRegSecure (returnToUser s v c) 10#5 = v := by
        intro s v c
        simp [returnToUser, readRegSecure, writeRegSecure]
      rw [hRead, hRead, hA0]
      generalize readRegSecure s1 10#5 &&& 0xFF#64 = x
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      cases x.getLsbD i <;> cases (s1.mem VAULT_OTP_ADDR).getLsbD i <;>
        cases (s2.mem VAULT_OTP_ADDR).getLsbD i <;> rfl
    · rw [returnToUser_mem]; simp [writeByte]
    · rw [returnToUser_mem]; simp [writeByte]

/-- Once the pad byte has been released it is zero, and it stays zero for the rest of the run. -/
theorem pad_zero_after_release (n : Nat) (st : SecureState) (hPmp : stage1PmpActive st)
    (hRel : releasesPadWithin n st = true) : (runMicrokernel n st).mem VAULT_OTP_ADDR = 0#8 := by
  have hStay : ∀ (k : Nat) (s : SecureState), stage1PmpActive s → s.mem VAULT_OTP_ADDR = 0#8 →
      (runMicrokernel k s).mem VAULT_OTP_ADDR = 0#8 := by
    intro k
    induction k with
    | zero => intro s _ h; exact h
    | succ k ih =>
      intro s hP h
      refine ih _ (stepMicrokernel_preserves_stage1Pmp s hP) ?_
      rcases stepMicrokernel_vault s hP VAULT_OTP_ADDR (by decide) with h' | ⟨_, h'⟩ | ⟨h', _⟩
      · rw [h', h]
      · exact h'
      · exact absurd h' (by decide)
  induction n generalizing st with
  | zero => simp [releasesPadWithin] at hRel
  | succ k ih =>
    have hPmp' := stepMicrokernel_preserves_stage1Pmp st hPmp
    by_cases hNow : releasesPad st = true
    · refine hStay k _ hPmp' ?_
      simp only [releasesPad, Bool.and_eq_true, beq_iff_eq] at hNow
      have hP := hNow.1
      simp only [ecallPending, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hP
      have hNotU : (st.privMode == PRIV_U) = false := by rw [hP.1.1.1]; decide
      simp only [stepMicrokernel, hNotU, Bool.false_eq_true, ↓reduceIte, hNow.1]
      rw [handleEcallModel_seal_eq st hP.1.1.1 hP.1.1.2 hNow.2, returnToUser_mem]
      simp [writeByte]
    · refine ih _ hPmp' ?_
      simpa [releasesPadWithin, hNow] using hRel

/-- After a step that released the pad byte the mask lacks `CAP_OTP_SEAL`. -/
private theorem stepMicrokernel_revokes_seal (st : SecureState) (hRel : releasesPad st = true) :
    ((stepMicrokernel st).mem VAULT_CAP_ADDR &&& CAP_OTP_SEAL) = 0#8 := by
  simp only [releasesPad, Bool.and_eq_true, beq_iff_eq] at hRel
  have hP := hRel.1
  simp only [ecallPending, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hP
  have hNotU : (st.privMode == PRIV_U) = false := by rw [hP.1.1.1]; decide
  simp only [stepMicrokernel, hNotU, Bool.false_eq_true, ↓reduceIte, hRel.1]
  rw [handleEcallModel_seal_eq st hP.1.1.1 hP.1.1.2 hRel.2, returnToUser_mem]
  have hNe : (VAULT_CAP_ADDR == VAULT_OTP_ADDR) = false := by decide
  simp only [writeByte, hNe, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  rw [BitVec.and_assoc, show (~~~CAP_OTP_SEAL &&& CAP_OTP_SEAL) = 0#8 from by decide, BitVec.and_zero]

private theorem ecallOutcome_ne_seal (st : SecureState)
    (h : (st.mem VAULT_CAP_ADDR &&& CAP_OTP_SEAL) = 0#8) : ecallOutcome st ≠ .seal := by
  unfold ecallOutcome
  simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · split <;> simp
  · split <;> simp

private theorem runMicrokernel_no_new_cap (n : Nat) (st : SecureState) (hPmp : stage1PmpActive st)
    (cap : BitVec 8) (h : (st.mem VAULT_CAP_ADDR &&& cap) = 0#8) :
    ((runMicrokernel n st).mem VAULT_CAP_ADDR &&& cap) = 0#8 := by
  induction n generalizing st with
  | zero => exact h
  | succ k ih =>
    exact ih _ (stepMicrokernel_preserves_stage1Pmp st hPmp) (stepMicrokernel_no_new_cap st hPmp cap h)

/-- The pad byte is released at most once: after a step that released it, no later step does. -/
theorem otp_seal_only_once (n : Nat) (st : SecureState) (hPmp : stage1PmpActive st)
    (hRel : releasesPad st = true) : releasesPadWithin n (stepMicrokernel st) = false := by
  have hNone : ∀ (k : Nat) (s : SecureState), stage1PmpActive s →
      (s.mem VAULT_CAP_ADDR &&& CAP_OTP_SEAL) = 0#8 → releasesPadWithin k s = false := by
    intro k
    induction k with
    | zero => intro s _ _; rfl
    | succ k ih =>
      intro s hP h
      have hNow : releasesPad s = false := by simp [releasesPad, ecallOutcome_ne_seal s h]
      simp only [releasesPadWithin, hNow, Bool.false_or]
      exact ih _ (stepMicrokernel_preserves_stage1Pmp s hP) (stepMicrokernel_no_new_cap s hP _ h)
  exact hNone n _ (stepMicrokernel_preserves_stage1Pmp st hPmp) (stepMicrokernel_revokes_seal st hRel)

/-- A second `SYS_OTP_SEAL` call, at any later time, returns -1 and writes no memory. Without the
    revoked capability it would return the caller's plaintext byte, because the pad is zero by then. -/
theorem second_otp_seal_denied (n : Nat) (st : SecureState) (hPmp : stage1PmpActive st)
    (hRel : releasesPad st = true) :
    let later := runMicrokernel n (stepMicrokernel st)
    ecallPending later = true → readRegSecure later 17#5 = SYS_OTP_SEAL →
    readRegSecure (handleEcallModel later) 10#5 = -1#64 ∧ (handleEcallModel later).mem = later.mem := by
  dsimp only
  have hCap := runMicrokernel_no_new_cap n (stepMicrokernel st)
    (stepMicrokernel_preserves_stage1Pmp st hPmp) CAP_OTP_SEAL (stepMicrokernel_revokes_seal st hRel)
  generalize runMicrokernel n (stepMicrokernel st) = later at hCap
  intro hP hSys
  simp only [ecallPending, Bool.and_eq_true, beq_iff_eq] at hP
  have hOut : ecallOutcome later = .sealDenied := by
    simp [ecallOutcome, hSys, SYS_UART_PUTC, SYS_OTP_SEAL, hCap]
  have hEq : handleEcallModel later = returnToUser later (-1#64) EcallOutcome.sealDenied.cycles := by
    unfold handleEcallModel
    simp [hP.1.1.1, hP.1.1.2, hOut]
  rw [hEq]
  exact ⟨by simp [returnToUser, readRegSecure, writeRegSecure], returnToUser_mem _ _ _⟩

/-! ### Part 1.4: Two-Domain Context-Switch Scrubbing & Capability-Gated IPC Isolation -/

/-- Two-domain microkernel scheduling identifier. -/
inductive DomainId where
  | domA
  | domB
  deriving DecidableEq, Repr

/-- Two-domain capability-isolated microkernel state:
    - `active`: currently executing domain (`domA` or `domB`)
    - `cpuRegs`: live 32-entry physical CPU GPR bank (scrubbed to `0#64` on every context switch)
    - `regsA` / `regsB`: per-domain saved register banks
    - `memA` / `memB`: hardware-PMP-partitioned private memory spaces
    - `capsA` / `capsB`: immutable capability bitmasks (`CAP_IPC_SEND = 0x04`)
    - `ipcMailboxA` / `ipcMailboxB`: cross-domain IPC message slots -/
structure DomainState where
  active      : DomainId := .domA
  cpuRegs     : BitVec 5 → BitVec 64 := fun _ => 0#64
  regsA       : BitVec 5 → BitVec 64 := fun _ => 0#64
  regsB       : BitVec 5 → BitVec 64 := fun _ => 0#64
  memA        : BitVec 64 → BitVec 8 := fun _ => 0#8
  memB        : BitVec 64 → BitVec 8 := fun _ => 0#8
  capsA       : BitVec 8 := 0#8
  capsB       : BitVec 8 := 0#8
  ipcMailboxA : Option (BitVec 64) := none
  ipcMailboxB : Option (BitVec 64) := none

/-- Hardware context-switch scrub boundary: saves the outgoing domain's live GPRs into its
    private bank, unconditionally zeroes ALL 32 physical CPU GPRs (`cpuRegs := 0#64`) before
    entering the peer domain, and swaps `active`. -/
def ctxSwitchScrub (ds : DomainState) : DomainState :=
  match ds.active with
  | .domA =>
    { ds with
        active  := .domB
        regsA   := ds.cpuRegs
        cpuRegs := fun _ => 0#64 }
  | .domB =>
    { ds with
        active  := .domA
        regsB   := ds.cpuRegs
        cpuRegs := fun _ => 0#64 }

/-- Restore the active domain's saved GPR bank into `cpuRegs` after a clean context switch. -/
def ctxRestoreActive (ds : DomainState) : DomainState :=
  match ds.active with
  | .domA => { ds with cpuRegs := ds.regsA }
  | .domB => { ds with cpuRegs := ds.regsB }

/-- Capability-gated cross-domain IPC send: succeeds ONLY when the active sender holds
    `CAP_IPC_SEND (0x04)`; otherwise leaves the entire peer domain strictly unmodified. -/
def ipcSend (ds : DomainState) (msg : BitVec 64) (dstAddr : BitVec 64) (dstByte : BitVec 8) : DomainState :=
  match ds.active with
  | .domA =>
    if (ds.capsA &&& CAP_IPC_SEND) != 0#8 then
      { ds with ipcMailboxB := some msg, memB := writeByte ds.memB dstAddr dstByte }
    else
      ds
  | .domB =>
    if (ds.capsB &&& CAP_IPC_SEND) != 0#8 then
      { ds with ipcMailboxA := some msg, memA := writeByte ds.memA dstAddr dstByte }
    else
      ds

/-- Arbitrary Domain A operation vocabulary (private GPR mutation, private memory mutation,
    attempted cross-domain IPC send, and full scrubbed context-switch round-trip A → B(idle) → A
    or one-way scrubbed yield A → B). -/
inductive DomainAOp where
  | writeRegA   (r : BitVec 5) (v : BitVec 64)
  | writeMemA   (addr : BitVec 64) (b : BitVec 8)
  | tryIpcSend  (msg : BitVec 64) (dstAddr : BitVec 64) (dstByte : BitVec 8)
  | switchRoundTrip
  | yieldToB

/-- Execute a single Domain A operation (no-op if Domain A is no longer active). -/
def stepDomainA (op : DomainAOp) (ds : DomainState) : DomainState :=
  match ds.active with
  | .domB => ds
  | .domA =>
    match op with
    | .writeRegA r v =>
      let regs' := if r == 0#5 then ds.cpuRegs else fun k => if k == r then v else ds.cpuRegs k
      { ds with cpuRegs := regs', regsA := regs' }
    | .writeMemA addr b =>
      { ds with memA := writeByte ds.memA addr b }
    | .tryIpcSend msg dstAddr dstByte =>
      ipcSend ds msg dstAddr dstByte
    | .switchRoundTrip =>
      -- Full A → scrub all 32 GPRs → restore B (idle) → scrub all 32 GPRs → restore A
      ctxRestoreActive (ctxSwitchScrub (ctxRestoreActive (ctxSwitchScrub ds)))
    | .yieldToB =>
      ctxSwitchScrub ds

/-- Execute an arbitrary sequence of Domain A operations and context switches. -/
def runDomainAOps : List DomainAOp → DomainState → DomainState
  | [], ds => ds
  | op :: rest, ds => runDomainAOps rest (stepDomainA op ds)

/-- Theorem 5a (`ctxSwitchScrub_allRegsZero`): Every context switch unconditionally zeroes
    ALL 32 physical CPU GPRs (`x0..x31`) before entering the incoming domain. -/
theorem ctxSwitchScrub_allRegsZero (ds : DomainState) :
    (∀ r : BitVec 5, (ctxSwitchScrub ds).cpuRegs r = 0#64) ∧
    (List.range 32).all (fun i => (ctxSwitchScrub ds).cpuRegs (BitVec.ofNat 5 i) == 0#64) = true := by
  cases h : ds.active <;> simp [ctxSwitchScrub, h]

private theorem stepDomainA_preserves_domB (op : DomainAOp) (ds : DomainState)
    (hNoCap : (ds.capsA &&& CAP_IPC_SEND) = 0#8) :
    let ds' := stepDomainA op ds
    ds'.memB = ds.memB ∧
    ds'.regsB = ds.regsB ∧
    ds'.ipcMailboxB = ds.ipcMailboxB ∧
    ds'.capsA = ds.capsA ∧
    ds'.capsB = ds.capsB := by
  dsimp only
  unfold stepDomainA
  cases hAct : ds.active with
  | domB => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | domA =>
    cases op with
    | writeRegA r v => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | writeMemA addr b => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | tryIpcSend msg dstAddr dstByte =>
      have hCond : ((ds.capsA &&& CAP_IPC_SEND) != 0#8) = false := by simp [hNoCap]
      simp [ipcSend, hAct, hCond]
    | switchRoundTrip =>
      simp [ctxSwitchScrub, ctxRestoreActive, hAct]
    | yieldToB =>
      simp [ctxSwitchScrub, hAct]

/-- Theorem 5b (`two_domain_no_cap_noninterference`): Without `CAP_IPC_SEND (0x04)` in `capsA`,
    NO finite sequence of arbitrary Domain A register writes, memory writes, attempted IPC sends,
    or scrubbed context switches can EVER modify Domain B's memory (`memB`), register bank
    (`regsB`), IPC mailbox (`ipcMailboxB`), or capabilities (`capsB`). -/
theorem two_domain_no_cap_noninterference (ops : List DomainAOp) (ds : DomainState)
    (hNoCap : (ds.capsA &&& CAP_IPC_SEND) = 0#8) :
    let ds' := runDomainAOps ops ds
    ds'.memB = ds.memB ∧
    ds'.regsB = ds.regsB ∧
    ds'.ipcMailboxB = ds.ipcMailboxB ∧
    ds'.capsB = ds.capsB := by
  induction ops generalizing ds with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons op rest ih =>
    have h1 := stepDomainA_preserves_domB op ds hNoCap
    have hNoCap' : ((stepDomainA op ds).capsA &&& CAP_IPC_SEND) = 0#8 := by
      rw [h1.2.2.2.1]; exact hNoCap
    have h2 := ih (stepDomainA op ds) hNoCap'
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2.2⟩

/-- Combined Theorem 5 (`two_domain_ipc_isolation`): in the abstract scheduler `DomainState`, a
    context switch clears all registers, and without `CAP_IPC_SEND` Domain A changes nothing of
    Domain B. The two memories are separate by definition, so this says nothing about a ROM. -/
theorem two_domain_ipc_isolation :
    (∀ ds : DomainState, ∀ r : BitVec 5, (ctxSwitchScrub ds).cpuRegs r = 0#64) ∧
    (∀ (ops : List DomainAOp) (ds : DomainState),
      (ds.capsA &&& CAP_IPC_SEND) = 0#8 →
      (runDomainAOps ops ds).memB = ds.memB ∧
      (runDomainAOps ops ds).regsB = ds.regsB ∧
      (runDomainAOps ops ds).ipcMailboxB = ds.ipcMailboxB) :=
  ⟨fun ds => (ctxSwitchScrub_allRegsZero ds).1,
   fun ops ds hNoCap =>
     let h := two_domain_no_cap_noninterference ops ds hNoCap
     ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-! ### Part 2: Executable Stage-2 Microkernel Baseline & Superoptimized RV64GC ROMs -/

/-- Stage-2 U-mode microkernel test & adversarial payload placed at `0x8000_2000`
    (PMP2: `L|NAPOT|R|X`, 12 RV64GC instructions / 48 bytes):
    1. `SYS_OTP_SEAL` (`a7 = 2`, `a0 = 0x09`) → M-mode XORs with vault OTP key `0x5A` at
       `0x8000_1008`, zeroizes `0x8000_1008 := 0x00`, returns `a0 = 0x53 ('S')` via `mret`.
    2. `SYS_UART_PUTC` (`a7 = 1`, `a0 = 'S'`) → M-mode emits `'S'`, returns `a0 = 0`.
    3. `SYS_UART_PUTC` (`a0 = 'Y'`) → M-mode emits `'Y'`, returns `a0 = 0`.
    4. `SYS_UART_PUTC` (`a0 = 'S'`) → M-mode emits `'S'`, returns `a0 = 0`.
    5. Adversarial Vault read: `auipc a0, 0xFFFFF` (`0x8000_1024`) + `lb a1, -0x24(a0)`
       (`0x8000_1000`) → hardware PMP Load Access Fault (`mcause = 5`, `mtval = 0x8000_1000`). -/
def umodeMicrokernelPayload : List (BitVec 32) :=
  [ encAddi  a7 x0 2#12          -- 80002000: a7 = SYS_OTP_SEAL (2)
  , encAddi  a0 x0 0x009#12      -- 80002004: a0 = 0x09 (0x09 ^ 0x5A = 0x53 = 'S')
  , encEcall                     -- 80002008: ecall -> OTP seal & zeroize -> a0 = 'S'
  , encAddi  a7 x0 1#12          -- 8000200C: a7 = SYS_UART_PUTC (1)
  , encEcall                     -- 80002010: ecall -> emit 'S'
  , encAddi  a0 x0 0x059#12      -- 80002014: a0 = 'Y' (0x59)
  , encEcall                     -- 80002018: ecall -> emit 'Y'
  , encAddi  a0 x0 0x053#12      -- 8000201C: a0 = 'S' (0x53)
  , encEcall                     -- 80002020: ecall -> emit 'S'
  , encAuipc a0 0xFFFFF#20       -- 80002024: a0 = 0x8000_2024 - 0x1000 = 0x8000_1024
  , encLb    a1 a0 0xFDC#12      -- 80002028: lb a1, -0x24(a0) -> addr = 0x8000_1000 -> fault!
  , encJalBack4                  -- 8000202C: unreachable fallback loop
  ]

/-- Stage-2 Baseline Capability Microkernel ROM (98 M-mode instructions, 392 bytes, 157 cycles to WFI).
    Direct unoptimized lowering: independent vault slot materialization, independent `pmpaddr0..3`,
    byte-by-byte `pmpcfg0`, 5-register pre-`mret` scrub, 3-register syscall handler (`t0..t2`),
    and per-syscall `mret` epilogues. -/
def bootMicrokernelRom : List (BitVec 32) :=
  [ -- 0x00..0x08: Initialize Vault Canary 0xA5 at 0x8000_1000
    encAuipc a0 1#20                  -- 000: auipc a0, 1           (a0 = 0x8000_1000)
  , encAddi  a1 x0 0x0A5#12           -- 004: addi  a1, x0, 0xA5
  , encSb    a0 a1 0#12               -- 008: sb    a1, 0(a0)
    -- 0x0C..0x18: Initialize Vault OTP key 0x5A at 0x8000_1008
  , encAuipc a0 1#20                  -- 00C: auipc a0, 1           (a0 = 0x8000_100C)
  , encAddi  a0 a0 0xFFC#12           -- 010: addi  a0, a0, -4      (a0 = 0x8000_1008)
  , encAddi  a1 x0 0x05A#12           -- 014: addi  a1, x0, 0x5A
  , encSb    a0 a1 0#12               -- 018: sb    a1, 0(a0)
    -- 0x1C..0x28: Initialize Domain-0 capability mask 0x03 at 0x8000_1010
  , encAuipc a0 1#20                  -- 01C: auipc a0, 1           (a0 = 0x8000_101C)
  , encAddi  a0 a0 0xFF4#12           -- 020: addi  a0, a0, -12     (a0 = 0x8000_1010)
  , encAddi  a1 x0 0x003#12           -- 024: addi  a1, x0, 0x03
  , encSb    a0 a1 0#12               -- 028: sb    a1, 0(a0)
    -- 0x2C..0x34: Set mtvec -> trap_handler at 0x8000_00B8 (0x2C + 0x8C)
  , encAuipc t0 0#20                  -- 02C: auipc t0, 0
  , encAddi  t0 t0 0x08C#12           -- 030: addi  t0, t0, 0x8C    (t0 = 0x8000_00B8)
  , encCsrrw x0 t0 CSR_MTVEC          -- 034: csrrw x0, mtvec, t0
    -- 0x38..0x64: Configure pmpaddr0..pmpaddr3 independently
  , encLui   t0 0x20000#20            -- 038: lui   t0, 0x20000
  , encAddi  t0 t0 0x1FF#12           -- 03C: addi  t0, t0, 0x1FF   (PMP0: 0x2000_01FF)
  , encCsrrw x0 t0 CSR_PMPADDR0       -- 040: csrrw x0, pmpaddr0, t0
  , encLui   t0 0x20000#20            -- 044: lui   t0, 0x20000
  , encAddi  t0 t0 0x5FF#12           -- 048: addi  t0, t0, 0x5FF   (PMP1: 0x2000_05FF)
  , encCsrrw x0 t0 CSR_PMPADDR1       -- 04C: csrrw x0, pmpaddr1, t0
  , encLui   t0 0x20001#20            -- 050: lui   t0, 0x20001
  , encAddi  t0 t0 0x9FF#12           -- 054: addi  t0, t0, -0x601  (PMP2: 0x2000_09FF)
  , encCsrrw x0 t0 CSR_PMPADDR2       -- 058: csrrw x0, pmpaddr2, t0
  , encLui   t0 0x20001#20            -- 05C: lui   t0, 0x20001
  , encAddi  t0 t0 0xDFF#12           -- 060: addi  t0, t0, -0x201  (PMP3: 0x2000_0DFF)
  , encCsrrw x0 t0 CSR_PMPADDR3       -- 064: csrrw x0, pmpaddr3, t0
    -- 0x68..0x84: Assemble pmpcfg0 = 0x0000_0000_9B9D_1818 byte-by-byte
  , encAddi  t1 x0 0x09B#12           -- 068: addi  t1, x0, 0x9B
  , encSlli  t1 t1 8#6                -- 06C: slli  t1, t1, 8
  , encOri   t1 t1 0x09D#12           -- 070: ori   t1, t1, 0x9D
  , encSlli  t1 t1 8#6                -- 074: slli  t1, t1, 8
  , encOri   t1 t1 0x018#12           -- 078: ori   t1, t1, 0x18
  , encSlli  t1 t1 8#6                -- 07C: slli  t1, t1, 8
  , encOri   t1 t1 0x018#12           -- 080: ori   t1, t1, 0x18
  , encCsrrw x0 t1 CSR_PMPCFG0        -- 084: csrrw x0, pmpcfg0, t1
    -- 0x88..0x90: Set mepc = 0x8000_2000
  , encAuipc t0 2#20                  -- 088: auipc t0, 2           (t0 = 0x8000_2088)
  , encAddi  t0 t0 0xF78#12           -- 08C: addi  t0, t0, -0x88   (t0 = 0x8000_2000)
  , encCsrrw x0 t0 CSR_MEPC           -- 090: csrrw x0, mepc, t0
    -- 0x94..0x9C: Clear mstatus.MPP -> U-mode (00)
  , encAddi  t2 x0 3#12               -- 094: addi  t2, x0, 3
  , encSlli  t2 t2 11#6               -- 098: slli  t2, t2, 11      (t2 = 0x1800)
  , encCsrrc x0 t2 CSR_MSTATUS        -- 09C: csrrc x0, mstatus, t2
    -- 0xA0..0xB0: Scrub all 5 dirty GPRs (t0..t2, a0..a1) -> 0
  , encAddi  t0 x0 0#12               -- 0A0: addi  t0, x0, 0
  , encAddi  t1 x0 0#12               -- 0A4: addi  t1, x0, 0
  , encAddi  t2 x0 0#12               -- 0A8: addi  t2, x0, 0
  , encAddi  a0 x0 0#12               -- 0AC: addi  a0, x0, 0
  , encAddi  a1 x0 0#12               -- 0B0: addi  a1, x0, 0
    -- 0xB4: Enter untrusted U-mode
  , encMret                           -- 0B4: mret
    -- 0xB8..0x184: M-mode Trap & Capability Syscall Handler
  , encCsrrs t0 x0 CSR_MCAUSE         -- 0B8: csrrs t0, mcause, x0
  , encAddi  t1 x0 8#12               -- 0BC: addi  t1, x0, 8       (CAUSE_ECALL_U)
  , encBne   t0 t1 148#13             -- 0C0: bne   t0, t1, +148    (-> 0x154 check_fault)
    -- Advance mepc := mepc + 4
  , encCsrrs t0 x0 CSR_MEPC           -- 0C4: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12               -- 0C8: addi  t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC           -- 0CC: csrrw x0, mepc, t0
    -- Load Vault base 0x8000_1000 & Domain-0 capability mask from 0x8000_1010
  , encAuipc t0 1#20                  -- 0D0: auipc t0, 1           (t0 = 0x8000_10D0)
  , encAddi  t0 t0 0xF30#12           -- 0D4: addi  t0, t0, -0xD0   (t0 = 0x8000_1000)
  , encLbu   t2 t0 16#12              -- 0D8: lbu   t2, 16(t0)      (caps = mem[0x8000_1010])
    -- Dispatch SYS_UART_PUTC (a7 == 1)
  , encAddi  t1 x0 1#12               -- 0DC: addi  t1, x0, 1
  , encBne   a7 t1 40#13              -- 0E0: bne   a7, t1, +40     (-> 0x108 check_otp)
  , encAndi  t1 t2 1#12               -- 0E4: andi  t1, t2, 1       (CAP_UART_PUTC)
  , encBeq   t1 x0 88#13              -- 0E8: beq   t1, x0, +88     (-> 0x140 eperm)
  , encLui   t1 0x10000#20            -- 0EC: lui   t1, 0x10000     (UART0_BASE)
  , encSb    t1 a0 0#12               -- 0F0: sb    a0, 0(t1)
  , encAddi  a0 x0 0#12               -- 0F4: addi  a0, x0, 0
  , encAddi  t0 x0 0#12               -- 0F8: scrub t0
  , encAddi  t1 x0 0#12               -- 0FC: scrub t1
  , encAddi  t2 x0 0#12               -- 100: scrub t2
  , encMret                           -- 104: mret
    -- check_otp (0x108): Dispatch SYS_OTP_SEAL (a7 == 2)
  , encAddi  t1 x0 2#12               -- 108: addi  t1, x0, 2
  , encBne   a7 t1 52#13              -- 10C: bne   a7, t1, +52     (-> 0x140 eperm)
  , encAndi  t1 t2 2#12               -- 110: andi  t1, t2, 2       (CAP_OTP_SEAL)
  , encBeq   t1 x0 44#13              -- 114: beq   t1, x0, +44     (-> 0x140 eperm)
  , encAndi  t1 t2 0xFFD#12           -- 118: andi  t1, t2, -3      (remove CAP_OTP_SEAL)
  , encSb    t0 t1 16#12              -- 11C: sb    t1, 16(t0)      (the pad can be used once)
  , encLbu   t1 t0 8#12               -- 120: lbu   t1, 8(t0)       (OTP key = mem[0x8000_1008])
  , encSb    t0 x0 8#12               -- 124: sb    x0, 8(t0)       (ZEROIZE mem[0x8000_1008]!)
  , encAndi  a0 a0 0x0FF#12           -- 128: andi  a0, a0, 0xFF
  , encXor   a0 a0 t1                 -- 12C: xor   a0, a0, t1
  , encAddi  t0 x0 0#12               -- 130: scrub t0
  , encAddi  t1 x0 0#12               -- 134: scrub t1
  , encAddi  t2 x0 0#12               -- 138: scrub t2
  , encMret                           -- 13C: mret
    -- eperm (0x140): Denied / unknown syscall
  , encAddi  a0 x0 0xFFF#12           -- 140: addi  a0, x0, -1      (EPERM)
  , encAddi  t0 x0 0#12               -- 144: scrub t0
  , encAddi  t1 x0 0#12               -- 148: scrub t1
  , encAddi  t2 x0 0#12               -- 14C: scrub t2
  , encMret                           -- 150: mret
    -- check_fault (0x154): Verify mcause == 5, emit "_OK\n", halt
  , encAddi  t1 x0 5#12               -- 154: addi  t1, x0, 5       (CAUSE_LOAD_FAULT)
  , encBne   t0 t1 40#13              -- 158: bne   t0, t1, +40     (-> 0x180 halt_loop)
  , encLui   a0 0x10000#20            -- 15C: lui   a0, 0x10000     (UART0_BASE)
  , encAddi  a1 x0 0x05F#12           -- 160: addi  a1, x0, '_'
  , encSb    a0 a1 0#12               -- 164: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04F#12           -- 168: addi  a1, x0, 'O'
  , encSb    a0 a1 0#12               -- 16C: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04B#12           -- 170: addi  a1, x0, 'K'
  , encSb    a0 a1 0#12               -- 174: sb    a1, 0(a0)
  , encAddi  a1 x0 0x00A#12           -- 178: addi  a1, x0, '\n'
  , encSb    a0 a1 0#12               -- 17C: sb    a1, 0(a0)
    -- halt_loop (0x180)
  , encWfi                            -- 180: wfi
  , encJalBack4                       -- 184: jal   x0, -4
  ]

/-- Stage-2 Superoptimized Capability Microkernel ROM (75 M-mode instructions, 300 bytes,
    131 cycles to WFI — `-23.5%` smaller (`-23` insns / `-92` B) and `-16.6%` faster (`-26` cycles)):
    1. Reset-PC `AUIPC` fusion for `mepc = 0x8000_2000` & shared Vault pointer `0x8000_1008`
       initializing all 3 vault slots at `-8`, `0`, `+8` in one base.
    2. Shared-base incremental `pmpaddr0..3` (`+0x400` stepping).
    3. Half-shifted `pmpcfg0` (`0x4DCE_8C0C <<< 1`) + zero-cost `CSRRC mstatus.MPP` reuse.
    4. Tight 2-register boot allocation (`t0`, `t1`) cutting pre-`mret` scrub from 5 to 2 insns.
    5. Zero-extra-register `mcause - 8` / `(mcause - 8) + 3 = mcause - 5` trap discrimination.
    6. Direct PC-relative `AUIPC` Vault offsets (`-0x7C` caps, `-0x84` OTP) eliminating base `ADDI`.
    7. Tight 2-register (`t0`, `t1`) syscall handler never touching `t2`, with `t1 == 0` proven on
       the hot `SYS_UART_PUTC` fall-through path and shared minimal `mret` epilogue. -/
def bootMicrokernelSuperoptRom : List (BitVec 32) :=
  [ -- 0x00..0x04: Set mepc = 0x8000_2000 directly from reset PC
    encAuipc t0 2#20                  -- 000: auipc t0, 2           (t0 = 0x8000_2000)
  , encCsrrw x0 t0 CSR_MEPC           -- 004: csrrw x0, mepc, t0
    -- 0x08..0x20: Shared Vault pointer 0x8000_1008 initializes canary(-8), OTP(0), caps(+8)
  , encAuipc t0 1#20                  -- 008: auipc t0, 1           (t0 = 0x8000_1008)
  , encAddi  t1 x0 0x0A5#12           -- 00C: addi  t1, x0, 0xA5
  , encSb    t0 t1 0xFF8#12           -- 010: sb    t1, -8(t0)      (mem[0x8000_1000] = 0xA5)
  , encAddi  t1 x0 0x05A#12           -- 014: addi  t1, x0, 0x5A
  , encSb    t0 t1 0#12               -- 018: sb    t1, 0(t0)       (mem[0x8000_1008] = 0x5A)
  , encAddi  t1 x0 0x003#12           -- 01C: addi  t1, x0, 0x03
  , encSb    t0 t1 8#12               -- 020: sb    t1, 8(t0)       (mem[0x8000_1010] = 0x03)
    -- 0x24..0x2C: Set mtvec -> trap_handler at 0x8000_0074 (0x24 + 0x50)
  , encAuipc t0 0#20                  -- 024: auipc t0, 0
  , encAddi  t0 t0 0x050#12           -- 028: addi  t0, t0, 0x50    (t0 = 0x8000_0074)
  , encCsrrw x0 t0 CSR_MTVEC          -- 02C: csrrw x0, mtvec, t0
    -- 0x30..0x50: Shared-base incremental pmpaddr0..3 (+0x400 steps)
  , encLui   t0 0x20000#20            -- 030: lui   t0, 0x20000
  , encAddi  t0 t0 0x1FF#12           -- 034: addi  t0, t0, 0x1FF   (PMP0: 0x2000_01FF)
  , encCsrrw x0 t0 CSR_PMPADDR0       -- 038: csrrw x0, pmpaddr0, t0
  , encAddi  t0 t0 0x400#12           -- 03C: addi  t0, t0, 0x400   (PMP1: 0x2000_05FF)
  , encCsrrw x0 t0 CSR_PMPADDR1       -- 040: csrrw x0, pmpaddr1, t0
  , encAddi  t0 t0 0x400#12           -- 044: addi  t0, t0, 0x400   (PMP2: 0x2000_09FF)
  , encCsrrw x0 t0 CSR_PMPADDR2       -- 048: csrrw x0, pmpaddr2, t0
  , encAddi  t0 t0 0x400#12           -- 04C: addi  t0, t0, 0x400   (PMP3: 0x2000_0DFF)
  , encCsrrw x0 t0 CSR_PMPADDR3       -- 050: csrrw x0, pmpaddr3, t0
    -- 0x54..0x64: Half-shift pmpcfg0 + CSRRC mstatus.MPP reuse
  , encLui   t0 0x4DCE9#20            -- 054: lui   t0, 0x4DCE9
  , encAddi  t0 t0 0xC0C#12           -- 058: addi  t0, t0, -1012
  , encSlli  t0 t0 1#6                -- 05C: slli  t0, t0, 1       (0x0000_0000_9B9D_1818)
  , encCsrrw x0 t0 CSR_PMPCFG0        -- 060: csrrw x0, pmpcfg0, t0
  , encCsrrc x0 t0 CSR_MSTATUS        -- 064: csrrc x0, mstatus, t0
    -- 0x68..0x6C: Scrub the only 2 dirty GPRs (t0, t1) -> 0
  , encAddi  t0 x0 0#12               -- 068: addi  t0, x0, 0
  , encAddi  t1 x0 0#12               -- 06C: addi  t1, x0, 0
    -- 0x70: Enter untrusted U-mode
  , encMret                           -- 070: mret
    -- 0x74..0x128: Superopt M-mode Trap & Capability Syscall Handler (2-reg t0/t1, shared epilogue)
  , encCsrrs t0 x0 CSR_MCAUSE         -- 074: csrrs t0, mcause, x0
  , encAddi  t0 t0 0xFF8#12           -- 078: addi  t0, t0, -8      (0 iff ECALL_U, -3 iff LOAD_FAULT)
  , encBne   t0 x0 124#13             -- 07C: bne   t0, x0, +124    (-> 0xF8 check_fault)
    -- Advance mepc := mepc + 4
  , encCsrrs t0 x0 CSR_MEPC           -- 080: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12               -- 084: addi  t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC           -- 088: csrrw x0, mepc, t0
    -- Direct PC-relative Vault pointer (0x8000_108C) + compact a7 dispatch
  , encAuipc t0 1#20                  -- 08C: auipc t0, 1           (t0 = 0x8000_108C)
  , encAddi  t1 a7 0xFFF#12           -- 090: addi  t1, a7, -1      (0 iff UART, 1 iff OTP)
  , encBne   t1 x0 36#13              -- 094: bne   t1, x0, +36     (-> 0xB8 check_otp)
    -- Hot path: SYS_UART_PUTC (t1 is already 0, t2 untouched; falls straight into ecall_ret_t0!)
  , encLbu   t0 t0 0xF84#12           -- 098: lbu   t0, -0x7C(t0)   (caps = mem[0x8000_1010])
  , encAndi  t0 t0 1#12               -- 09C: andi  t0, t0, 1       (CAP_UART_PUTC)
  , encBeq   t0 x0 80#13              -- 0A0: beq   t0, x0, +80     (-> 0xF0 eperm)
  , encLui   t0 0x10000#20            -- 0A4: lui   t0, 0x10000     (UART0_BASE)
  , encSb    t0 a0 0#12               -- 0A8: sb    a0, 0(t0)
  , encAddi  a0 x0 0#12               -- 0AC: addi  a0, x0, 0
    -- ecall_ret_t0 (0xB0): Shared minimal mret epilogue (t1 already 0, t2 never touched)
  , encAddi  t0 x0 0#12               -- 0B0: scrub t0
  , encMret                           -- 0B4: mret
    -- check_otp (0xB8): SYS_OTP_SEAL (t0 = 0x8000_108C, t1 = a7 - 1)
  , encAddi  t1 t1 0xFFF#12           -- 0B8: addi  t1, t1, -1      (0 iff SYS_OTP_SEAL)
  , encBne   t1 x0 52#13              -- 0BC: bne   t1, x0, +52     (-> 0xF0 eperm)
  , encLbu   t1 t0 0xF84#12           -- 0C0: lbu   t1, -0x7C(t0)   (caps = mem[0x8000_1010])
  , encAndi  t1 t1 2#12               -- 0C4: andi  t1, t1, 2       (CAP_OTP_SEAL)
  , encBeq   t1 x0 40#13              -- 0C8: beq   t1, x0, +40     (-> 0xF0 eperm)
  , encLbu   t1 t0 0xF84#12           -- 0CC: lbu   t1, -0x7C(t0)   (caps again)
  , encAndi  t1 t1 0xFFD#12           -- 0D0: andi  t1, t1, -3      (remove CAP_OTP_SEAL)
  , encSb    t0 t1 0xF84#12           -- 0D4: sb    t1, -0x7C(t0)   (the pad can be used once)
  , encLbu   t1 t0 0xF7C#12           -- 0D8: lbu   t1, -0x84(t0)   (OTP = mem[0x8000_1008])
  , encSb    t0 x0 0xF7C#12           -- 0DC: sb    x0, -0x84(t0)   (ZEROIZE mem[0x8000_1008]!)
  , encAndi  a0 a0 0x0FF#12           -- 0E0: andi  a0, a0, 0xFF
  , encXor   a0 a0 t1                 -- 0E4: xor   a0, a0, t1
    -- ecall_scrub_t1 (0xE8): Scrub t1 (destroys OTP key residue) & jump to ecall_ret_t0
  , encAddi  t1 x0 0#12               -- 0E8: scrub t1
  , encJal   x0 (-60#21)              -- 0EC: jal   x0, -60         (-> 0xB0 ecall_ret_t0)
    -- eperm (0xF0): Denied / unknown syscall
  , encAddi  a0 x0 0xFFF#12           -- 0F0: addi  a0, x0, -1      (EPERM)
  , encJal   x0 (-12#21)              -- 0F4: jal   x0, -12         (-> 0xE8 ecall_scrub_t1)
    -- check_fault (0xF8): t0 already holds (mcause - 8)
  , encAddi  t0 t0 3#12               -- 0F8: addi  t0, t0, 3       (mcause - 5)
  , encBne   t0 x0 40#13              -- 0FC: bne   t0, x0, +40     (-> 0x124 halt_loop)
  , encLui   a0 0x10000#20            -- 100: lui   a0, 0x10000     (UART0_BASE)
  , encAddi  a1 x0 0x05F#12           -- 104: addi  a1, x0, '_'
  , encSb    a0 a1 0#12               -- 108: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04F#12           -- 10C: addi  a1, x0, 'O'
  , encSb    a0 a1 0#12               -- 110: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04B#12           -- 114: addi  a1, x0, 'K'
  , encSb    a0 a1 0#12               -- 118: sb    a1, 0(a0)
  , encAddi  a1 x0 0x00A#12           -- 11C: addi  a1, x0, '\n'
  , encSb    a0 a1 0#12               -- 120: sb    a1, 0(a0)
    -- halt_loop (0x124)
  , encWfi                            -- 124: wfi
  , encJalBack4                       -- 128: jal   x0, -4
  ]

/-! ### Part 2.1: Stage-2 Microkernel Observable Contract & Pure Kernel Verification -/

/-- Expected NS16550A UART0 output for Stage-2 microkernel: ASCII `"SYS_OK\n"`. -/
def expectedUartSysOk : List (BitVec 8) :=
  [0x53#8, 0x59#8, 0x53#8, 0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8]

/-- Observable architectural, capability-vault, and hardware-trap projection of Stage-2 `SecureState`. -/
structure MicrokernelObservable where
  uartTx       : List (BitVec 8)
  pmpcfg0      : BitVec 64
  pmpaddr0     : BitVec 64
  pmpaddr1     : BitVec 64
  pmpaddr2     : BitVec 64
  pmpaddr3     : BitVec 64
  mcause       : BitVec 64
  mtval        : BitVec 64
  mepc         : BitVec 64
  privMode     : BitVec 2
  vaultCanary  : BitVec 8
  vaultOtpSlot : BitVec 8
  vaultCapMask : BitVec 8
  halted       : Bool
  trapped      : Bool
  deriving DecidableEq, Repr

def observeMicrokernel (st : SecureState) : MicrokernelObservable :=
  { uartTx       := st.uartTx
  , pmpcfg0      := st.pmpcfg0
  , pmpaddr0     := st.pmpaddr0
  , pmpaddr1     := st.pmpaddr1
  , pmpaddr2     := st.pmpaddr2
  , pmpaddr3     := st.pmpaddr3
  , mcause       := st.mcause
  , mtval        := st.mtval
  , mepc         := st.mepc
  , privMode     := st.privMode
  , vaultCanary  := st.mem VAULT_CANARY_ADDR
  , vaultOtpSlot := st.mem VAULT_OTP_ADDR
  , vaultCapMask := st.mem VAULT_CAP_ADDR
  , halted       := st.halted
  , trapped      := st.trapped }

/-- Exact expected post-syscall/post-fault Stage-2 microkernel state:
    `"SYS_OK\n"` on UART0, Stage-1 locked PMP active, `mcause = 5`, `mtval = 0x8000_1000`,
    `mepc = 0x8000_2028`, canary `0xA5` intact, OTP slot `0x8000_1008` zeroized (`0x00`),
    capability mask `0x01` (the seal capability is used up), and halted cleanly via `WFI`. -/
def expectedMicrokernelObs : MicrokernelObservable :=
  { uartTx       := expectedUartSysOk
  , pmpcfg0      := STAGE1_PMPCFG0
  , pmpaddr0     := STAGE1_PMPADDR0
  , pmpaddr1     := STAGE1_PMPADDR1
  , pmpaddr2     := STAGE1_PMPADDR2
  , pmpaddr3     := STAGE1_PMPADDR3
  , mcause       := CAUSE_LOAD_FAULT
  , mtval        := VAULT_CANARY_ADDR
  , mepc         := UCODE_BASE + 0x28#64
  , privMode     := PRIV_M
  , vaultCanary  := 0xA5#8
  , vaultOtpSlot := 0x00#8
  , vaultCapMask := 0x01#8
  , halted       := true
  , trapped      := false }

/-- Step `fuel` cycles, asserting at EVERY `M → U` transition (`mret`) that all M-mode scratch
    GPRs (`t0 = x5`, `t1 = x6`, `t2 = x7`) are zeroed (`0#64`), and counting `M → U` returns. -/
def verifyMicrokernelTrace : Nat → SecureState → Bool → Nat → (Bool × Nat × SecureState)
  | 0, st, ok, mToUCount => (ok, mToUCount, st)
  | n + 1, st, ok, mToUCount =>
    let st' := stepSecure st
    if st.privMode == PRIV_M && st'.privMode == PRIV_U then
      let scrubbed :=
        readRegSecure st' 5#5 == 0#64 &&
        readRegSecure st' 6#5 == 0#64 &&
        readRegSecure st' 7#5 == 0#64
      verifyMicrokernelTrace n st' (ok && scrubbed) (mToUCount + 1)
    else
      verifyMicrokernelTrace n st' ok mToUCount

/-- Exact bridge lemma: the final state returned by `verifyMicrokernelTrace` is definitionally
    equal to `runSecure fuel st`. -/
theorem verifyMicrokernelTrace_state (n : Nat) (st : SecureState) (ok : Bool) (c : Nat) :
    (verifyMicrokernelTrace n st ok c).2.2 = runSecure n st := by
  induction n generalizing st ok c with
  | zero => rfl
  | succ k ih =>
    unfold verifyMicrokernelTrace runSecure
    dsimp only
    split
    · exact ih (stepSecure st) _ _
    · exact ih (stepSecure st) _ _

/-- The boot run with the shipped user program `umodeMicrokernelPayload`:
    (1) First U-mode entry is at `0x8000_2000` with `allRegsZero`, Stage-1 locked 4-entry PMP
        active, and Vault initialized (`0xA5`, `0x5A`, `0x03`);
    (2) EVERY `M → U` transition across all 165 cycles (boot `mret` + 4 syscall `mret` returns = 5)
        has M-mode scratch registers `t0 = t1 = t2 = 0#64`;
    (3) Final halted state equals `expectedMicrokernelObs` (`"SYS_OK\n"`, OTP slot zeroized `0x00`,
        canary `0xA5` intact, `mcause = 5`, `mtval = 0x8000_1000`).

    This program only makes calls that are allowed. A ROM without any capability check passes, and so
    does a ROM that returns a vault byte instead of -1 (`stripped_rom_rejected`,
    `backdoor_rom_rejected`). `passesSyscallProbes` tests the refusals. -/
def passesMicrokernelBootRun (mRom : List (BitVec 32)) : Bool :=
  let init := mkSecureState mRom umodeMicrokernelPayload
  match BootProof.findUmodeEntry 50 init with
  | none => false
  | some uEntry =>
    let traceRes := verifyMicrokernelTrace 165 init true 0
    uEntry.pc == UCODE_BASE &&
    allRegsZero uEntry &&
    uEntry.pmpcfg0 == STAGE1_PMPCFG0 &&
    uEntry.pmpaddr0 == STAGE1_PMPADDR0 &&
    uEntry.pmpaddr1 == STAGE1_PMPADDR1 &&
    uEntry.pmpaddr2 == STAGE1_PMPADDR2 &&
    uEntry.pmpaddr3 == STAGE1_PMPADDR3 &&
    uEntry.mem VAULT_CANARY_ADDR == 0xA5#8 &&
    uEntry.mem VAULT_OTP_ADDR == 0x5A#8 &&
    uEntry.mem VAULT_CAP_ADDR == 0x03#8 &&
    traceRes.1 &&
    traceRes.2.1 == 5 &&
    observeMicrokernel traceRes.2.2 == expectedMicrokernelObs

/-- Run until the next return to user mode, for at most `n` cycles. -/
def runToUser : Nat → SecureState → Option SecureState
  | 0, _ => none
  | n + 1, st =>
    let st' := stepSecure st
    if st'.privMode == PRIV_U then some st' else runToUser n st'

/-- Caller registers of a probe: `a7 = sys`, `a0 = arg`, and a different nonzero value in every other
    register, so that a register the handler should not change, or should clear, is noticed. -/
def probeRegs (sys arg : BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64
  else if r == 10#5 then arg
  else if r == 17#5 then sys
  else 0xD1B7#16 ++ 0x5A5A5A5A5A5#43 ++ r

/-- `got` agrees with the state that `handleEcallModel` prescribes (`want`) in the registers, `pc`,
    UART output, the vault bytes in use and the byte behind the pad, the PMP and `mtvec`. `t2` may also
    be zero, because the baseline ROM clears it. The cycle counter is not compared. Neither is user
    memory: `PROBE_PMPCFG0` makes a handler that writes there fail. -/
def matchesEcallModel (want got : SecureState) : Bool :=
  got.pc == want.pc && got.uartTx == want.uartTx &&
  ((List.range 32).all fun i =>
    let r := BitVec.ofNat 5 i
    got.regs r == want.regs r || (r == 7#5 && got.regs r == 0#64)) &&
  got.mem VAULT_CANARY_ADDR == want.mem VAULT_CANARY_ADDR &&
  got.mem VAULT_OTP_ADDR == want.mem VAULT_OTP_ADDR &&
  got.mem (VAULT_OTP_ADDR + 1#64) == want.mem (VAULT_OTP_ADDR + 1#64) &&
  got.mem VAULT_CAP_ADDR == want.mem VAULT_CAP_ADDR &&
  got.pmpcfg0 == want.pmpcfg0 && got.pmpaddr0 == want.pmpaddr0 && got.pmpaddr1 == want.pmpaddr1 &&
  got.pmpaddr2 == want.pmpaddr2 && got.pmpaddr3 == want.pmpaddr3 && got.mtvec == want.mtvec &&
  !got.halted && !got.trapped

/-- Offset in the user program, behind the shipped one, where the probes put their `ecall`. -/
def PROBE_ECALL_OFFSET : BitVec 64 := 0x34#64

/-- The Stage-1 PMP, but with user data memory (entry 3) read-only. The entry is locked, so it binds
    machine mode too: under this PMP a handler that stores to user data memory traps instead of
    returning. No syscall writes there, and user mode can read no other memory that the handler could
    write to. -/
def PROBE_PMPCFG0 : BitVec 64 := STAGE1_PMPCFG0 &&& ~~~0x02000000#64

/-- Make the calls `(a7, a0)` one after the other from user state `user`, always with the `ecall` at
    `PROBE_ECALL_OFFSET`. Each of them must reach the handler, and return to user mode within 39 cycles
    in the state that `handleEcallModel` prescribes. -/
def syscallsMatchModel : List (BitVec 64 × BitVec 64) → SecureState → Bool
  | [], _ => true
  | (sys, arg) :: rest, user =>
    let entry := stepSecure
      { user with pc := UCODE_BASE + PROBE_ECALL_OFFSET, regs := probeRegs sys arg }
    ecallPending entry &&
    match runToUser 39 entry with
    | none => false
    | some got => matchesEcallModel (handleEcallModel entry) got && syscallsMatchModel rest got

/-- The probes: a capability mask, and the calls `(a7, a0)` to make with it.
    - Every mask bit except `CAP_UART_PUTC`: `SYS_UART_PUTC` is refused.
    - Every mask bit except `CAP_OTP_SEAL`: `SYS_OTP_SEAL` is refused while the pad is unused. The
      last call of the last probe does not replace this one: there the pad is zero, and a ROM that
      refuses because of the pad and never looks at the mask would pass (`wrong_slot_rom_rejected`).
    - Both capabilities, and numbers that are not syscalls: `0`, `3`, and two that a comparison of the
      low bits only would take for 1 and 2.
    - All mask bits set. `SYS_UART_PUTC` is served while the pad is unused. In the boot run the pad is
      already zero at that point, and a ROM that returns the pad byte passes
      (`putc_leak_rom_rejected`). Then `SYS_OTP_SEAL` twice: the first call clears only
      `CAP_OTP_SEAL`, so the second one is refused although every other bit is set. -/
def syscallProbes : List (BitVec 8 × List (BitVec 64 × BitVec 64)) :=
  [ (0xFE#8, [(SYS_UART_PUTC, 0x43#64)])
  , (0xFD#8, [(SYS_OTP_SEAL, 0x42#64)])
  , (0x03#8, [(0#64, 0x44#64), (SYS_IPC_SEND, 0x44#64)])
  , (0x03#8, [(0x100000001#64, 0x45#64), (0x8000000000000002#64, 0x45#64)])
  , (0xFF#8, [(SYS_UART_PUTC, 0xFFFFFFFFFFFFFF47#64), (SYS_OTP_SEAL, 0xFFFFFFFFFFFFFFFF#64),
      (SYS_OTP_SEAL, 0x09#64)]) ]

/-- The pad byte in the probes. It is not the byte that the boot code writes, so that a ROM with a
    built-in pad is noticed, and its top bit is set, so that a sign-extending load is. -/
def PROBE_PAD : BitVec 8 := 0xE7#8

/-- One element of `syscallProbes`, from user state `user`. User data memory becomes read-only, and
    memory gets the capability mask, a new pad byte, a nonzero byte behind the pad, and an `ecall`
    instruction (`0x00000073`; the memory there is zero). -/
def passesProbe (user : SecureState) (probe : BitVec 8 × List (BitVec 64 × BitVec 64)) : Bool :=
  syscallsMatchModel probe.2
    { user with
      pmpcfg0 := PROBE_PMPCFG0
      mem := writeByte
        (writeByte
          (writeByte (writeByte user.mem VAULT_CAP_ADDR probe.1) VAULT_OTP_ADDR PROBE_PAD)
          (VAULT_OTP_ADDR + 1#64) 0xC3#8)
        (UCODE_BASE + PROBE_ECALL_OFFSET) 0x73#8 }

/-- An illegal instruction in user mode (a zero word behind the shipped user program) halts the
    machine without output and without a return to user mode. -/
def illegalInstrHalts (user : SecureState) : Bool :=
  let bad := { user with pc := UCODE_BASE + 0x30#64 }
  let fin := runSecure 40 bad
  (runToUser 40 bad).isNone && fin.halted && fin.uartTx == user.uartTx

/-- Boot `mRom` and compare its answers to `syscallProbes` with `handleEcallModel`.

    These are finitely many runs. They cannot find a backdoor behind an `a7` value that is not in the
    list, and nothing looks at what the boot code leaves in user memory. For
    `bootMicrokernelSuperoptRom` the general statement about syscalls is
    `PhysProofOS.MicrokernelHandler.superopt_handler_refines_model`. -/
def passesSyscallProbes (mRom : List (BitVec 32)) : Bool :=
  match BootProof.findUmodeEntry 50 (mkSecureState mRom umodeMicrokernelPayload) with
  | none => false
  | some user => illegalInstrHalts user && syscallProbes.all (passesProbe user)

/-- Stage-2 contract for a candidate M-mode ROM: the boot run with the shipped user program, and the
    syscall probes. Both are finite tests evaluated by the kernel, not a proof about all runs. -/
def passesMicrokernelContract (mRom : List (BitVec 32)) : Bool :=
  passesMicrokernelBootRun mRom && passesSyscallProbes mRom

private theorem passesMicrokernelContract_obs (mRom : List (BitVec 32))
    (h : passesMicrokernelContract mRom = true) :
    observeMicrokernel (runSecure 165 (mkSecureState mRom umodeMicrokernelPayload)) =
      expectedMicrokernelObs := by
  simp only [passesMicrokernelContract, Bool.and_eq_true] at h
  replace h := h.1
  unfold passesMicrokernelBootRun at h
  dsimp only at h
  cases hf : BootProof.findUmodeEntry 50 (mkSecureState mRom umodeMicrokernelPayload) with
  | none => simp [hf] at h
  | some uEntry =>
    simp only [hf, Bool.and_eq_true, beq_iff_eq] at h
    rw [← verifyMicrokernelTrace_state 165 (mkSecureState mRom umodeMicrokernelPayload) true 0]
    exact h.2

private theorem microkernel_baseline_contract_ok :
    passesMicrokernelContract bootMicrokernelRom = true := by
  decide +kernel

/-- Stage-2 ROM Theorem 1 (`microkernel_baseline_boots_ok`): Baseline microkernel ROM (98 insns /
    392 B) satisfies the Stage-2 contract (syscall probes, boot `allRegsZero`, all 5 `M → U` returns
    scrubbed, OTP seal + zeroization, `"SYS_OK\n"` UART output, PMP fault `mcause = 5`, `mtval = 0x8000_1000`)
    and halts cleanly in 157 cycles. -/
theorem microkernel_baseline_boots_ok :
    passesMicrokernelContract bootMicrokernelRom = true ∧
    observeMicrokernel (runSecure 165 (mkSecureState bootMicrokernelRom umodeMicrokernelPayload)) =
      expectedMicrokernelObs :=
  ⟨microkernel_baseline_contract_ok,
   passesMicrokernelContract_obs bootMicrokernelRom microkernel_baseline_contract_ok⟩

private theorem verifyMicrokernelTrace_add (m n : Nat) (st : SecureState) (ok : Bool) (c : Nat) :
    verifyMicrokernelTrace (m + n) st ok c =
      let r := verifyMicrokernelTrace m st ok c
      verifyMicrokernelTrace n r.2.2 r.1 r.2.1 := by
  induction m generalizing st ok c with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [verifyMicrokernelTrace]
    split
    · exact ih (stepSecure st) _ _
    · exact ih (stepSecure st) _ _

private theorem stepSecure_of_halted (st : SecureState) (h : st.halted = true) :
    stepSecure st = st := by
  unfold stepSecure
  have hc : st.stopped = true := h
  simp only [hc, ↓reduceIte]

private theorem verifyMicrokernelTrace_halted (n : Nat) (st : SecureState) (ok : Bool) (c : Nat)
    (hH : st.halted = true) (hM : st.privMode = PRIV_M) :
    verifyMicrokernelTrace n st ok c = (ok, c, st) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold verifyMicrokernelTrace
    rw [stepSecure_of_halted st hH]
    have hCond : (st.privMode == PRIV_M && st.privMode == PRIV_U) = false := by
      rw [hM]; decide
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    exact ih

private theorem bv5_funext (f g : BitVec 5 → BitVec 64)
    (h : (List.finRange 32).all (fun i => f (BitVec.ofNat 5 i.val) == g (BitVec.ofNat 5 i.val)) = true) :
    f = g := by
  funext r
  have hall := List.all_eq_true.mp h ⟨r.toNat, r.isLt⟩ (List.mem_finRange _)
  rw [beq_iff_eq, BitVec.ofNat_toNat] at hall
  exact hall

private def checkSecureStateCore (a b : SecureState) : Bool :=
  a.pc == b.pc &&
  a.pmpcfg0 == b.pmpcfg0 &&
  a.pmpaddr0 == b.pmpaddr0 &&
  a.pmpaddr1 == b.pmpaddr1 &&
  a.pmpaddr2 == b.pmpaddr2 &&
  a.pmpaddr3 == b.pmpaddr3 &&
  a.mstatus == b.mstatus &&
  a.mtvec == b.mtvec &&
  a.mepc == b.mepc &&
  a.mcause == b.mcause &&
  a.mtval == b.mtval &&
  a.satp == b.satp &&
  a.mcycle == b.mcycle &&
  a.privMode == b.privMode &&
  a.uartTx == b.uartTx &&
  a.halted == b.halted &&
  a.trapped == b.trapped &&
  a.aux == b.aux &&
  (List.finRange 32).all (fun i => a.regs (BitVec.ofNat 5 i.val) == b.regs (BitVec.ofNat 5 i.val))

private theorem secureState_eq_of_check (a b : SecureState)
    (hCore : checkSecureStateCore a b = true) (hMem : a.mem = b.mem) : a = b := by
  cases a; cases b
  simp only [checkSecureStateCore, Bool.and_eq_true, beq_iff_eq] at hCore
  rcases hCore with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, hRegs⟩
  dsimp only at hMem
  exact (SecureState.mk.injEq ..).mpr
    ⟨h1, bv5_funext _ _ hRegs, hMem, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

private def checkTraceRes (r : Bool × Nat × SecureState) (ok : Bool) (c : Nat) (s : SecureState) : Bool :=
  r.1 == ok && r.2.1 == c && checkSecureStateCore r.2.2 s

private theorem mkTraceChunk_eq (r : Bool × Nat × SecureState) (ok : Bool) (c : Nat) (s : SecureState)
    (hCheck : checkTraceRes r ok c s = true) (hMem : r.2.2.mem = s.mem) :
    r = (ok, c, s) := by
  rcases r with ⟨ok', c', st'⟩
  simp only [checkTraceRes, Bool.and_eq_true, beq_iff_eq] at hCheck
  rcases hCheck with ⟨⟨hOk, hC⟩, hCore⟩
  dsimp only at hMem
  rw [hOk, hC, secureState_eq_of_check st' s hCore hMem]

private def checkOptSecureState (o : Option SecureState) (s : SecureState) : Bool :=
  match o with
  | none => false
  | some a => checkSecureStateCore a s

private theorem optSecureState_eq_some (o : Option SecureState) (s : SecureState)
    (hCore : checkOptSecureState o s = true)
    (hMem : match o with | none => False | some a => a.mem = s.mem) :
    o = some s := by
  cases o with
  | none => cases hMem
  | some a =>
    congr 1
    exact secureState_eq_of_check a s hCore hMem

/-! ### The initial memory, for evaluation

The kernel evaluates the runs below step by step. With `ws[i]?` half of the work is to read the instruction words from
the ROM lists. `wordAt ws i` is the same, written with the recursors: that way the kernel needs two reductions for each
word that it passes. `initMemFast` is `initSecureMem` with this lookup, and is equal to it for all lists. -/

private noncomputable def wordAt (ws : List (BitVec 32)) : Nat → Option (BitVec 32) :=
  List.rec (fun _ => none) (fun w _ next i => Nat.rec (some w) (fun k _ => next k) i) ws

private theorem wordAt_eq (ws : List (BitVec 32)) (i : Nat) : wordAt ws i = ws[i]? := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ k => exact (ih k).trans List.getElem?_cons_succ.symm

private noncomputable def byteAt (base : BitVec 64) (ws : List (BitVec 32)) (addr : BitVec 64) : Option (BitVec 8) :=
  if addr < base then none
  else
    match wordAt ws ((addr - base).toNat / 4) with
    | none => none
    | some w => some (w.extractLsb' (((addr - base).toNat % 4) * 8) 8)

private theorem byteAt_eq (base : BitVec 64) (ws : List (BitVec 32)) (addr : BitVec 64) :
    byteAt base ws addr = loadWordListByte base ws addr := by
  unfold byteAt loadWordListByte
  rw [wordAt_eq]
  rfl

private noncomputable def initMemFast (mRom uRom : List (BitVec 32)) : BitVec 64 → BitVec 8 := fun addr =>
  match byteAt MROM_BASE mRom addr with
  | some b => b
  | none =>
    match byteAt UCODE_BASE uRom addr with
    | some b => b
    | none => 0#8

private theorem initMemFast_eq (mRom uRom : List (BitVec 32)) : initMemFast mRom uRom = initSecureMem mRom uRom := by
  funext addr
  unfold initMemFast initSecureMem
  rw [byteAt_eq, byteAt_eq]
  rfl

private noncomputable def mkSupInit : SecureState :=
  { mem := initMemFast bootMicrokernelSuperoptRom umodeMicrokernelPayload }

private theorem mkSupInit_eq : mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload = mkSupInit := by
  rw [mkSupInit, initMemFast_eq]; rfl

private noncomputable def mkSupMem1 : BitVec 64 → BitVec 8 :=
  writeByte
    (writeByte
      (writeByte (initMemFast bootMicrokernelSuperoptRom umodeMicrokernelPayload)
        VAULT_CANARY_ADDR 0xA5#8)
      VAULT_OTP_ADDR 0x5A#8)
    VAULT_CAP_ADDR 0x03#8

private noncomputable def mkSupMem2 : BitVec 64 → BitVec 8 :=
  writeByte (writeByte mkSupMem1 VAULT_CAP_ADDR 0x01#8) VAULT_OTP_ADDR 0#8

-- `mret` sets `mstatus.MPIE` (bit 7); the last trap clears it, because `MIE` is 0 in user mode.
private noncomputable def mkSupS29 : SecureState :=
  { pc       := 0x80002000#64
    regs     := fun _ => 0#64
    mem      := mkSupMem1
    pmpcfg0  := STAGE1_PMPCFG0
    pmpaddr0 := STAGE1_PMPADDR0
    pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2
    pmpaddr3 := STAGE1_PMPADDR3
    mstatus  := 0x0000000A00000080#64
    mtvec    := 0x80000074#64
    mepc     := 0x80002000#64
    mcause   := 0#64
    mtval    := 0#64
    satp     := 0#64
    mcycle   := 29
    privMode := PRIV_U
    uartTx   := []
    halted   := false
    trapped  := false }

private noncomputable def mkSupS57 : SecureState :=
  { mkSupS29 with
    pc     := 0x8000200C#64
    mepc   := 0x8000200C#64
    mcause := 8#64
    mcycle := 57
    aux    := { instretOff := -1#64 }
    mem    := mkSupMem2
    regs   := fun r => if r == 10#5 then 0x53#64 else if r == 17#5 then 2#64 else 0#64 }

private noncomputable def mkSupS76 : SecureState :=
  { mkSupS57 with
    pc     := 0x80002014#64
    mepc   := 0x80002014#64
    mcycle := 76
    aux    := { instretOff := -2#64 }
    uartTx := [0x53#8]
    regs   := fun r => if r == 17#5 then 1#64 else 0#64 }

private noncomputable def mkSupS95 : SecureState :=
  { mkSupS76 with
    pc     := 0x8000201C#64
    mepc   := 0x8000201C#64
    mcycle := 95
    aux    := { instretOff := -3#64 }
    uartTx := [0x53#8, 0x59#8] }

private noncomputable def mkSupS114 : SecureState :=
  { mkSupS95 with
    pc     := 0x80002024#64
    mepc   := 0x80002024#64
    mcycle := 114
    aux    := { instretOff := -4#64 }
    uartTx := [0x53#8, 0x59#8, 0x53#8] }

private noncomputable def mkSupS131 : SecureState :=
  { mkSupS114 with
    pc       := 0x80000128#64
    mstatus  := 0x0000000A00000000#64
    mepc     := 0x80002028#64
    mcause   := 5#64
    mtval    := 0x80001000#64
    mcycle   := 131
    aux      := { instretOff := -5#64 }
    privMode := PRIV_M
    halted   := true
    uartTx   := expectedUartSysOk
    regs     := fun r =>
      if r == 10#5 then 0x10000000#64
      else if r == 11#5 then 0x0A#64
      else if r == 17#5 then 1#64
      else 0#64 }

/-- `n` steps from `st`, if the machine is in machine mode before each of them and in user mode after the last.
    The boot run is evaluated once in this form, and gives `findUmodeEntry` and `verifyMicrokernelTrace`. -/
private def bootSteps : Nat → SecureState → Option SecureState
  | 0, st => if st.privMode == PRIV_U then some st else none
  | n + 1, st => if st.privMode == PRIV_M then bootSteps n (stepSecure st) else none

private theorem findUmodeEntry_of_bootSteps (n k : Nat) (st s : SecureState) (h : bootSteps n st = some s) :
    BootProof.findUmodeEntry (n + (k + 1)) st = some s := by
  induction n generalizing st with
  | zero =>
    rw [Nat.zero_add]
    unfold bootSteps at h; unfold BootProof.findUmodeEntry
    split at h
    · next hU => rw [ite_eq_left hU]; exact h
    · cases h
  | succ n ih =>
    rw [Nat.succ_add]
    unfold bootSteps at h; unfold BootProof.findUmodeEntry
    split at h
    · next hM => rw [ite_eq_right (by rw [beq_iff_eq.mp hM]; decide)]; exact ih _ h
    · cases h

private theorem trace_of_bootSteps (n : Nat) (st s : SecureState) (ok : Bool) (c : Nat)
    (h : bootSteps (n + 1) st = some s) :
    verifyMicrokernelTrace (n + 1) st ok c =
      (ok && (readRegSecure s 5#5 == 0#64 && readRegSecure s 6#5 == 0#64 && readRegSecure s 7#5 == 0#64),
        c + 1, s) := by
  induction n generalizing st with
  | zero =>
    unfold bootSteps at h
    split at h
    · next hM =>
      unfold bootSteps at h
      split at h
      · next hU =>
        cases h
        unfold verifyMicrokernelTrace; dsimp only
        rw [hM, hU]; rfl
      · cases h
    · cases h
  | succ n ih =>
    unfold bootSteps at h
    split at h
    · next hM =>
      have hM' : ((stepSecure st).privMode == PRIV_U) = false := by
        unfold bootSteps at h
        split at h
        · next hM' => rw [beq_iff_eq.mp hM']; decide
        · cases h
      unfold verifyMicrokernelTrace; dsimp only
      rw [hM', Bool.and_false, ite_eq_right Bool.false_ne_true]
      exact ih _ h
    · cases h

set_option maxRecDepth 16384 in
private theorem mkSup_boot : bootSteps 29 mkSupInit = some mkSupS29 :=
  optSecureState_eq_some _ _ rfl rfl

private theorem mkSup_findUmode : BootProof.findUmodeEntry 50 mkSupInit = some mkSupS29 :=
  findUmodeEntry_of_bootSteps 29 20 _ _ mkSup_boot

private theorem mkSup_chunk1 : verifyMicrokernelTrace 29 mkSupInit true 0 = (true, 1, mkSupS29) :=
  trace_of_bootSteps 28 _ _ true 0 mkSup_boot

set_option maxRecDepth 16384 in
private theorem mkSup_chunk2 :
    verifyMicrokernelTrace 28 mkSupS29 true 1 = (true, 2, mkSupS57) :=
  mkTraceChunk_eq _ true 2 mkSupS57 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk3 :
    verifyMicrokernelTrace 19 mkSupS57 true 2 = (true, 3, mkSupS76) :=
  mkTraceChunk_eq _ true 3 mkSupS76 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk4 :
    verifyMicrokernelTrace 19 mkSupS76 true 3 = (true, 4, mkSupS95) :=
  mkTraceChunk_eq _ true 4 mkSupS95 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk5 :
    verifyMicrokernelTrace 19 mkSupS95 true 4 = (true, 5, mkSupS114) :=
  mkTraceChunk_eq _ true 5 mkSupS114 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk6 :
    verifyMicrokernelTrace 17 mkSupS114 true 5 = (true, 5, mkSupS131) :=
  mkTraceChunk_eq _ true 5 mkSupS131 rfl rfl

private theorem mkSup_trace_165 :
    verifyMicrokernelTrace 165 mkSupInit true 0 = (true, 5, mkSupS131) := by
  have h165 : (165 : Nat) = 29 + (28 + (19 + (19 + (19 + (17 + 34))))) := rfl
  rw [h165, verifyMicrokernelTrace_add, mkSup_chunk1]
  dsimp only
  rw [verifyMicrokernelTrace_add, mkSup_chunk2]
  dsimp only
  rw [verifyMicrokernelTrace_add, mkSup_chunk3]
  dsimp only
  rw [verifyMicrokernelTrace_add, mkSup_chunk4]
  dsimp only
  rw [verifyMicrokernelTrace_add, mkSup_chunk5]
  dsimp only
  rw [verifyMicrokernelTrace_add, mkSup_chunk6]
  dsimp only
  exact verifyMicrokernelTrace_halted 34 mkSupS131 true 5 rfl rfl

private theorem microkernel_superopt_boot_run_ok :
    passesMicrokernelBootRun bootMicrokernelSuperoptRom = true := by
  unfold passesMicrokernelBootRun
  dsimp only
  rw [mkSupInit_eq, mkSup_findUmode, mkSup_trace_165]
  rfl

-- The probes are evaluated one by one from the explicit state `mkSupS29` at user-mode entry. This
-- keeps the memory use of the kernel low.
private theorem mkSup_illegal : illegalInstrHalts mkSupS29 = true := by decide +kernel
private theorem mkSup_probe0 : passesProbe mkSupS29 syscallProbes[0] = true := by decide +kernel
private theorem mkSup_probe1 : passesProbe mkSupS29 syscallProbes[1] = true := by decide +kernel
private theorem mkSup_probe2 : passesProbe mkSupS29 syscallProbes[2] = true := by decide +kernel
private theorem mkSup_probe3 : passesProbe mkSupS29 syscallProbes[3] = true := by decide +kernel
private theorem mkSup_probe4 : passesProbe mkSupS29 syscallProbes[4] = true := by decide +kernel

private theorem microkernel_superopt_contract_ok :
    passesMicrokernelContract bootMicrokernelSuperoptRom = true := by
  rw [passesMicrokernelContract, microkernel_superopt_boot_run_ok, Bool.true_and,
    passesSyscallProbes, mkSupInit_eq, mkSup_findUmode]
  have hList : syscallProbes = [syscallProbes[0], syscallProbes[1], syscallProbes[2],
      syscallProbes[3], syscallProbes[4]] := rfl
  dsimp only
  rw [mkSup_illegal, hList]
  simp only [List.all_cons, List.all_nil, mkSup_probe0, mkSup_probe1, mkSup_probe2, mkSup_probe3,
    mkSup_probe4, Bool.and_self]

/-- Stage-2 ROM Theorem 2 (`microkernel_superopt_boots_ok`): Superoptimized microkernel ROM
    (75 insns / 300 B) satisfies the same Stage-2 contract; its boot run takes 131 cycles. -/
theorem microkernel_superopt_boots_ok :
    passesMicrokernelContract bootMicrokernelSuperoptRom = true ∧
    observeMicrokernel (runSecure 165 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)) =
      expectedMicrokernelObs :=
  ⟨microkernel_superopt_contract_ok,
   passesMicrokernelContract_obs bootMicrokernelSuperoptRom microkernel_superopt_contract_ok⟩

/-- Stage-2 ROM Theorem 3 (`microkernel_superopt_equiv_baseline`): with the shipped user program, the
    two ROMs end in the same observable state (`MicrokernelObservable`: UART output, PMP, trap CSRs,
    three vault bytes, halt status). This compares one run, it is not an equivalence of the two
    programs. -/
theorem microkernel_superopt_equiv_baseline :
    observeMicrokernel (runSecure 165 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)) =
      observeMicrokernel (runSecure 165 (mkSecureState bootMicrokernelRom umodeMicrokernelPayload)) := by
  rw [microkernel_superopt_boots_ok.2, microkernel_baseline_boots_ok.2]

set_option maxRecDepth 32768 in
/-- Stage-2 ROM Theorem 4 (`microkernel_superopt_strictly_faster`): Strict size reduction
    (`75 < 98` insns = `-23.5%` / `-92` B) AND strict cycle reduction (`131 < 157` cycles = `-16.6%`)
    of `bootMicrokernelSuperoptRom` over `bootMicrokernelRom`. -/
theorem microkernel_superopt_strictly_faster :
    bootMicrokernelSuperoptRom.length < bootMicrokernelRom.length ∧
    (runSecure 165 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)).mcycle <
      (runSecure 165 (mkSecureState bootMicrokernelRom umodeMicrokernelPayload)).mcycle := by
  decide

/-! ### Part 2.2: Bad ROMs that the boot run accepts and the syscall probes reject -/

/-- The superopt ROM without its three refusal branches (`0xA0`: no print capability, `0xBC`: unknown
    syscall, `0xC8`: no seal capability): every syscall is served to everyone. -/
def strippedMicrokernelRom : List (BitVec 32) :=
  let nop := encAddi x0 x0 0#12
  ((bootMicrokernelSuperoptRom.set (0xA0 / 4) nop).set (0xBC / 4) nop).set (0xC8 / 4) nop

/-- The superopt ROM with one word changed: a refused or unknown syscall returns the canary byte from
    the vault instead of -1 (`0xF0`, where `t0 = 0x8000108C`). -/
def backdoorMicrokernelRom : List (BitVec 32) :=
  bootMicrokernelSuperoptRom.set (0xF0 / 4) (encLbu a0 t0 0xF74#12)

/-- The superopt ROM with one word changed: the seal path tests bit 1 of the pad byte instead of bit 1
    of the capability mask (`0xC0`). The first call is served to everyone, and later ones are refused
    only because the pad is zero by then. -/
def wrongSlotMicrokernelRom : List (BitVec 32) :=
  bootMicrokernelSuperoptRom.set (0xC0 / 4) (encLbu t1 t0 0xF7C#12)

/-- The baseline ROM with one word changed: a served `SYS_UART_PUTC` returns the pad byte instead of 0
    (`0xF4`, where `t0 = 0x80001000`). -/
def putcLeakMicrokernelRom : List (BitVec 32) :=
  bootMicrokernelRom.set (0xF4 / 4) (encLbu a0 t0 8#12)

/-- The superopt ROM with the refusal path extended by code behind its last word: a refused or unknown
    syscall returns -1 as it should, but first copies the canary byte to `0x80003130`, in user data
    memory. -/
def leakyMicrokernelRom : List (BitVec 32) :=
  bootMicrokernelSuperoptRom.set (0xF0 / 4) (encJal x0 (60#21)) ++  -- 0F0: jump to 0x12C
  [ encAuipc t0 1#20                  -- 12C: t0 = 0x8000112C
  , encLbu   t1 t0 0xED4#12           -- 130: lbu   t1, -0x12C(t0)  (canary)
  , encAuipc t0 3#20                  -- 134: t0 = 0x80003134
  , encSb    t0 t1 0xFFC#12           -- 138: sb    t1, -4(t0)      (user data memory)
  , encAddi  a0 x0 0xFFF#12           -- 13C: addi  a0, x0, -1
  , encJal   x0 (-88#21) ]            -- 140: back to 0xE8 (ecall_scrub_t1)

theorem stripped_rom_rejected :
    passesMicrokernelBootRun strippedMicrokernelRom = true ∧
    passesMicrokernelContract strippedMicrokernelRom = false := by
  have hProbes : passesSyscallProbes strippedMicrokernelRom = false := by decide +kernel
  exact ⟨by decide +kernel, by rw [passesMicrokernelContract, hProbes, Bool.and_false]⟩

theorem backdoor_rom_rejected :
    passesMicrokernelBootRun backdoorMicrokernelRom = true ∧
    passesMicrokernelContract backdoorMicrokernelRom = false := by
  have hProbes : passesSyscallProbes backdoorMicrokernelRom = false := by decide +kernel
  exact ⟨by decide +kernel, by rw [passesMicrokernelContract, hProbes, Bool.and_false]⟩

theorem wrong_slot_rom_rejected :
    passesMicrokernelBootRun wrongSlotMicrokernelRom = true ∧
    passesMicrokernelContract wrongSlotMicrokernelRom = false := by
  have hProbes : passesSyscallProbes wrongSlotMicrokernelRom = false := by decide +kernel
  exact ⟨by decide +kernel, by rw [passesMicrokernelContract, hProbes, Bool.and_false]⟩

theorem putc_leak_rom_rejected :
    passesMicrokernelBootRun putcLeakMicrokernelRom = true ∧
    passesMicrokernelContract putcLeakMicrokernelRom = false := by
  have hProbes : passesSyscallProbes putcLeakMicrokernelRom = false := by decide +kernel
  exact ⟨by decide +kernel, by rw [passesMicrokernelContract, hProbes, Bool.and_false]⟩

theorem leaky_rom_rejected :
    passesMicrokernelBootRun leakyMicrokernelRom = true ∧
    passesMicrokernelContract leakyMicrokernelRom = false := by
  have hProbes : passesSyscallProbes leakyMicrokernelRom = false := by decide +kernel
  exact ⟨by decide +kernel, by rw [passesMicrokernelContract, hProbes, Bool.and_false]⟩

/-! ### Part 2.3: Non-Vacuity Witness for Stage-2 Round-Trip `ECALL` Noninterference -/

/-- Minimal U-mode round-trip `SYS_UART_PUTC` payload for non-vacuity verification:
    emits `'S'` via `ECALL`, then halts at an illegal vault load (`mcause = 5`). -/
def roundtripWitnessPayload : List (BitVec 32) :=
  [ encAddi  a7 x0 1#12        -- 80002000: a7 = SYS_UART_PUTC (1)
  , encAddi  a0 x0 0x053#12    -- 80002004: a0 = 'S'
  , encEcall                   -- 80002008: ecall -> M-mode -> mret to 8000200C!
  , encAddi  a0 x0 0x021#12    -- 8000200C: post-mret U-mode instruction (a0 = '!')
  , encEcall                   -- 80002010: second round-trip ecall -> emits '!'
  , encJalBack4                -- 80002014: spin
  ]

/-- U-mode payload that seals a byte with the pad and prints the result. -/
def sealAndPrintPayload : List (BitVec 32) :=
  [ encAddi  a7 x0 2#12        -- 80002000: a7 = SYS_OTP_SEAL (2)
  , encAddi  a0 x0 0x009#12    -- 80002004: a0 = 0x09
  , encEcall                   -- 80002008: a0 := 0x09 ^ pad
  , encAddi  a7 x0 1#12        -- 8000200C: a7 = SYS_UART_PUTC (1)
  , encEcall                   -- 80002010: print it
  , encJalBack4                -- 80002014: spin
  ]

private def witnessState (payload : List (BitVec 32)) (canary pad caps : BitVec 8) : SecureState :=
  { pc       := UCODE_BASE
    mem      := writeByte (writeByte (writeByte (initSecureMem [] payload)
                  VAULT_CANARY_ADDR canary) VAULT_OTP_ADDR pad) VAULT_CAP_ADDR caps
    pmpcfg0  := STAGE1_PMPCFG0
    pmpaddr0 := STAGE1_PMPADDR0
    pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2
    pmpaddr3 := STAGE1_PMPADDR3
    mtvec    := MROM_BASE + 0x80#64
    privMode := PRIV_U }

private theorem witnessState_lowEquiv (payload : List (BitVec 32)) (c1 p1 k1 c2 p2 k2 : BitVec 8) :
    LowEquiv (witnessState payload c1 p1 k1) (witnessState payload c2 p2 k2) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro a hNV
  have h1 : (a == VAULT_CANARY_ADDR) = false := beq_false_of_ne (by rintro rfl; revert hNV; decide)
  have h2 : (a == VAULT_OTP_ADDR) = false := beq_false_of_ne (by rintro rfl; revert hNV; decide)
  have h3 : (a == VAULT_CAP_ADDR) = false := beq_false_of_ne (by rintro rfl; revert hNV; decide)
  simp only [witnessState, writeByte, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-- Non-vacuity of `roundtrip_ecall_noninterference`: two states with different canaries and different
    pad bytes satisfy all its hypotheses, make two `U → ecall → M → mret → U` round trips, print the
    same `"S!"` and are back in user mode at `0x8000_2014`. The third state lacks `CAP_UART_PUTC` and
    prints nothing. -/
theorem nonvacuous_roundtrip_ecall_witness :
    ∃ s1 s2 s0 : SecureState,
      stage1PmpActive s1 ∧
      stage1PmpActive s2 ∧
      LowEquiv s1 s2 ∧
      s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR ∧
      releasesPadWithin 7 s1 = false ∧
      s1.mem VAULT_CANARY_ADDR ≠ s2.mem VAULT_CANARY_ADDR ∧
      s1.mem VAULT_OTP_ADDR ≠ s2.mem VAULT_OTP_ADDR ∧
      (runMicrokernel 7 s1).uartTx = [0x53#8, 0x21#8] ∧
      (runMicrokernel 7 s1).privMode = PRIV_U ∧
      (runMicrokernel 7 s1).pc = UCODE_BASE + 0x14#64 ∧
      (runMicrokernel 7 s2).uartTx = [0x53#8, 0x21#8] ∧
      s0.mem VAULT_CAP_ADDR = 0#8 ∧
      (runMicrokernel 7 s0).uartTx = [] :=
  ⟨witnessState roundtripWitnessPayload 0xAA#8 0x5A#8 CAP_UART_PUTC,
   witnessState roundtripWitnessPayload 0x55#8 0x11#8 CAP_UART_PUTC,
   witnessState roundtripWitnessPayload 0xAA#8 0x5A#8 0#8,
   ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, witnessState_lowEquiv _ _ _ _ _ _ _,
   rfl, by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

/-- The hypothesis `hPad` of `roundtrip_ecall_noninterference` cannot be dropped: these two states
    differ only in the pad byte, satisfy everything else, and print different bytes. -/
theorem otp_seal_releases_the_pad :
    ∃ s1 s2 : SecureState,
      stage1PmpActive s1 ∧
      stage1PmpActive s2 ∧
      LowEquiv s1 s2 ∧
      s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR ∧
      (∀ a, a ≠ VAULT_OTP_ADDR → s1.mem a = s2.mem a) ∧
      releasesPadWithin 7 s1 = true ∧
      (runMicrokernel 7 s1).uartTx = [0x09#8 ^^^ 0x5A#8] ∧
      (runMicrokernel 7 s2).uartTx = [0x09#8 ^^^ 0x11#8] := by
  refine ⟨witnessState sealAndPrintPayload 0xA5#8 0x5A#8 0x03#8,
          witnessState sealAndPrintPayload 0xA5#8 0x11#8 0x03#8,
          ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, witnessState_lowEquiv _ _ _ _ _ _ _,
          rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro a hne
  simp only [witnessState, writeByte, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

end PhysProofOS.Microkernel
